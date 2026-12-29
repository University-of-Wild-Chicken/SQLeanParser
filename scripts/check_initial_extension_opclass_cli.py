#!/usr/bin/env python3
"""Replay isolated operator class and family lookups on PostgreSQL 16.15."""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from audit_postgresql_extension_statements import inventory as extension_scripts
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_operators_cli import inventory as check_operator_inventory
from check_initial_routine_options_cli import assurance
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

NAMES = """_int4 anyenum bit bool bpchar bytea char cidr date float4 float8 inet int2 int4 int8
           internal interval macaddr macaddr8 money name numeric oid text time timestamp timestamptz
           timetz uuid varbit varchar""".split()
PROCS = """macaddr8_cmp btint2cmp btint4cmp btint8cmp btfloat4cmp btfloat8cmp cash_cmp btoidcmp
           timestamp_cmp timestamptz_cmp time_cmp timetz_cmp date_cmp interval_cmp macaddr_cmp
           network_cmp bttextcmp btcharcmp byteacmp bitcmp varbitcmp uuid_cmp btnamecmp btboolcmp
           bpcharcmp""".split()
OPS = ["<", "<=", "=", ">=", ">", "<>", "&&", "%"]


def inventory(db):
    types = db.execute("""
      SELECT oid::int, typname, typtype, typarray::int, typcategory='A', typlen, typbyval, typalign
      FROM pg_type WHERE typnamespace='pg_catalog'::regnamespace AND typname::text=ANY(%s)
      ORDER BY oid""", (NAMES,)).fetchall()
    procs = db.execute("""
      SELECT oid::int, proname, proargtypes::oid[]::int[], prorettype::int, prokind, proretset, provolatile
      FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace AND proname::text=ANY(%s)
      ORDER BY oid""", (PROCS,)).fetchall()
    ids = [t[0] for t in types]
    ops = db.execute("""
      SELECT oprleft::int, oprright::int, oprname, oid::int, oprresult::int FROM pg_operator
      WHERE oprnamespace='pg_catalog'::regnamespace AND oprname::text=ANY(%s)
      AND oprleft::int=ANY(%s) AND oprright::int=ANY(%s) ORDER BY oprleft, oprright, oid""",
                     (OPS, ids, ids)).fetchall()
    return types, procs, ops


def render(types, procs, ops):
    comparisons = defaultdict(dict)
    other = []
    for left, right, symbol, oid, result in ops:
        if symbol in OPS[:6]:
            require(result == 16, symbol)
            comparisons[left, right][symbol] = oid
        else:
            other.append(f'⟨{oid},"pg_catalog","{symbol}",{left},{right},{result}⟩')
    by_proc = []
    for oid, name, args, result, kind, many, volatility in procs:
        require(len(args) == 2 and args[0] == args[1] and (result, kind, many, volatility) == (23, "f", False, "i"),
                name)
        by_proc.append(f'({oid},"{name}",{args[0]})')
    by_type = []
    for oid, name, kind, array, is_array, size, value, alignment in types:
        a = f"some {array}" if array else "none"
        by_type.append(f'⟨{oid},"pg_catalog","{name}","{kind}",true,true,true,true,{a},'
                       f'{json.dumps(is_array)},{size},{json.dumps(value)},"{alignment}"⟩')
    pairs = []
    for (left, right), table in comparisons.items():
        ids = ",".join(str(table[op]) for op in OPS[:6])
        pairs.append(f'({left},{right},[{ids}])')
    def lean(name, typ, rows):
        return f"private def {name} : List {typ} :=\n  [" + ",\n   ".join(rows) + "]\n"
    return "\n".join([lean("stockTypes", "ConversionContract.TypeEntry", by_type),
                      lean("comparators", "(Nat × Name × Nat)", by_proc),
                      lean("comparisonIds", "(Nat × Nat × List Nat)", pairs),
                      lean("other", "Operator", other)])


# A bloom method lookup already fails in both profiles. The two pg_trgm
# additions have existing conditional transition evidence in compact mode.
EXCLUDED = {("bloom--1.0.sql", 4), ("bloom--1.0.sql", 5),
            ("pg_trgm--1.5--1.6.sql", 1), ("pg_trgm--1.5--1.6.sql", 2)}
PAIRS = "79e866067bebe5bccbb72f172f01b9889e190c8bc36d13718e4c687673b66df8"
PRIOR = "a8f140647225866f4ee094beec2359f0da854dbc03038ad88d5acfba39b4598f"
CATALOG = "665ca93d1f07300ac8f4efc3799e1332877bcadc36bb1cf9c8196de5c8c3b4e9"
# Ordinal, SQL, native code, new evidence in default and compact mode.
CONTROLS = [
    (1, "CREATE OPERATOR CLASS renamed FOR TYPE int4 USING gin AS OPERATOR 1 <, FUNCTION 1 btint4cmp(int,int), FUNCTION 2 missing_support(int,internal)",
     "42883", True, True),
    (2, "CREATE OPERATOR CLASS public.renamed FOR TYPE varchar USING gin AS OPERATOR 1 < (text,text), FUNCTION 1 pg_catalog.bttextcmp(text,text), FUNCTION 2 not_installed(text,internal)",
     "42883", True, True),
    (3, "CREATE OPERATOR CLASS t FOR TYPE cidr USING gist AS OPERATOR 1 < (inet,inet), FUNCTION 1 unknown_cmp(internal,inet,smallint,oid,internal)",
     "42883", True, True),
    (4, "CREATE OPERATOR CLASS t FOR TYPE int USING gin AS OPERATOR 1 < (int8,int2), FUNCTION 2 not_here(int,internal)",
     "42883", True, True),
    (6, "CREATE OPERATOR CLASS t FOR TYPE text USING gin AS OPERATOR 1 %",
     "42883", True, True),
    (7, "CREATE OPERATOR CLASS t FOR TYPE int[] USING gist AS OPERATOR 3 &&",
     "42883", True, True),
    (8, "CREATE OPERATOR CLASS t FOR TYPE missing_type USING gist AS OPERATOR 1 <",
     "42704", False, True),
    (10, "ALTER OPERATOR FAMILY public.array_ops USING gin DROP OPERATOR 1 (int,int)",
     "42704", False, True),
    (11, "ALTER OPERATOR FAMILY array_ops USING gin DROP OPERATOR 1 (int,int)",
     "42704", False, False),
    (13, "CREATE OPERATOR CLASS t FOR TYPE int USING gin AS OPERATOR 1 <, OPERATOR 1 <, FUNCTION 2 not_here(int,internal)",
     "42P17", False, False),
    (14, "CREATE OPERATOR CLASS t FOR TYPE int USING gin FAMILY absent AS OPERATOR 1 %",
     "42704", False, False),
    (15, "CREATE OPERATOR CLASS t FOR TYPE int USING gin AS OPERATOR 1 < FOR ORDER BY absent",
     "42704", False, False),
    (16, "CREATE OPERATOR CLASS t FOR TYPE int USING gin AS OPERATOR 1 <, FUNCTION 1 abs(int)",
     "00000", False, False),
    (17, "CREATE OPERATOR CLASS xyz.t FOR TYPE missing_type USING gin AS OPERATOR 1 <",
     "3F000", False, False),
]


def arguments():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    return parser.parse_args()


def native(db, sql):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            return "00000"
    except psycopg.Error as exc:
        return exc.sqlstate


def run_cases(args, rows, pairs, verify, project, rich, field):
    files = {}
    with TemporaryDirectory() as tmp:
        empty = Path(tmp) / "empty.json"
        sql = [row["sql"] for row in rows]
        docs = typed(args.binary, empty, sql, None)
        printed = [doc["canonical"] for doc in docs]
        actual = fingerprint([(row["source"], row["ordinal"], row["sql"], out)
                              for row, out in zip(rows, printed, strict=True)])
        require(actual == pairs, ("unexpected source or canonical statement", actual))
        views = [docs, typed(args.binary, empty, printed, None),
                 typed(args.binary, empty, sql, {"tables": []}),
                 typed(args.binary, empty, printed, {"tables": []})]
        with local_cluster(args.local_bin) as db:
            require(db.info.server_version == 160015 and db.autocommit, "wrong cluster")
            project(db)
            for i, (row, out, doc) in enumerate(zip(rows, printed, docs, strict=True)):
                results = [batch[i] for batch in views]
                require(all(r["canonical"] == out and r["ast"] == doc["ast"] for r in results), row)
                code = native(db, row["sql"])
                require(code == native(db, out), ("changed SQLSTATE", row))
                statics = [r["static"] for r in results]
                require(statics[0] == statics[1] and statics[2] == statics[3], ("changed result", row))
                current = statics[::2]
                verify(row, code, current)
                for result, schema in zip(current, (None, empty)):
                    if field not in result:
                        continue
                    for text in (row["sql"], out):
                        for tier in ("contract", "checked"):
                            reply = assurance(args.binary, text, tier, schema)
                            require(reply["status"] == ("invalid" if tier == "contract" else "rejected") and
                                    reply["diagnostic"]["code"] == "postgresql." + code and
                                    reply.get(field) == result[field] and
                                    reply.get("staticContract") == result.get("staticContract"), (text, tier, reply))
                files[i] = dict(source=row["source"], ordinal=row["ordinal"], line=row["line"],
                                sqlSha256=sha(row["sql"]), canonicalSha256=sha(out), sqlstate=code,
                                default=current[0].get(field), compact=current[1].get(field))
        for key in rich:
            for doc in typed(args.binary, empty, sql[:3], {"tables": [], key: {}}):
                require(field not in doc["static"], (key, doc))
    return list(files.values())


def report(args, driver, records, count):
    summary = dict(inputs=count, controls=len(records) - count, serverVersion=160015,
                   default=sum(r["default"] is not None for r in records[:count]),
                   compact=sum(r["compact"] is not None for r in records[:count]),
                   sqlstates=dict(Counter(r["sqlstate"] for r in records[:count])),
                   binarySha256=digest(args.binary), postgresSha256=digest(args.local_bin / "postgres"),
                   driverSha256=digest(Path(driver)))
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(dict(summary, records=records), sort_keys=True, indent=2) + "\n")
    print(json.dumps(summary, sort_keys=True))


def verify_inventory(db):
    check_operator_inventory(db)
    data = inventory(db)
    lean = (Path(__file__).resolve().parents[1] / "SQLean/InitialCatalog/ExtensionOpClass.lean").read_text()
    block = lean.split("-- BEGIN class projection\n")[1].split("-- END class projection")[0]
    require(fingerprint(data) == CATALOG and render(*data) == block, ("catalog projection changed", fingerprint(data)))


def main():
    args = arguments()
    pattern = r"(?i)(?:CREATE\s+OPERATOR\s+CLASS|ALTER\s+OPERATOR\s+FAMILY)\b"
    rows = [row for row in extension_scripts(args.local_bin)[1]
            if re.match(pattern, row["sql"]) and (row["source"], row["ordinal"]) not in EXCLUDED]
    require(len(rows) == 179, len(rows))
    controls = {i: (code, default, compact) for i, _, code, default, compact in CONTROLS}
    rows.extend(dict(source="control", ordinal=i, line=i, sql=sql) for i, sql, *_ in CONTROLS)
    prior = []

    def verify(row, code, views):
        if row["source"] == "control":
            expected, default, compact = controls[row["ordinal"]]
            require(code == expected, (row, code))
            if row["ordinal"] in (11, 13, 14, 15, 16):
                for explicit, doc in enumerate(views):
                    require(doc["status"] == ("valid" if code == "00000" else "invalid") and
                            doc.get("diagnostic", {}).get("code", "postgresql.00000") == "postgresql." + code,
                            (row, doc))
                    if row["ordinal"] == 13 and explicit:
                        require(doc["familyTransition"]["sqlstate"] == "42P17", doc)
                    elif row["ordinal"] == 14:
                        if explicit:
                            require(doc["standaloneOperator"]["rule"] == "lookup", doc)
                    else:
                        require(doc["standaloneOperator"]["rule"] == "gin", doc)
        else:
            default = code == "42883" or (row["source"], row["ordinal"]) == ("cube--1.2.sql", 70)
            compact = True
            prior.append([(r.get("initialOpClass", {}).get("priorDiagnostic", r["diagnostic"]),
                           r.get("staticContract")) for r in views])
        for result, changed in zip(views, (default, compact)):
            facts = result.get("initialOpClass")
            require((facts is not None) == changed, (row, result))
            if changed or row["source"] != "control":
                require(result["status"] == "invalid" and result["diagnostic"]["code"] == "postgresql." + code
                        and result["evidence"] == "none", (row, result))
            if facts:
                stage = "member" if code == "42883" else ("input" if row["sql"].startswith("CREATE") else "family")
                require(facts["priorDiagnostic"]["code"] == "opfamily.catalog" and facts["stage"] == stage and
                        (facts["inputOid"] is not None) == (stage == "member"), (row, facts))

    records = run_cases(args, rows, PAIRS, verify, verify_inventory,
                        ("operatorFamilyDefinitionState", "conversionState"), "initialOpClass")
    require(fingerprint(prior) == PRIOR, ("prior diagnostics or contracts changed", fingerprint(prior)))
    require(Counter(r["sqlstate"] for r in records[:179]) == {"42883": 60, "42704": 119}, "unexpected counts")
    report(args, __file__, records, 179)


if __name__ == "__main__":
    main()
