#!/usr/bin/env python3
"""Exercise compact CREATE TABLE actions with PostgreSQL 16.15 as an ordinary owner."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg
from psycopg import sql

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import corpus
from check_stock_call_inputs_cli import ids

EMPTY = {"tables": []}
PROFILE = "sqlean-pg16-table-declaration-actions-v0.1"
PAIRS = "b442fdce2fb179a2c2bcee30eca3a6cea7c82939047315d76836880f19b2235b"
TREES = "fbf6a16ce54f6d7e336e70b1eb82f9b2ce9f6541dc9d2cc676533516e45ec223"
PRIOR = "52f608b5b5c8e9e40acd2fb8a1650fe13b9645b7d8857c0c11ac2ef0c2965d2a"
# The corpus order below puts the earlier shape reports first.
INDICES = """
7426 7382 5430 6702 5148 5969 5970 5974 5802 5803 5805 5806 6172 6173 6174 5359 5360 5352 5354 6667 7099 5586
5209 5634 6046 6047 6342 5788 6045 27845 28389 27258 28474 7001 7004 6341 5681 5677 6133 6178 5682 5680 5678
5589 5670 6218 6219 6220 6325 6204 6221 6224 6225 6226 6216 5929 5676 5945 5949 5716 5979 27857 27421 27259
27282 7292 7289 7287 28488 28381 5472 5498 5496 5499 5478 5488 5475 5490 5469 6904 6923 6936 6903 6922 6935
6902 6921 6934 7348 7335 6891 6895 6905 6907 6909 6912 6915 6918 6924 6926 6928 6931 6169 5473 5497 5495 5479
5489 5476 5491 5487 5483 5211 5454 5455 5465 5456 5170 5213 28375 7235 6833 5954 5952 5953 7882 7365 7436 5590
5591 6305 6301 6303 6304 6315 6314 6317 6316 6313 28018 28019 6322 5787 5982 5981 5983 5985 6985 6986 6982
6983 6972 6973 6974 6975 6980 5987 5986 5984 6000 5563 5562 5571 6340 5556 6128 6129 5558 5559 5560 5561 5550
5552 7342 7341 27403 27404 27838 27413 28382 28427 5639 27448 27449 28115 28116 5247 5231 5233 5234 6376 5739
5878 5882 5885 5862 5902 5827 5848 5849 5853 5855 6033 6007 27574 27573 27593 5960 27561 27590 28044 28045
27505 27812 27816 28527 6123 7347 7383 27508 28067 28076 27516 27513 6943 6900 6896 6897 6945 6901 6898 6899
6862 7027 7028 6646 7376 6644 6645 28472 28448 28365 7386 7059 7056 7053 7057 7055 7054 7071 7072 7075 5331
6837 6877 28305 28308 28001 7124 7127 7164 28447 28449 7191 6333 5210 6339 6334 6336 6338 6335 28341 27506
7084 6958 5420 6955 27484 27483 28272 7017 28252 6885 5964 6082 27211 6995 6996 6793 6773 27257 6999 27389
5486 5485 7205 5597 5431 28318 27296 27433 28039 28342 27441 27405 27436 27435 27434 7089 27406 27407 27408
27410 27409 27431 5636 28117 27642 6794 7212 27634 27638 27640 27637 27639 27481 6939 6888 6940 6889 5378 6670
7086 27482 28208
"""
INDICES = list(map(int, INDICES.split()))
SHAPES = set(INDICES[:274])


def snapshot(db, table):
    oid, name, persistence = db.execute("""
        SELECT c.oid,c.relname,c.relpersistence FROM pg_class c
        WHERE c.relowner=current_user::regrole AND c.relname=%s
          AND c.relkind IN ('r','p') AND c.relnamespace=CASE WHEN c.relpersistence='t'
          THEN pg_my_temp_schema() ELSE 'public'::regnamespace END""", (table,)).fetchone()
    fields = db.execute("""
        SELECT a.attname, d.typname, d.oid<>t.oid, d.typbasetype, d.typnamespace='public'::regnamespace
        FROM pg_attribute a JOIN pg_type t ON t.oid=a.atttypid
        LEFT JOIN pg_type d ON d.typtype='d' AND (d.oid=t.oid OR t.oid=d.typarray)
        WHERE a.attrelid=%s AND a.attnum>0 AND NOT a.attisdropped ORDER BY a.attnum""", (oid,)).fetchall()
    domains = []
    for column, domain, array, base, public in fields:
        if domain:
            require(public and base == 23, (table, fields))
            domains.append(dict(column=column, domain=domain, array=array, schema="public", baseOid=base))
    primary = [r[0] for r in db.execute("""
        SELECT a.attname FROM pg_constraint c CROSS JOIN LATERAL
          unnest(c.conkey) WITH ORDINALITY AS k(num,pos) JOIN pg_attribute a
          ON a.attnum=k.num AND a.attrelid=%s
        WHERE c.conrelid=%s AND c.contype='p' ORDER BY k.pos""", (oid, oid))]
    return dict(name=name, persistence=persistence, columns=[f[0] for f in fields], primaryKey=primary,
                domains=domains)


def observe(db, text, table, domains=(), views=()):
    # All setup identifiers are quoted separately. A failing setup never
    # counts as a successful reproduction of a statement refusal.
    require(";" not in text.strip().removesuffix(";"), "unexpected multi-statement input")
    with db.transaction(force_rollback=True):
        for name in domains:
            db.execute(sql.SQL("CREATE DOMAIN {} AS integer").format(sql.Identifier("public", name)))
        for name in views:
            db.execute(sql.SQL("CREATE VIEW {} AS SELECT 1 AS a, 2 AS b, 3 AS i").format(
                sql.Identifier("public", name)))
        try:
            db.execute(text, prepare=True)
        except psycopg.Error as exc:
            if exc.diag.source_function is None:
                raise
            return "postgresql." + exc.sqlstate
        return snapshot(db, table)


def sources(c):
    opts = c["options"]
    requests = [opts["likeTable"][0]] if opts["likeTable"] else []
    requests.extend(d["like"]["source"] for d in opts["declarations"] if "like" in d)
    return list(dict.fromkeys(r["name"] for r in requests if r["schema"] in (None, "public")))


def domain_names(c, stock):
    result = []
    for col in c["columns"]:
        name = col["type"]["name"]
        while isinstance(name, dict) and "array" in name:
            name = name["array"]["element"]
        if isinstance(name, dict) and "named" in name:
            n = name["named"]["identifier"]
            if name["named"]["schema"] in (None, "public") and n not in stock and n not in {
                    "serial", "smallserial", "bigserial", "serial2", "serial4", "serial8"}:
                result.append(n)
    return list(dict.fromkeys(result))


def role(db):
    db.execute("CREATE ROLE table_author")
    db.execute("GRANT CREATE ON SCHEMA public TO table_author")
    db.execute("SET ROLE table_author")
    db.execute("SET search_path=public")
    require(db.execute("SELECT current_user,current_setting('is_superuser'),"
                       "has_database_privilege(current_database(),'TEMP')").fetchone()
            == ("table_author", "off", True), "ordinary owner with TEMP required")
    return {r[0] for r in db.execute("SELECT typname FROM pg_type WHERE typnamespace='pg_catalog'::regnamespace")}


NATIVE = "0d297a464bc33b2936c5383df072bc3e3f1344ff68b4c85750982f51f49eac93"
# Expected SQLSTATEs and actions refer to corpus IDs.
RESULTS = {
    "ddl.like_source": "5352 5354 5359-5360 5455 5499 5550 5552 5556 5558-5563 5571 5589 5670 5676-5678 5680-5681 5716 5739 5787 5802-5803 5805-5806 5855 5945 5949 5960 5979 5981-5987 6000 6045-6047 6123 6128-6129 6133 6172-6174 6178 6204 6216 6218-6221 6224-6226 6325 6340 6376 6898-6899 6972-6975 6980 6982-6983 6985-6986 7027-7028 7124 7127 7235 7347 7383 27421 27561 27573-27574 27590 27593 27812 27816 27857 28001 28044-28045 28305 28308 28341 28375",
    "domain-registration": "5378 5430-5431 5485-5486 5597 5636 5639 5964 6082 6670 6794 6885 6888-6889 6939-6940 6955 6958 6995-6996 6999 7017 7086 7089 7212 7382 7426 27211 27257 27296 27389 27403-27410 27431 27433-27436 27441 27448-27449 27481-27482 27484 27634 27637-27640 27642 28039 28117 28208 28252 28272 28318 28342 28365 28381-28382 28389 28427 28448 28472 28474 28488 28527",
    "postgresql.0A000": "5591 5885",
    "postgresql.22023": "6033",
    "postgresql.3F000": "5148 5969-5970 5974 6702 7053-7057 7059 7071-7072 7075 7084 27483",
    "postgresql.42501": "5788 6341-6342",
    "postgresql.42704": "5210 5331 5420 5469 5476 5479 5483 5487-5489 5495-5498 5586 5634 5682 5848-5849 5853 5862 5929 5952 5954 6007 6169 6314-6317 6322 6333-6336 6338-6339 6833 6837 6862 6891 6895-6897 6900-6905 6907 6909 6912 6915 6918 6921-6924 6926 6928 6931 6934-6936 6943 6945 7001 7004 7191 7335 7341-7342 7348 27258-27259 27282 27413 27505-27506 27508 27513 27516 27838 28018-28019 28067 28076 28115-28116",
    "postgresql.42803": "5590 5882 6301",
    "postgresql.42804": "5231 5233-5234",
    "postgresql.42883": "5247 5827 6303-6305 6313",
    "postgresql.42P01": "5170 5209 5213 7099 7164 7386",
    "postgresql.42P16": "6773 6793 6877 7205 7365 7882",
    "postgresql.42P17": "5878",
    "postgresql.55000": "5953",
    "storage-registration": "5211 5454 5456 5465 5472-5473 5475 5478 5490-5491 5902 6644-6646 6667 7287 7289 7292 7376 7436 27845 28447 28449",
}
RESOLVED = {i: k for k, run in RESULTS.items() for i in ids(run)}
PIN = "1903097737c66fe29148e590508229ae4aa13f5d6b33c9de99c3cf7577435f11"


def changed():
    texts = corpus()
    return {texts[i]: ("valid", None) if k in ("storage-registration", "domain-registration")
            else ("invalid", k) for i, k in RESOLVED.items()}


def prior_report(row):
    legacy = dict(assurance=row["assurance"])
    legacy["diagnostic"] = (dict(code="ddl_shape",
        message="Supply the table namespace and storage inventory for this declaration.")
        if "staticContract" in row else dict(code="environment_type",
        message="A catalog or parameter type is outside the concrete PostgreSQL scalar inventory"))
    legacy.update(evidence="none", profile="sqlean-pg16-table-ddl-v0.1")
    if "staticContract" in row:
        legacy["staticContract"] = row["staticContract"]
    return dict(legacy, status="unsupported")


def previous(i, row):
    return prior_report(row) if i in RESOLVED else row


def inspect_action(row):
    action = row["tableDeclarationAction"]
    require(row["profile"] == PROFILE and len(row["externalConditions"]) == 3 and
            action["owner"] == "current-user" and action["vacant"] is True and
            type(action["ifNotExists"]) is bool and not {"outputCatalog", "tableRegistration"} & row.keys(), row)
    if "staticContract" in row:
        plan = row["staticContract"]
        require(plan["kind"] == "table-prerequisites" and plan["status"] == "unsupported"
                and plan["target"][-1] == action["table"] and plan["guarded"] == action["ifNotExists"], row)
    good, bad = {"declarative": ("valid", "invalid"), "executable": ("checked", "rejected")}[row["assurance"]]
    reg = action["registration"]
    rule = action["rule"]
    if reg:
        require(row["status"] == good and code(row) is None and not row["catalogUnchanged"] and
                row["outputColumns"] == row["outputCollations"] == [] and action["missingSource"] is None and
                row["evidence"] == ("declarative-derivation" if good == "valid" else "checker-acceptance") and
                reg["name"] == action["table"] and reg["persistence"] in ("p", "t", "u") and
                rule == ("domain-registration" if reg["domains"] else "storage-registration"), row)
        return rule
    require(row["status"] == bad and row["evidence"] == "none" and "catalogUnchanged" not in row, row)
    if rule == "missing-like":
        require(code(row) == "ddl.like_source" and action["missingSource"], row)
    else:
        require(rule in ("stock-refusal", "definition-refusal", "storage-refusal") and
                code(row).startswith("postgresql.") and action["missingSource"] is None, row)
    return code(row)


def legacy_control(row, state=None):
    """Check a compact control before replaying its earlier prerequisite pin."""
    if "tableDeclarationAction" not in row:
        return row
    outcome = inspect_action(row)
    if state is not None:
        native = "00000" if row["status"] == "valid" else (
            "42P01" if outcome == "ddl.like_source" else outcome.removeprefix("postgresql."))
        require(native == state, ("conditional table outcome", row, state))
    return prior_report(row)


def verify_changed(indexed):
    actual = {i: row for i, row in indexed if i in RESOLVED}
    require(len(actual) == len(RESOLVED) == 335 and set(INDICES) == set(actual) and
            all(("staticContract" in r) == (i in SHAPES) for i, r in actual.items()) and {i: inspect_action(r) for i, r in actual.items()} == RESOLVED,
            "declaration action inventory")
    require(digest([actual[i]["tableDeclarationAction"] for i in INDICES if i in actual]) == PIN, "declaration report changed")


def replay(args, path, db):
    texts = corpus()
    queries = [texts[i] for i in INDICES]
    docs = typed(args.binary, path, queries, EMPTY)
    forms = [r["canonical"] for r in docs]
    pairs = list(zip(INDICES, queries, forms, strict=True))
    require(len(set(INDICES)) == len(INDICES) == 335 and digest(pairs) == PAIRS and
            digest([r["ast"] for r in docs]) == TREES, "unreviewed CREATE TABLE inputs")
    right = typed(args.binary, path, forms, EMPTY)
    require(all(d["static"] == f["static"] and d["ast"] == f["ast"] and d["canonical"] == f["canonical"]
                for d, f in zip(docs, right, strict=True)), "canonical table declaration drift")
    indexed = [(i, r["static"]) for i, r in zip(INDICES, docs, strict=True)]
    if args.baseline:
        require(digest([r for _, r in indexed]) == PRIOR, "changed baseline")
    else:
        verify_changed(indexed)
        require(digest([previous(i, r) for i, r in indexed]) == PRIOR, "earlier prerequisite reports changed")
        alternate = typed(args.binary, path, queries, dict(EMPTY, rawModeVariables=[]))
        require(docs == alternate, "empty raw mode affected registration")
        sample = [next(j for j, (i, _) in enumerate(indexed) if RESOLVED.get(i) == reason)
                  for reason in RESULTS]
        direct(args.binary, path, [pairs[j] for j in sample], [indexed[j][1] for j in sample])
    stock = role(db)
    trials, records = [], []
    for (i, text, form), doc in zip(pairs, docs, strict=True):
        row = doc["static"]
        c = doc["ast"]["createTable"]["create"]
        views, domains = sources(c), domain_names(c, stock)
        target = c["name"]
        fixed = observe(db, text, target)
        require(fixed == observe(db, form, target), ("stock", i))
        extra = fixed
        if views or domains:
            extra = observe(db, text, target, domains, views)
            require(extra == observe(db, form, target, domains, views), ("setup", i))
        trials.append(dict(i=i, stock=fixed, views=views, domains=domains, extra=extra))
        if not args.baseline and i in RESOLVED:
            action = row["tableDeclarationAction"]
            require((action["schema"], action["table"], action["ifNotExists"]) ==
                    (c["schema"], c["name"], c["ifNotExists"]), (i, row))
            if action["registration"]:
                expected = extra if action["rule"] == "domain-registration" else fixed
                require(isinstance(expected, dict) and action["registration"] == dict(expected, onCommit=None),
                        (i, action, expected))
            elif action["missingSource"]:
                require(fixed == "postgresql.42P01" and action["missingSource"][-1] in views, (i, action, fixed))
            else:
                require(code(row) == fixed, (i, row, fixed))
        else:
            require(row == prior_report(row), (i, row))
        records.append(dict(index=i, sql=text, canonical=form, static=row, native=fixed,
                            setup=dict(domains=domains, views=views), alternate=extra))
    require(digest(trials) == NATIVE, ("PostgreSQL declaration trials", digest(trials)))
    require(db.execute("SELECT count(*) FROM pg_class WHERE relowner=current_user::regrole").fetchone() == (0,),
            "table trial escaped rollback")
    return records


# Integer tokens, decimals, exponent forms and quoted text take different
# paths through the PostgreSQL option parser. Keep the original spellings.
OPTIONS = (
    "autovacuum_enabled", "vacuum_truncate", "user_catalog_table", "toast.autovacuum_enabled",
    "toast.vacuum_truncate", "autovacuum_vacuum_cost_delay", "autovacuum_analyze_scale_factor", "fillfactor",
)
VALUES = (
    "0", "1", "01", "00", "001", "-0", "-00", "-000", "-01", "0x0", "0x1", "0b1", "0o1",
    "1_0", "0_1", "0.0", "1.0", "-0.0", "01.0", "0e0", "1e0", "01e0", "10", "010", "10.0",
    "1e1", "100.000000000000001", "100.00000000000000001", "2", "-1", "'01'", "'-0'", "'000'",
    "'1'", "'0'", "'01.0'",
)
OPTION_PAIRS = "9966da3ecf3621fd3ee8476858dd47060554b72b019578c654e580ee9c0c5448"
OPTION_NATIVE = "7976282142bcff066ff6d04c4d23836b2f68554f77af659c6fd323f86cdb92d8"
OPTION_PRIOR = "9b0beff971838f5d861731086043c7e9cb0d47d223f257eaf668e9815f50769a"


def option_matrix(args, path, db):
    queries = [f"CREATE TABLE probe (a text) WITH ({key}={value})" for key in OPTIONS for value in VALUES]
    docs = typed(args.binary, path, queries, EMPTY)
    forms = [r["canonical"] for r in docs]
    require(len(queries) == 288 and digest(list(zip(queries, forms, strict=True))) == OPTION_PAIRS,
            "unreviewed table option controls")
    rendered = typed(args.binary, path, forms, EMPTY)
    before, native, decisions = [], [], Counter()
    for i, (text, doc, canon) in enumerate(zip(queries, docs, rendered, strict=True)):
        row = doc["static"]
        require(doc["ast"] == canon["ast"] and row == canon["static"] and forms[i] == canon["canonical"],
                ("option pair changed", text))
        a, b = [observe(db, q, "probe") for q in (text, forms[i])]
        require(a == b, ("option rendering changed outcome", text, a, b))
        result = a if isinstance(a, str) else "valid"
        native.append(result)
        if "tableDeclarationAction" in row:
            before.append(legacy_control(row, result.removeprefix("postgresql.") if result != "valid" else "00000"))
            if result == "valid":
                require(row["tableDeclarationAction"]["registration"] == dict(a, onCommit=None), (text, row, a))
        else:
            before.append(row)
        decisions[row["status"]] += 1
        require(row["status"] == "unsupported" or (row["status"] == "valid") == (result == "valid"),
                (text, result, row))
        if not args.baseline and OPTIONS[i // len(VALUES)] in OPTIONS[:5]:
            require(row["status"] != "unsupported", ("Boolean option left open", text, result))
    require(digest(before) == OPTION_PRIOR and digest(native) == OPTION_NATIVE,
            "earlier option reports or native outcomes changed")
    expected = (dict(valid=18, invalid=83, unsupported=187) if args.baseline else
                dict(valid=126, invalid=128, unsupported=34))
    require(decisions == expected, decisions)
    if not args.baseline:
        sample = [VALUES.index(v) for v in ("-0", "01", "0_1", "-01", "1e0")]
        direct(args.binary, path, [(i, queries[i], forms[i]) for i in sample], [docs[i]["static"] for i in sample])
    return dict(counts=decisions, pairsSha256=OPTION_PAIRS, nativeSha256=OPTION_NATIVE)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    binary = sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "schema.json"
        records = replay(args, path, db)
        options = option_matrix(args, path, db)
    require(binary == sha256(args.binary.read_bytes()).hexdigest(), "changed executable")
    counts = Counter(r["static"]["status"] for r in records)
    if args.report_json:
        report = dict(parserSha256=binary, baseline=args.baseline, postgres=160015, counts=counts,
                      pairSha256=PAIRS, treeSha256=TREES, nativeSha256=NATIVE, options=options, records=records)
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("335 PostgreSQL 16.15 table declarations with stock and setup trials", dict(counts))
    print("288 numeric option controls", dict(options["counts"]))


if __name__ == "__main__":
    main()
