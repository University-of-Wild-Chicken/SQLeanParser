#!/usr/bin/env python3
"""Check closed session projections against PostgreSQL 16.15 Parse and Describe.

The original five statements and neighboring forms use only static analysis.
Keep the existing results under an application inventory and fail on any
loss of expression, child query, column or prior diagnostic evidence.
"""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import ROOT
from check_domain_production_pairs_cli import typed
from check_guarded_utility_syntax_cli import describe
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

BASE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-28-invocation-bindings/additional-open.json"
INDEX = "cc9a0e68846de3f0b1c9ebb1916a2d484df23986c58a51a46fd716faa5dcea98"
PAIRS = "159c24bf29221e1d62baa7f8f1d8c0c6dc62769d7525512097753212af52a67b"
NATIVE = "a3eedaba38c8e87de7d141d8cb88aba48d62e9b63583ed617a4b9f65b9553d2d"
PREVIOUS = "3fe9b728fae99c3b841b958eaad04672ac02dc4481431f441354438481adbfb4"
PRESERVED = "f5c7c25e0415519621c92551dcde81848bacf4b326d51a9f34bc7afa4c240950"
TYPES = {16: ("bool", None), 19: ("name", "C"), 20: ("int64", None), 23: ("int32", None),
         25: ("text", "default"), 26: ("oid", None), 1003: ("name[]", "C")}
KEEP = {10, 14, 17, 23, 24, 25, 32, 34, 39, 40}
PARAMETERS = {25: [16], 34: [20]}
COLLATED_TEXT = (
    """(SELECT 'x' COLLATE "C" FROM pg_database)""",
    "(SELECT datname::text FROM pg_database LIMIT 1)",
    "current_setting(current_user,true)",
)


def examples():
    require(digest(BASE) == INDEX, "changed inventory")
    original = json.loads(BASE.read_bytes())["records"]
    require(len(original) == 5 and all(x["open"] == {"fresh.outer": "function_signature",
                                                     "explicit.outer": "function_signature"} for x in original),
            "changed input scope")
    tests = [x["source"] for x in original]
    tests.extend([
        "SELECT pg_catalog.current_schemas(false) AS c, pg_catalog.pg_my_temp_schema() AS c",
        "SELECT pg_my_temp_schema()=0 AND current_database()='postgres'",
        "SELECT pg_my_temp_schema(), current_schemas(true), current_setting('server_encoding'), current_user",
        "SELECT current_schemas(false), pg_my_temp_schema(7)",
        "SELECT pg_my_temp_schema(1), current_schemas(false)",
        "SELECT pg_my_temp_schema(), (SELECT oid,datname FROM pg_database) AS cols",
        "SELECT pg_my_temp_schema(), current_schemas(false) WHERE current_database()='postgres'",
        "SELECT pg_my_temp_schema(), current_schemas(false) WHERE current_database()='postgres' AND current_user='user'",
        "SELECT pg_my_temp_schema(), current_schemas(false) WHERE false",
        "SELECT pg_my_temp_schema()=0 AND current_user='user' AND (SELECT count(*) FROM pg_database)>0",
        "SELECT NOT (current_database()='outside') OR pg_my_temp_schema() IS NULL",
        "SELECT pg_my_temp_schema(1),current_setting('version')",
        "SELECT pg_my_temp_schema()=0 AND 'postgres'=current_database() AND (SELECT count(*) FROM pg_database)=3",
        "SELECT current_schemas(true), pg_my_temp_schema(), NULL",
        "SELECT current_schemas(true), pg_my_temp_schema(), current_setting('server_version_num')",
        "SELECT pg_my_temp_schema()=0 AND current_database()='postgres' AND current_setting('server_encoding')='UTF8'",
        "SELECT current_schemas(false), pg_my_temp_schema(), 'x'::name",
        "SELECT pg_my_temp_schema(), current_schemas(true) ORDER BY 1",
        "SELECT custom.pg_my_temp_schema(), current_schemas(true)",
        "SELECT current_schemas(true), pg_my_temp_schema() FROM missing",
        "SELECT pg_my_temp_schema(), current_schemas($1)",
        "SELECT pg_my_temp_schema(), current_schemas(1)",
        "SELECT pg_my_temp_schema(), current_schemas(true) LIMIT 1",
        "SELECT pg_my_temp_schema(), current_schemas(true) WHERE 1=1",
    ])
    tests.extend(tests[1] + suffix for suffix in [
        " ORDER BY 3",
        " ORDER BY 0",
        " ORDER BY 2 DESC NULLS LAST, 1 LIMIT 5 OFFSET 1",
        " ORDER BY 2 USING <",
        " OFFSET 1 LIMIT 2",
        " LIMIT $1",
        " WHERE pg_my_temp_schema() = 0",
        " WHERE current_setting('server_version_num') = '160015'",
    ])
    tests.extend([
        "SELECT pg_my_temp_schema(), current_setting('a','b','c')",
        "SELECT pg_my_temp_schema(), current_schemas(false) WHERE true",
        "SELECT pg_catalog.pg_my_temp_schema(), current_schemas(false), (SELECT oid,datname FROM pg_database) AS t",
        "SELECT pg_my_temp_schema()=0 AND pg_has_role('USAGE')",
    ])
    tests.extend("SELECT pg_catalog.current_schemas(false), pg_catalog.pg_my_temp_schema(), "
                 + expr + " AS db WHERE false ORDER BY 1" for expr in COLLATED_TEXT)
    return tests, original


def sources(binary, path):
    tests, original = examples()
    rows = typed(binary, path, tests, None)
    pairs = [(s, r["canonical"]) for s, r in zip(tests, rows, strict=True)]
    require(fingerprint(pairs) == PAIRS, "unreviewed source or rendering")
    for i, old in enumerate(original):
        require(sha(pairs[i][0]) == old["statementSha256"] and pairs[i][1] == old["canonical"]
                and fingerprint(rows[i]["ast"]) == old["astSha256"], ("changed syntax", i))
    return pairs


def observe(bins, forms):
    with local_cluster(bins) as conn:
        require(conn.info.server_version == 160015, "expected PostgreSQL 16.15")
        arities = {"current_database": [0], "current_schemas": [1], "current_setting": [1, 2],
                   "has_database_privilege": [2, 3], "has_schema_privilege": [2, 3],
                   "has_table_privilege": [2, 3], "pg_has_role": [2, 3], "pg_my_temp_schema": [0]}
        rows = conn.execute("""SELECT proname, array_agg(DISTINCT pronargs ORDER BY pronargs)
                               FROM pg_proc WHERE pronamespace=11 AND proname=ANY(%s::name[])
                               GROUP BY proname""", (list(arities),)).fetchall()
        require(dict(rows) == arities, ("stock arity drift", rows))
        require(conn.execute("""SELECT typelem,typcollation FROM pg_type WHERE oid=1003""").fetchone()
                == (19, 950), "name array type or collation drift")
        result = [describe(conn, sql) for sql in forms]
        require(fingerprint(result) == NATIVE, ("changed native descriptors", fingerprint(result)))
        # Describe omits collations. Read the attributes of temporary
        # views over just the pinned, non-executed projection pairs.
        for i, sql in enumerate(forms[-2 * len(COLLATED_TEXT):]):
            conn.execute(f"CREATE TEMP VIEW collation_probe_{i} AS " + sql)
            attrs = conn.execute("""SELECT atttypid, attcollation FROM pg_attribute
                                    WHERE attrelid=%s::regclass AND attnum>0 ORDER BY attnum""",
                                 (f"collation_probe_{i}",)).fetchall()
            require(attrs == [(1003, 950), (26, 0), (25, 950)], ("collation drift", i, attrs))
        return result


def compare(answer, observation, collated):
    code, fields = observation
    require(answer["profile"] == "sqlean-pg16-session-query-v0.1" and answer["externalConditions"]
            and answer["priorDiagnostic"]["code"] == "function_signature"
            and answer["sessionQuery"]["fields"] == [dict(name=n, typeOid=t) for n, t in fields], answer)
    if code == "00000":
        expected = [dict(name=n, type=TYPES[t][0], nullable=True) for n, t in fields]
        collations = ["C", None, "C"] if collated else [TYPES[t][1] for _, t in fields]
        require(answer["status"] == "valid" and answer["typePrecision"] == "exact"
                and answer["catalogUnchanged"] and answer["outputColumns"] == expected
                and answer["outputCollations"] == collations, (answer, observation))
    else:
        require(answer["status"] == "invalid" and answer["diagnostic"]["code"] == "postgresql." + code
                and "outputColumns" not in answer and answer["evidence"] == "none", (answer, code))


def prior(answer):
    result = dict(profile="sqlean-basic-select-v0.37", assurance="declarative", diagnostic=answer["priorDiagnostic"],
                  evidence="none", status="unsupported")
    if "staticContract" in answer:
        result["staticContract"] = answer["staticContract"]
    return result


def direct(binary, path, sql, answer):
    checked = dict(answer, assurance="executable", status="rejected")
    if answer["status"] == "valid":
        checked.update(status="checked", typePrecision="family", evidence="checker-acceptance")
    for level, expected in (("contract", answer), ("checked", checked)):
        actual = assurance(binary, sql, level, path)
        require(actual == expected, ("tier mismatch", sql, level, actual, expected))


def run(args, path):
    binary = args.binary
    before = digest(binary)
    pairs = sources(binary, path)
    forms = [s for pair in pairs for s in pair]
    observed = observe(args.local_bin, forms)
    results, kept, previous, refined = [], [], [], 0
    for schema in (None, {"tables": []}, {"tables": [], "rawModeVariables": ["v"]}):
        rows = typed(binary, path, forms, schema)
        stable, old = [], []
        for i, (src, canonical) in enumerate(pairs):
            a, b = rows[2*i:2*i+2]
            require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"] == canonical, ("typed drift", i))
            now = [a["static"], b["static"]]
            if i in PARAMETERS and (not schema or "rawModeVariables" not in schema):
                require(now[0] == now[1] and now[0]["status"] == "valid"
                        and now[0]["priorDiagnostic"]["code"] == "function_signature"
                        and now[0]["sessionParameters"]["parameterOids"] == PARAMETERS[i], ("parameter", i, now))
                require(now[0]["sessionParameters"]["fields"] == [
                    dict(name=name, typeOid=oid) for name, oid in observed[2*i][1]], now)
                # Retain the fingerprint of the complete historical controls,
                # including the two previously untyped parameter signatures.
                historical = [prior(answer) for answer in now]
                stable.extend(historical)
                old.extend(historical)
                refined += len(now)
                continue
            if (schema and "rawModeVariables" in schema) or i in KEEP:
                stable.extend(now)
                old.extend(now)
                continue
            state, fields = observed[2*i]
            require(observed[2*i] == observed[2*i+1] and now[0] == now[1], ("spelling drift", i))
            compare(now[0], observed[2*i], i >= len(pairs) - len(COLLATED_TEXT))
            for sql, answer in zip((src, canonical), now, strict=True):
                direct(binary, path if schema else None, sql, answer)
                old.append(prior(answer))
            if schema is None:
                results.append(dict(source=src, canonical=canonical, statementSha256=sha(src), astSha256=fingerprint(a["ast"]),
                                    sqlstate=state, fields=fields, original=i < 5,
                                    collations=now[0].get("outputCollations")))
        kept.append(stable)
        previous.append(old)
    require(fingerprint(kept) == PRESERVED and fingerprint(previous) == PREVIOUS,
            ("previous contract drift", fingerprint(kept), fingerprint(previous)))
    require(digest(binary) == before, "changed executable")
    return dict(binarySha256=before, driverSha256=digest(Path(__file__)), serverVersion=160015,
                postgresSha256=digest(args.local_bin / "postgres"), inputSha256=INDEX, pairsSha256=PAIRS,
                nativeSha256=NATIVE, previousSha256=PREVIOUS, retainedSha256=PRESERVED,
                pairs=len(pairs), newlyDecided=len(results), assuranceChecks=8*len(results),
                retainedReports=sum(map(len, kept)) - refined, parameterReports=refined,
                states=Counter(r["sqlstate"] for r in results), records=results)


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as tmp:
        report = run(opts, Path(tmp) / "tables.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["newlyDecided"], "session query decisions in each profile,", report["assuranceChecks"],
          "direct checks,", report["retainedReports"], "prior reports preserved")
