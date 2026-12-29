#!/usr/bin/env python3
"""Compare session query parameters against unexecuted PostgreSQL Parse and Describe."""
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import ROOT
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import EXIT_CODES, assurance

BASE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-28-session-queries/session-open.json"
INPUT = "2c04303a90bee7de9451ea9122c3eeaf2bceab4a0b30a87963c79808ef692288"
PAIRS = "5bbd9d4133abd102d39b6b46b821a7ffc0e10ede8a407cabaace5bcb3d4b61e5"
NATIVE = "90223a71668f84db0425ae1754872f737baf27d8a6373e99872e0b8d1504336e"
PREVIOUS = "3846ae5f861b05b10e6ae6d99a95651648cace914c0701f6ef218f376037b95b"
RICH = "d31331df234d9ee5fd64803114d7ed26f1c84967591ed494962cb94cf4ddac5b"
PROFILE = "sqlean-pg16-session-parameters-v0.1"
LABELS = {16: "bool", 19: "name", 20: "bigint", 23: "int32", 25: "text", 26: "oid", 1003: "name[]"}
SQL_NAMES = dict(LABELS)
SQL_NAMES.update({16: "boolean", 23: "integer"})


def examples():
    require(digest(BASE) == INPUT, "unexpected session query inventory")
    record, = [x for x in json.loads(BASE.read_bytes())["records"] if "explicit.outer" in x["open"]]
    calls = [
        "current_schemas($1)", "current_setting($1)", "current_setting($1,$2)", "current_setting($2,$1)",
        "current_schemas($2)", "current_setting($1,$1)", "current_schemas($1), current_setting($1)",
        "current_setting($1), current_schemas($1)", "current_setting($2,$2)", "current_schemas($0)",
        "pg_my_temp_schema($1)", "current_database($1)", "has_table_privilege($1,$2)",
        "has_table_privilege($1,$2,$3)", "pg_has_role($1,$2)", "pg_has_role($1,$2,$3)",
        "has_schema_privilege($1,'USAGE')", "has_table_privilege($1, 2, $2)",
        "current_setting('version', $1)", "current_schemas($1::boolean)", "current_schemas($1::text)",
        "current_schemas($1) WHERE $1",
    ]
    tails = [
        "current_schemas(true) LIMIT $1", "current_schemas($1) LIMIT $1", "current_setting($1) LIMIT $1",
        "current_setting($2) LIMIT $1 OFFSET $3", "current_schemas($1) ORDER BY 4",
        "current_schemas($2) ORDER BY 0", "current_schemas($1), $1", "$1, current_schemas($1)", "$1", "$2",
        "current_schemas(true) WHERE $1", "current_schemas(true) OFFSET $1 LIMIT $2",
        "current_setting($1) WHERE $1", "current_schemas(true) WHERE $1 = 0",
        "current_schemas($1) WHERE pg_my_temp_schema()=$2", "current_schemas($1) WHERE $2",
        "current_setting($1) WHERE $1 IS NULL", "current_schemas(true) WHERE $1 IS NULL",
        "current_schemas($1) WHERE $1=1", "current_setting($1,$3) LIMIT $2",
        "current_setting($1, $3) WHERE $2", "current_schemas($1) = $2",
        "current_schemas(true) LIMIT $1 OFFSET $1",
        "pg_catalog.current_setting($2,$1) AS a, current_schemas($1) AS a ORDER BY 2 DESC",
        "has_database_privilege($1,$2,$3)", "has_schema_privilege($1,$2,$1)", "pg_has_role($1,$1)",
        "current_schemas(true) WHERE $1 IS NULL AND $1=1", "current_setting($1, $1::boolean)",
        "current_setting($1::text,$1)", "current_schemas($1) ORDER BY $2",
        "current_schemas($1) WHERE NOT $2", "current_schemas($1) = $1",
        "current_setting($1) WHERE $2 IS NOT NULL LIMIT $2", "current_database()=$1",
        "current_setting($1)=$2", "current_schemas($1) WHERE $2=$3",
        "current_schemas($1) WHERE pg_has_role($2,$3) AND current_setting($2) IS NULL",
    ]
    queries = ["SELECT pg_my_temp_schema(), " + s for s in calls + tails]
    queries.extend("SELECT " + s for s in calls)
    require(queries[0] == record["source"] and sha(queries[0]) == record["statementSha256"], record)
    return queries, record


def observe(db, sql, params=()):
    from psycopg import pq
    h = db.pgconn
    prep = h.prepare(b"", sql.encode(), params)
    if prep.status == pq.ExecStatus.FATAL_ERROR:
        return prep.error_field(pq.DiagnosticField.SQLSTATE).decode(), [], []
    require(prep.status == pq.ExecStatus.COMMAND_OK, prep.error_message)
    desc = h.describe_prepared(b"")
    require(desc.status == pq.ExecStatus.COMMAND_OK, desc.error_message)
    return ("00000", [desc.param_type(i) for i in range(desc.nparams)],
            [(desc.fname(i).decode(), desc.ftype(i)) for i in range(desc.nfields)])


def matrix():
    """Pair argument types across function, operator and clause boundaries."""
    from itertools import product
    inputs = ["$1", "$2", "$1::boolean", "$1::int", "$1::text", "NULL", "'a'", "'1'", "false",
              "current_user", "1", "pg_my_temp_schema()", "current_database()", "current_setting($1)",
              "current_schemas($1)"]
    values = []
    for a, b in product(inputs, repeat=2):
        values.extend([f"{a}={b}", f"current_setting({a},{b})", f"has_table_privilege({a},{b})",
                       f"pg_has_role({a},{b})", f"current_schemas({a}) WHERE {b}",
                       f"current_setting({a}) LIMIT {b}", f"current_schemas({a}) ORDER BY {b}",
                       f"{a}, {b}", f"{a} AND {b}"])
    values.extend(["$1 ORDER BY 2 LIMIT $1", "current_setting($1) LIMIT $2 OFFSET $2",
                   "current_schemas(true) WHERE $1 IS NULL OFFSET $1", "current_schemas($1), $1::text",
                   "current_schemas(true) WHERE $1 IS NULL AND $1=1",
                   "current_schemas($1) ORDER BY 1 LIMIT $2",
                   "current_schemas($2) ORDER BY 1 LIMIT $3 OFFSET $1"])
    return list(dict.fromkeys("SELECT pg_my_temp_schema(), " + s for s in values if "$" in s))


def declared():
    for index, types, oids in [(0, "bool", [16]), (0, "text", [25]), (0, "int", [23]),
                               (1, "text?", [25]), (1, "int", [23]), (2, "text,bool", [25, 16]),
                               (2, "bool,text", [16, 25]), (3, "bool,text", [16, 25]),
                               (12, "int,text", [23, 25]), (22, "int", [23])]:
        yield index, types, oids


def direct(binary, path, sql, level, types=None):
    if types is None:
        return assurance(binary, sql, level, path)
    opts = ["--schema", path] if path else []
    run = subprocess.run([binary, "--param-types", types, "--assurance", level, *opts],
                         capture_output=True, text=True, input=sql, timeout=30)
    result = json.loads(run.stdout)
    require(run.returncode == EXIT_CODES[result["status"]] and not run.stderr, (result, run.stderr))
    return result


def previous(now):
    if "sessionParameters" not in now:
        return now
    diag = now["priorDiagnostic"]
    require(diag["code"] in {"function_signature", "parameter_binding"}, diag)
    result = dict(assurance="declarative", evidence="none", diagnostic=diag, profile="sqlean-basic-select-v0.37",
                  status="unsupported" if diag["code"] == "function_signature" else "invalid")
    if "staticContract" in now:
        result["staticContract"] = now["staticContract"]
    return result


def compare(answer, native, supplied=()):
    state, params, fields = native
    if state == "00000":
        columns = [dict(name=n, type=LABELS[t], nullable=True) for n, t in fields]
        require(answer["status"] == "valid" and answer["outputColumns"] == columns
                and answer["evidence"] == "declarative-derivation" and answer["catalogUnchanged"]
                and answer["typePrecision"] == "exact"
                and answer["sqlOutputTypes"] == [SQL_NAMES[t] for _, t in fields]
                and answer["inferredParameterTypes"] == [SQL_NAMES[t] for t in params], (answer, native))
    else:
        require(answer["status"] == "invalid" and answer["diagnostic"]["code"] == "postgresql." + state
                and answer["evidence"] == "none" and "outputColumns" not in answer, (answer, native))
    if "sessionParameters" in answer:
        expected = dict(parameterOids=params, suppliedOids=list(supplied),
                        fields=[dict(name=n, typeOid=t) for n, t in fields])
        require(answer["profile"] == PROFILE and answer["externalConditions"]
                and answer["sessionParameters"] == expected, (answer, expected))


def tiers(binary, path, sql, answer, types=None):
    checked = dict(answer, assurance="executable", status="rejected")
    if answer["status"] == "valid":
        checked.update(status="checked", typePrecision="family", evidence="checker-acceptance")
    for level, expected in (("contract", answer), ("checked", checked)):
        actual = direct(binary, path, sql, level, types)
        require(actual == expected, ("tier mismatch", level, sql, types, actual, expected))


def paired(binary, path, forms, schema):
    rows = typed(binary, path, forms, schema)
    results = []
    for i in range(0, len(forms), 2):
        a, b = rows[i:i + 2]
        require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"] == forms[i + 1]
                and a["static"] == b["static"], ("round trip", i, forms[i]))
        results.extend([a["static"], b["static"]])
    return results


def run(args, path):
    binary = args.binary.resolve()
    before = digest(binary)
    focus, original = examples()
    grid = matrix()
    queries = list(dict.fromkeys(focus + grid))
    parsed = typed(binary, path, queries, None)
    pairs = [(q, r["canonical"]) for q, r in zip(queries, parsed, strict=True)]
    require(fingerprint(pairs) == PAIRS and len(pairs) == 1518 and len(grid) == 1455, "changed cases")
    require(pairs[0][1] == original["canonical"] and fingerprint(parsed[0]["ast"]) == original["astSha256"],
            "changed original syntax")
    forms = [s for pair in pairs for s in pair]
    with local_cluster(args.local_bin) as conn:
        require(conn.info.server_version == 160015, "expected PostgreSQL 16.15")
        observations = [observe(conn, sql) for sql in forms]
        fixed = [(i, t, ids, [observe(conn, sql, ids) for sql in pairs[i]]) for i, t, ids in declared()]
        require(fingerprint([observations, fixed]) == NATIVE, "parameter OIDs or native outcomes changed")
        # RowDescription omits collation. Check the two name-producing
        # arguments and a text control independently on the stock server.
        cols = conn.execute("""SELECT pg_collation_for(current_setting(current_user,true)),
                    pg_collation_for(current_setting(current_database(),true)),
                    pg_collation_for(current_setting('server_version'))""").fetchone()
        require(cols == ('"C"', '"C"', '"default"'), ("name coercion", cols))

    historical, decisions, counts = [], [], {}
    checks = 0
    for mode, schema in (("fresh", None), ("explicit", {"tables": []})):
        reports = paired(binary, path, forms, schema)
        prior = [previous(doc) for doc in reports]
        historical.append(prior)
        decisions.append(reports)
        changed, new, preserved = Counter(), Counter(), 0
        for i, (source, canonical) in enumerate(pairs):
            doc = reports[2*i]
            old = prior[2*i]
            native = observations[2*i]
            require(native == observations[2*i + 1], ("native spellings", i, source))
            compare(doc, native)
            if doc["status"] == "valid":
                collations = [{19: "C", 1003: "C", 25: "default"}.get(t) for _, t in native[2]]
                if "current_setting(current_user" in source or "current_setting(current_database()" in source:
                    collations[1] = "C"
                require(doc["outputCollations"] == collations, ("collations", source, doc))
            if old["status"] == "unsupported":
                new[doc["status"]] += 1
            elif doc != old:
                require(old["diagnostic"]["code"] == "parameter_binding", old)
                changed[doc["status"]] += 1
            else:
                preserved += 1
            if i < len(focus) and doc != old:
                for sql in (source, canonical):
                    tiers(binary, path if schema else None, sql, doc)
                    checks += 2
        require(new == {"valid": 496, "invalid": 972} and changed == {"valid": 13, "invalid": 8}
                and preserved == 29, (mode, new, changed, preserved))
        counts[mode] = dict(newlyDecided=new, previousBindingError=changed, preserved=preserved)
        for i, types, oids, both in fixed:
            require(both[0] == both[1], ("supplied spelling", i, types))
            for sql, result in zip(pairs[i], both, strict=True):
                env = path if schema else None
                answer = direct(binary, env, sql, "contract", types)
                require(answer["profile"] == PROFILE, (sql, types, answer))
                compare(answer, result, oids)
                tiers(binary, env, sql, answer, types)
                checks += 2
    rich = paired(binary, path, forms, {"tables": [], "rawModeVariables": ["v"]})
    require(fingerprint(rich) == RICH and fingerprint(historical + [rich]) == PREVIOUS,
            "prior diagnostic or supplied profile drift")
    require(digest(binary) == before and checks == 728, ("binary or check count changed", checks))
    return dict(binarySha256=before, driverSha256=digest(Path(__file__)), inputSha256=INPUT,
                postgresSha256=digest(args.local_bin / "postgres"), serverVersion=160015,
                pairsSha256=PAIRS, previousSha256=PREVIOUS, nativeSha256=NATIVE, richerSha256=RICH,
                decisionsSha256=fingerprint(decisions), assuranceChecks=checks, pairs=len(pairs),
                focused=len(focus), generated=len(grid), supplied=len(fixed), richerReports=len(rich),
                states=Counter(r[0] for r in observations[::2]), profiles=counts)


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as tmp:
        result = run(opts, Path(tmp) / "schema.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print(result["pairs"], "parameterized session queries,", result["assuranceChecks"], "direct checks")
