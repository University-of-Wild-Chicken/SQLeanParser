#!/usr/bin/env python3
"""Parse and Describe only. Never execute queries, including the nested table functions."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
from check_initial_database_transitions_cli import initial, local_cluster
from check_initial_definitions_cli import typed as explicit
from check_initial_routine_options_cli import assurance, fingerprint, typed
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require


REVIEWED = "08a249bb9c4d5da53f00a49fc3baf6d19923e48cebe43fc55a39793fb66c1a28"
NATIVE = "5e45c2cca698c065f1af2f65768cc457a4a0ac4991175a1debcfc46fe1af6158"
# Files and byte spans are fixed independently of the SQL extractor.
SPANS = [
    ("fixtures/external_postgresql/sources/river/riverdriver/riverpgxv5/internal/dbsqlc/pg_misc.sql",
     34, 69, "47fbeea93e496e54c27ce72304ea7bba094f8b3b27d2dce52a21f458d8d78b35"),
    ("fixtures/factor_sources/sources/postgres/contrib/test_decoding/sql/slot.sql",
     2687, 2779, "a7d5af2185afeb5e76d83d38132147303c55391614a52fd98496970d8151a8b5"),
    ("fixtures/factor_sources/sources/rum/sql/array.sql",
     873, 900, "d474ad793ccda2081501292381959ac3447392cdfc113cd914f327bf6181926a"),
    ("fixtures/industrial/recursive_ctes.sql",
     4901, 5153, "02a06cca79c9e2abab7c5d3dea5c00650cdba8b45d1b44e2432ea54961d389ca"),
    ("fixtures/industrial/recursive_ctes.sql",
     5154, 5381, "02a06cca79c9e2abab7c5d3dea5c00650cdba8b45d1b44e2432ea54961d389ca"),
    ("fixtures/industrial/recursive_ctes.sql",
     7787, 8109, "02a06cca79c9e2abab7c5d3dea5c00650cdba8b45d1b44e2432ea54961d389ca"),
    ("fixtures/industrial/recursive_ctes.sql",
     8110, 8346, "02a06cca79c9e2abab7c5d3dea5c00650cdba8b45d1b44e2432ea54961d389ca"),
    ("fixtures/industrial/source_free.sql",
     967, 1010, "8c79f4455978dcb9e82e99d926a3c8c6b627662a7cd23bcbb212901e33f77461"),
    ("fixtures/postgresql/distinct_on.sql",
     3306, 3353, "bc02a7f4d3f28b19ba5e7dcd8091dcab872739386d039bbb36179ac23b25fee9"),
]
RULES = [
    ("backend_arguments", "unbound-operand"),
    ("function_signature", "nested-table-call"),
    ("unknown_string_context", "array-modulo"),
    ("aggregate_query", "recursive-anchor"),
    ("aggregate_query", "recursive-anchor"),
    ("aggregate_query", "recursive-anchor"),
    ("aggregate_query", "recursive-anchor"),
    ("aggregate_comparison", "text-extremum"),
    ("distinct_on", "boolean-distinct"),
    ("backend_arguments", "unbound-operand"),
    ("function_signature", "nested-table-call"),
    ("function_signature", "nested-table-call"),
    ("function_signature", "nested-table-call"),
    ("function_signature", "nested-table-call"),
    ("unknown_string_context", "array-modulo"),
    ("unknown_string_context", "array-modulo"),
    ("aggregate_query", "recursive-anchor"),
    ("aggregate_query", "recursive-anchor"),
    ("aggregate_comparison", "text-extremum"),
    ("aggregate_comparison", "text-extremum"),
    ("distinct_on", "boolean-distinct"),
    ("aggregate_query", "recursive-self"),
    ("table_function_descriptor", "nested-argument"),
    ("function_signature", "missing-out-field"),
    ("distinct_on", "constant-distinct"),
]


def variants(s):
    advisory, lsn, array, tree, depth, parts, count, aggregate, distinct = s
    return [
        advisory.replace("@key", "@unbound_value"),
        lsn.replace("slot_name", "end_lsn").replace("pg_current_wal_lsn", "pg_current_wal_insert_lsn"),
        lsn.replace("slot_name", "*").replace("pg_current_wal_lsn", "pg_current_wal_flush_lsn"),
        lsn.replace("slot_name", "s.pos AS last_pos") + " AS s(label, pos)",
        lsn.replace("slot_name", "ordinality") + " WITH ORDINALITY",
        array.replace("int[]", "text[]").replace("{1}", "{a}"),
        "SELECT 'x' % NULL::bigint[]",
        tree.replace("employees", "missing_roster"),
        count.replace("parts", "missing_parts"),
        "SELECT MIN(NULL) AS lo, MAX('é') AS hi",
        "SELECT MAX(DISTINCT 'z')",
        "SELECT DISTINCT ON (NOT TRUE) FALSE AS first, TRUE AS second",
        depth.replace("FROM employees WHERE", "FROM depth_scan WHERE"),
        lsn.replace("pg_current_wal_lsn()", "pg_backend_pid()"),
        lsn.replace("slot_name", "missing_slot_field"),
        distinct.replace("NOT FALSE", "FALSE"),
        array.replace("int[]", "int").replace("{1}", "1"),
        aggregate.replace("MIN('x')", "SUM('x')"),
    ]


def spellings(binary):
    inputs = []
    for path, start, stop, sha in SPANS:
        data = (ROOT / path).read_bytes()
        require(digest(data) == sha, path)
        inputs.append(data[start:stop].decode().strip().removesuffix(";"))
    pairs = []
    for text in inputs + variants(inputs):
        item = typed(binary, text)
        rendered = item["canonical"]
        other = typed(binary, rendered)
        require(item["ast"] == other["ast"] and other["canonical"] == rendered, text)
        pairs.append((text, rendered))
    require(len(pairs) == len(RULES) + 2 and fingerprint(pairs) == REVIEWED, pairs)
    return pairs


def describe(conn, text):
    from psycopg import pq
    stmt = conn.pgconn.prepare(b"", text.encode())
    if stmt.status == pq.ExecStatus.FATAL_ERROR:
        fields = (pq.DiagnosticField.SQLSTATE, pq.DiagnosticField.SOURCE_FUNCTION)
        return {"failure": [stmt.error_field(f).decode() for f in fields]}
    require(stmt.status == pq.ExecStatus.COMMAND_OK, text)
    desc = conn.pgconn.describe_prepared(b"")
    require(desc.status == pq.ExecStatus.COMMAND_OK and desc.nparams == 0, text)
    return {"columns": [(desc.fname(i).decode(), desc.ftype(i), desc.fmod(i)) for i in range(desc.nfields)]}


def native(local_bin, pairs):
    with local_cluster(local_bin) as db:
        initial(db)
        observations = []
        for original, rendered in pairs:
            first = describe(db, original)
            require(first == describe(db, rendered), original)
            observations.append(first)
    require(digest(encoded(observations)) == NATIVE, digest(encoded(observations)))
    return observations


FIELDS = {16: ("bool", False, None), 19: ("name", True, "C"), 20: ("bigint", False, None),
          25: ("text", True, "default"), 3220: ("pg_lsn", True, None)}


def validate(binary, i, text, observation, schema, application):
    parsed = typed(binary, text)["static"]
    if i >= len(RULES):
        # Integer % remains a scalar operation. SUM(unknown) remains ambiguous.
        require("queryRule" not in parsed, text)
        if "failure" in observation:
            require(parsed["status"] == "invalid" and parsed["diagnostic"]["code"] == "postgresql.42725", parsed)
        else:
            require(parsed["status"] == "valid" and observation["columns"] == [("?column?", 23, -1)], parsed)
        return
    prior, rule = RULES[i]
    scoped = explicit(binary, text, schema)[0]
    # The pinned recursive cases require these physical relations even
    # when another error occurs first under the initial catalog.
    missing = {3: "employees", 4: "employees", 5: "parts", 6: "parts",
               16: "missing_roster", 17: "missing_parts", 21: "employees"}
    if i in missing:
        plan = scoped["staticContract"]
        require(scoped["status"] == "invalid" and scoped["diagnostic"]["code"] == "select.missing_with_relation"
                and plan["resolution"] == "closed-relations" and plan["missingRelation"] == [missing[i]]
                and not plan["obligations"], (text, scoped))
    elif rule in {"array-modulo", "text-extremum", "boolean-distinct", "constant-distinct"}:
        # Empty tables now admit a second, explicitly conditional stock
        # derivation. Check the old obligation in an application context.
        from check_stock_query_analysis_cli import compare
        compare(scoped, prior, dict(occurrence=i, sqlstate=observation.get("failure", ["00000"])[0],
                                    fields=[[n, oid] for n, oid, _ in observation.get("columns", [])]))
        other = explicit(binary, text, application)[0]
        require(other["status"] == "unsupported" and other["diagnostic"] == scoped["priorDiagnostic"]
                and "queryAnalysis" not in other, (text, other))
    else:
        require(scoped["status"] == "unsupported" and scoped["diagnostic"]["code"] == prior, scoped)
    for result, success, error in [(parsed, "valid", "invalid"),
                                   (assurance(binary, text, "contract"), "valid", "invalid"),
                                   (assurance(binary, text, "checked"), "checked", "rejected")]:
        require(result["profile"] == "sqlean-pg16-query-analysis-v0.1" and result["queryRule"] == rule, result)
        if "failure" in observation:
            require(result["status"] == error and
                    result["diagnostic"]["code"] == "postgresql." + observation["failure"][0], result)
            continue
        columns, collations = [], []
        for name, oid, mod in observation["columns"]:
            typ, nullable, collation = FIELDS[oid]
            require(mod == -1, observation)
            columns.append(dict(name=name, type=typ, nullable=nullable))
            collations.append(collation)
        require(result["status"] == success and result["outputColumns"] == columns and
                result["outputCollations"] == collations, result)
        if rule == "nested-table-call":
            require(result["procedureOid"] == 3878 and not result["returnsSet"] and
                    result["argumentProcedureOid"] == {10: 2852, 11: 3330}.get(i, 2849) and
                    "catalogUnchanged" not in result, result)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--binary", type=Path, default=EXE)
    ap.add_argument("--local-bin", type=Path, required=True)
    args = ap.parse_args()
    pairs = spellings(args.binary)
    observations = native(args.local_bin, pairs)
    with TemporaryDirectory() as directory:
        schema = Path(directory) / "explicit.json"
        schema.write_text('{"tables":[]}')
        application = Path(directory) / "application.json"
        application.write_text('{"tables":[],"rawModeVariables":["v"]}')
        for i, (pair, observation) in enumerate(zip(pairs, observations, strict=True)):
            for text in pair:
                validate(args.binary, i, text, observation, schema, application)
    print(f"Verified {len(pairs)} PostgreSQL 16.15 query pairs through Parse and Describe")


if __name__ == "__main__":
    main()
