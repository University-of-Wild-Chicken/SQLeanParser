#!/usr/bin/env python3
"""Verify stock catalog SELECTs without binding or executing any source query.

The reviewed strings come from the existing static test sources. Read them
with Python's AST without importing or invoking the test functions. Short
hashes identify each constant. A full SHA-256 pins the assembled set.
"""
import argparse
import ast
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from audit_application_contracts import observe, same_type
from check_assurance_cli import EXE, EXIT_CODES, ROOT
from check_initial_expressions_cli import typed
from check_initial_standalone_calls_cli import previous as previous_call
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require, strict_json

PROFILE = "sqlean-pg16-initial-catalog-select-v0.1"
RELATIONS = "sqlean-pg16-initial-relations-v0.1"
PROJECTION = "sqlean-pg16-catalog-projection-v0.1"
COLLATION_QUERIES = (13, 14)
JSONB_QUERY = {"check_domain_production_pairs_cli.py": ("72fcfdcfb020e51c",)}
SOURCES = {
    "check_array_predicates_cli.py": (
        "c960ef862429fb89",
    ),
    "check_base_types_cli.py": (
        "47cc835ec3b375eb",
    ),
    "check_callable_definitions_cli.py": (
        "74f7385508e0978d",
    ),
    "check_catalog_objects_cli.py": (
        "e18e5da06dcbd933",
    ),
    "check_collation_version_cli.py": (
        "07bceb35956b372d",
    ),
    "check_comments_cli.py": (
        "d17d478a592c1116",
    ),
    "check_conversion_cli.py": (
        "35e8a96871b01d02", "d4b44fa586746669",
    ),
    "check_correlated_exists_cli.py": (
        "39dd910ac1c81899",
    ),
    "check_create_schema_cli.py": (
        "45fdea5a4cbe0957",
    ),
    "check_create_table_initial_cli.py": (
        "07721ce6954a3b05", "ff6f0931fb810933",
    ),
    "check_create_table_vendored_contract_cli.py": (
        "6f81dce016308c30", "cae6b8105bb43d29",
    ),
    "check_domain_definitions_cli.py": (
        "4ebf3e791ea18492", "8a6658502bd826ef", "b212c47e4c6a6773",
    ),
    "check_enum_ddl_cli.py": (
        "662f5a5a45ac385e",
    ),
    "check_event_trigger_cli.py": (
        "93e115080ebb61d5", "94b8ed9dbb45b190",
    ),
    "check_extensions_cli.py": (
        "0e379be80a14cafd",
    ),
    "check_foreign_definitions_cli.py": (
        "527bb154c8874360",
    ),
    "check_foreign_tables_cli.py": (
        "6341ce2e88f244ed", "c702d470d9bc5589", "e9a96a4bf4957e3a",
    ),
    "check_handler_cli.py": (
        "7b1d8a302969a3ca", "dbc5057ed22b9ba8", "dd018c85bb2e5bf6", "df5cf3185be175f5",
        "fa9845b66875202e",
    ),
    "check_index_definitions_cli.py": (
        "dd9daa4af1998a70",
    ),
    "check_index_maintenance_cli.py": (
        "7f38787ca191ae8c", "f2dca32ae657d12c",
    ),
    "check_initial_access_cli.py": (
        "47b770f24840aec6", "92fead46c6ee4028", "be82e0019e411a92", "ddaf321f9795225c",
    ),
    "check_initial_administration_cli.py": (
        "0c5e255a08893cc9", "1904945b1b4de753", "d389a35e1c336d90", "dc83a8adcf5fb189",
    ),
    "check_initial_callable_cli.py": (
        "6dd3865b60b5fce0", "a121b911a11508b8",
    ),
    "check_initial_cast_database_cli.py": (
        "1d027cf496fee12e", "a9f95a69774417df",
    ),
    "check_initial_catalog_cli.py": (
        "614077abe67b26c3", "6fa9c767bce3d31b", "89080de55501a2f3", "d58648ceb72eb0a1",
        "dbf290c0180c9ece",
    ),
    "check_initial_creation_cli.py": (
        "be9c0c4ae71bf059",
    ),
    "check_initial_definitions_cli.py": (
        "9342957e01e4939b", "a56f451488628253",
    ),
    "check_initial_foreign_cli.py": (
        "ed68ea03336e6e5c",
    ),
    "check_initial_functions_cli.py": (
        "fb143714456aee16",
    ),
    "check_initial_language_creation_cli.py": (
        "4802c0baf948ef4c",
    ),
    "check_initial_objects_cli.py": (
        "342432ac97f93166", "9169f5e8ab23709b", "9f1942b989c91b31", "abe6753388672d20",
        "acfe43739064c092",
    ),
    "check_initial_operators_cli.py": (
        "e45681dcc0d713f3",
    ),
    "check_initial_pl_bodies_cli.py": (
        "938bd43cf1bc5160", "9404e2d98c665a6b", "d3a7924ca59ca627",
    ),
    "check_initial_replication_cli.py": (
        "5e31c5f006d95d34", "b0cd4879a1a099af",
    ),
    "check_initial_routine_options_cli.py": (
        "07a5d39f3870874b",
    ),
    "check_initial_session_cli.py": (
        "3698534e65bdb9cf", "5e6b1b95a70963a5", "73f07931617de4ab",
    ),
    "check_initial_system_relations_cli.py": (
        "01a8447d2f9eb88d", "28bd4e079ab1702d", "2cb41e81b677c45d", "2d21aa48ce39c4c7",
        "93df66bffe183711", "93f8a238df32775d", "a9fd9a8d39975bc2",
    ),
    "check_initial_transfer_cli.py": (
        "01f4198701e70e9b", "27c367dc0318959b", "6c9865f945f892cf", "dcd47c6b4caa0577",
    ),
    "check_initial_utility_inputs_cli.py": (
        "8d9f047f467c21bd",
    ),
    "check_language_routines_cli.py": (
        "415446f56555819a",
    ),
    "check_materialization_cli.py": (
        "48e04e569d03fd98",
    ),
    "check_operator_expressions_cli.py": (
        "f74144f2e5edcb75",
    ),
    "check_operator_families_cli.py": (
        "47d8835a462947ef",
    ),
    "check_operator_family_definitions_cli.py": (
        "a2863198485bf29e",
    ),
    "check_operator_objects_cli.py": (
        "2bc6c40f08ad664e", "9f65dc78a2347d46",
    ),
    "check_plpgsql_catalog_bodies_cli.py": (
        "4454e7a5142d6c3b", "a88e34e69433ed35", "bc50e6d3f22b4672",
    ),
    "check_plpgsql_inline_catalog.py": (
        "2b5ad4f733e5c3f1", "2dd3802a49073b9a", "874d2f01a3add769",
    ),
    "check_plpgsql_late_catalog.py": (
        "20e4490f19c82780", "56e62cc66479377f", "e2a0992efdc879c9",
    ),
    "check_plpgsql_routine_comment_cli.py": (
        "fce8419172798d57",
    ),
    "check_postgresql_module_functions.py": (
        "b27fb7d1df3a94a7",
    ),
    "check_postgresql_static_progress.py": (
        "0f386b003023bdec", "da3838e93dd5e877",
    ),
    "check_prepared_materialization_cli.py": (
        "692b0e28c3e80e27",
    ),
    "check_procedure_call_cli.py": (
        "3f2df6ac49caba3e",
    ),
    "check_relation_alterations_cli.py": (
        "6610f451d05ed979",
    ),
    "check_remainder_cli.py": (
        "633b72c0eea30378",
    ),
    "check_replication_cli.py": (
        "1fdf6f1348429283", "79b02392298594d8",
    ),
    "check_routine_drop_catalog_cli.py": (
        "f5a85266beff7479",
    ),
    "check_routine_outputs_cli.py": (
        "79370c8adbe19498",
    ),
    "check_routine_properties_cli.py": (
        "d2892031a5fe4495",
    ),
    "check_routine_signature_types_cli.py": (
        "27eddbd4c0016573", "ceaac56a63a7f667", "e3d28ab0b6136728",
    ),
    "check_rule_cli.py": (
        "043ec1d688aa7fde", "0f800a41e9c6c931", "1812398c3751799c", "c32f336a97537a6a",
    ),
    "check_scalar_forms_cli.py": (
        "4370e38a92ca68a4",
    ),
    "check_schema_elements_cli.py": (
        "5be40165fb0042ea", "7942a654b9597e86", "b7d115e2c6776733",
    ),
    "check_sequence_ddl_cli.py": (
        "e05ca8a235f6aaf6",
    ),
    "check_sequence_persistence_cli.py": (
        "ce6391392744b198",
    ),
    "check_session_guc_cli.py": (
        "9f52f31285411b05",
    ),
    "check_structured_types_cli.py": (
        "5437a584c3eeb799", "837c3aa818ceff84", "c9ece4b1cf088589", "e9a118adcbdc0405",
    ),
    "check_system_config_cli.py": (
        "1807c2b816af6847",
    ),
    "check_table_call_projections_cli.py": (
        "2fc76366235fffef",
    ),
    "check_text_search_cli.py": (
        "ffc3f8762ea87f4b",
    ),
    "check_trigger_cli.py": (
        "b3585fe8cefa4712", "f2c1e6ceaabd7fa4",
    ),
    "check_two_phase_transactions_cli.py": (
        "93e2be9d7d0c10cc",
    ),
    "check_type_definitions_cli.py": (
        "37b6c6d2a18ae4f1", "9e78eca1c08e552f", "f7fbdea3af2cfe34",
    ),
    "check_vendored_guc_contracts.py": (
        "91852cf620c9018c",
    ),
    "check_written_aggregate_drops_cli.py": (
        "1f372279bbfbad82",
    ),
}
SOURCE_DIGEST = "641d5f608ecac2111dbba090be54ea1588297763b13ead4c11f411a88c70b467"
CONTROLS = [
    "SELECT json_agg(p.proname ORDER BY p.oid) AS routines FROM pg_catalog.pg_proc AS p WHERE p.proretset",
    "SELECT p.proname, json_agg(p.oid ORDER BY p.oid) AS ids FROM pg_proc p GROUP BY p.proname ORDER BY p.proname",
    "SELECT p.proname, json_agg(p.oid ORDER BY p.oid) FROM pg_proc p",
    "SELECT p.proname, json_agg(p.oid) FROM pg_proc p GROUP BY p.oid",
    "SELECT json_agg(json_agg(p.oid)) FROM pg_proc p",
    "SELECT json_agg(proname ORDER BY not_here) FROM pg_proc",
    "SELECT json_agg(p.prosrc) FILTER (WHERE count(*)>1) FROM pg_proc p",
    "SELECT json_agg(p.prosrc) FROM pg_proc p WHERE p.proname",
    "SELECT pg_proc.proname FROM pg_proc p",
    "SELECT json_agg(oid) FROM pg_proc p JOIN pg_namespace n ON n.oid=p.pronamespace",
    "SELECT json_agg(p.oid) FROM pg_proc p JOIN pg_namespace p ON true",
    "SELECT json_agg(p.oid) FROM pg_proc p JOIN pg_namespace n ON later.oid=n.oid JOIN pg_class later ON true",
    "SELECT json_agg(p.oid) FROM pg_proc p WHERE EXISTS (SELECT 1 FROM pg_namespace p WHERE p.proname='a')",
    "SELECT json_agg(p.oid) FROM pg_proc p WHERE EXISTS (SELECT 1 FROM pg_namespace n WHERE n.oid=p.pronamespace)",
    "SELECT pg_catalog.json_agg(p.proname COLLATE \"C\" ORDER BY p.proname COLLATE \"C\") FROM pg_proc p",
    "SELECT json_agg(p.prosrc ORDER BY p.proname COLLATE \"missing\") FROM pg_proc p",
    "SELECT json_agg(typname ORDER BY typlen) FROM pg_type WHERE typnamespace='no_space'::regnamespace",
    "SELECT json_agg(no_column) FROM pg_type WHERE typnamespace='no_space'::regnamespace",
    "SELECT json_agg(oid) FROM public.pg_class",
    "SELECT json_agg(oid) FROM pg_class JOIN public.missing_table t ON true",
    "SELECT json_agg(p.oid) FROM pg_proc p WHERE p.pronamespace='pg_temp'::regnamespace",
    "SELECT p.proname,p.oid::bigint FROM pg_proc p WHERE p.oid IN (1, 2, 3) ORDER BY 2",
    "SELECT json_agg(oid ORDER BY oid) FROM pg_cast WHERE castcontext='i'",
    "SELECT count(*) FROM pg_type WHERE typnamespace='pg_catalog'::regnamespace",
    "SELECT json_agg(c.oid ORDER BY c.oid) FROM pg_cast c LEFT JOIN pg_type t ON t.oid=c.castsource WHERE t.typnamespace='public'::regnamespace",
    "SELECT json_agg(c.oid) FROM pg_cast c JOIN pg_type t ON t.typnamespace",
    "SELECT (SELECT t.oid,t.typname FROM pg_type t) FROM pg_class",
    "SELECT (SELECT count(*) FROM pg_cast k WHERE k.casttarget=t.oid) AS casts FROM pg_type t",
    "SELECT json_agg(oid ORDER BY oid) FROM pg_proc WHERE pronamespace='public'::regnamespace ORDER BY proname",
    "SELECT json_agg(oid) FROM pg_proc ORDER BY 1",
    "SELECT jsonb_agg(oid) FROM pg_proc ORDER BY 1",
    "SELECT json_agg(oid) FROM pg_proc WHERE pronamespace='3'::regnamespace",
]


MISSING_JOIN = CONTROLS[19]


def selected(files):
    result = []
    for file, keys in files.items():
        program = ast.parse((ROOT / "scripts" / file).read_text())
        found = {}
        for node in ast.walk(program):
            if isinstance(node, ast.Constant) and isinstance(node.value, str):
                sql = node.value.strip()
                key = hashlib.sha256(sql.encode()).hexdigest()[:16]
                if key in keys:
                    require(found.setdefault(key, sql) == sql, ("ambiguous", file, key))
        require(set(found) == set(keys), ("source constants changed", file, set(keys) - set(found)))
        result.extend(found[key] for key in keys)
    return result


def sources():
    result = selected(SOURCES)
    require(len(set(result)) == len(result) == 141 and
            hashlib.sha256(json.dumps(result).encode()).hexdigest() == SOURCE_DIGEST,
            "Reviewed SELECTs have changed")
    return result


def inventory(conn):
    """Independently describe every stock range, checking field order and OIDs."""
    from psycopg import pq
    main = (ROOT / "SQLean/PgCatalogContract/Inventory.lean").read_text()
    ext = (ROOT / "SQLean/PgCatalogContract/StockFields.lean").read_text()
    base = {"pgClass": "pg_class", "pgNamespace": "pg_namespace", "pgStatActivity": "pg_stat_activity"}
    decls = main.split("def Relation.fields", 1)[1].split("def Relation.table", 1)[0]
    decls += ext.split("private def part0", 1)[1].split("end SQLean.InitialCatalog.SystemRelations", 1)[0]
    tables = {}
    for line in decls.splitlines():
        first = re.search(r'\| \.(\w+) => \[', line)
        extra = re.search(r'⟨"(pg_\w+)", "[rv]", \[', line)
        if first or extra:
            name = base[first[1]] if first else extra[1]
            require(name not in tables, name)
            fields = tables[name] = []
        field = re.search(r'⟨"(\w+)", "[^"]+", (\d+),', line)
        if field:
            fields.append((field[1], int(field[2])))
    require(len(tables) == 140, len(tables))
    for name, fields in tables.items():
        command = ('SELECT * FROM pg_catalog."' + name + '"').encode()
        prepared = conn.pgconn.prepare(b"", command)
        require(prepared.status == pq.ExecStatus.COMMAND_OK, name)
        desc = conn.pgconn.describe_prepared(b"")
        actual = [(desc.fname(i).decode(), desc.ftype(i)) for i in range(desc.nfields)]
        require(desc.status == pq.ExecStatus.COMMAND_OK and fields == actual and fields, (name, actual, fields))
    return sum(map(len, tables.values()))


def direct(binary, tier, sql, schema=None):
    extra = [] if schema is None else ["--schema", schema]
    p = subprocess.run([binary, "--assurance", tier, *extra], input=sql, text=True, capture_output=True, timeout=60)
    doc = strict_json(p.stdout)
    require(not p.stderr and EXIT_CODES[doc["status"]] == p.returncode, (sql, p))
    return doc


def compare(text, doc, native, tier):
    checked = tier == "checked"
    require(doc["profile"] == PROFILE and doc["externalConditions"] and
            doc["assurance"] == ("executable" if checked else "declarative"), (text, doc))
    if native["status"] == "prepare_error":
        require(doc["status"] == ("rejected" if checked else "invalid")
                and doc["diagnostic"]["code"] == "postgresql." + native["sqlstate"]
                and doc["refutation"] == "initial-catalog-select" and doc["evidence"] == "none",
                (text, doc, native))
        return
    require(native["status"] == "described" and native["parameters"] == [] and doc["catalogUnchanged"]
            and doc["status"] == ("checked" if checked else "valid")
            and doc["evidence"] == ("checker-acceptance" if checked else "declarative-derivation"),
            (text, doc, native))
    columns = doc["outputColumns"]
    require(len(columns) == len(native["columns"]) and all(
        col["name"] == name and same_type(col["type"], typ)
        for col, (name, typ) in zip(columns, native["columns"])), (text, doc, native))


def collation_projection(binary, explicit, sql, native, fresh, snapshot, typ):
    """A text-to-name cast inside the encoding filter now reaches both projection checkers."""
    name = typ + "_agg"
    require(native == dict(status="described", parameters=[], columns=[[name, typ]]), (sql, native))
    require(fresh["profile"] == RELATIONS and snapshot["profile"] == PROJECTION, (sql, fresh, snapshot))
    require(snapshot["staticContract"] == dict(kind="select-catalog-projection", status="valid",
            schema="pg_catalog", relations=["pg_collation", "pg_namespace"],
            conditions=snapshot["externalConditions"]), (sql, snapshot))
    for schema, doc in ((None, fresh), (explicit, snapshot)):
        require(doc["status"] == "valid" and doc["assurance"] == "declarative"
                and doc["evidence"] == "declarative-derivation" and doc["typePrecision"] == "exact"
                and doc["catalogUnchanged"] and doc["externalConditions"]
                and doc["outputColumns"] == [dict(name=name, type=typ, nullable=True)]
                and doc["outputCollations"] == [None], (sql, doc))
        contract = direct(binary, "contract", sql, schema)
        checked = direct(binary, "checked", sql, schema)
        require(contract == doc and checked == dict(doc, assurance="executable", status="checked",
                evidence="checker-acceptance", typePrecision="family"), (sql, contract, checked))


def check(conn, binary, explicit):
    require(conn.info.server_version == 160015, conn.info.server_version)
    fields = inventory(conn)
    explicit.write_text('{"tables":[]}')
    stock = sources()
    records, snapshots = [], []
    counts, controls = Counter(), Counter()
    cache = {}
    for index, sql in enumerate(stock + CONTROLS):
        first, canonical = typed(binary, sql)
        is_stock = index < len(stock)
        native_pair = []
        for text in (sql, canonical):
            native = observe(conn, text, cache)
            require(native["status"] in ("described", "prepare_error"), (text, native))
            native_pair.append(native)
            model, again = typed(binary, text)
            require(model == first and canonical == again, (sql, canonical, model, first))
            snapshot, rendered = typed(binary, text, explicit)
            require(snapshot["profile"] != PROFILE and rendered == canonical, (text, snapshot))
            if is_stock:
                require(native.get("sqlstate", "00000") in ("00000", "3F000"), (text, native))
                snapshots.append(previous_call(snapshot, native))
            if index in COLLATION_QUERIES:
                collation_projection(binary, explicit, text, native, model, snapshot, "json")
                continue
            if sql == MISSING_JOIN:
                # The empty application inventory omits pg_class. The missing
                # dependency is the other relation in the join.
                require(native.get("sqlstate") == "42P01" and snapshot["status"] == "invalid"
                        and snapshot["diagnostic"]["code"] == "select.missing_relation"
                        and snapshot["staticContract"]["missingRelation"] == ["public", "missing_table"]
                        and snapshot["externalConditions"], (text, native, snapshot))
                require(direct(binary, "contract", text, explicit) == snapshot and
                        direct(binary, "checked", text, explicit) ==
                        dict(snapshot, assurance="executable", status="rejected"), (text, snapshot))
            if not is_stock and first["profile"] != PROFILE:
                continue
            for tier in ("contract", "checked"):
                answer = direct(binary, tier, text)
                if tier == "contract":
                    require(answer == first, (text, answer, first))
                compare(text, answer, native, tier)
        require(native_pair[0] == native_pair[1], (sql, canonical, native_pair))
        if is_stock:
            counts[first["status"]] += 1
        else:
            controls[first["status"] if first["profile"] == PROFILE else "outside"] += 1
        records.append([sql, canonical, native_pair[0], first["profile"], first["status"]])
    # The JSONB spelling lives outside the original 141-query sample.
    extra, = selected(JSONB_QUERY)
    original, canonical = typed(binary, extra)
    scoped, rendered = typed(binary, extra, explicit)
    for text in (extra, canonical):
        require(typed(binary, text) == (original, canonical) and rendered == canonical
                and typed(binary, text, explicit) == (scoped, canonical), (extra, text))
        collation_projection(binary, explicit, text, observe(conn, text, cache), original, scoped, "jsonb")
    require(snapshots[::2] == snapshots[1::2], "explicit descriptor changed after rendering")
    snapshots = snapshots[::2]
    snapshot = hashlib.sha256(json.dumps(snapshots, sort_keys=True).encode()).hexdigest()
    digest = hashlib.sha256(json.dumps(records, sort_keys=True).encode()).hexdigest()
    require(fields == 1358 and counts == {"valid": 127, "invalid": 14} and
            controls == {"valid": 4, "invalid": 17, "outside": 11}, (fields, counts, controls))
    require(snapshot == "2899b7216c9de1bb8958e90e44ccea19e8b563c30820f2c92f2d499012a27423",
            ("Explicit catalog behavior changed", snapshot))
    require(digest == "3e07c1e83f9593039bb3bc0a32e3015ac24f2d86a5b65c5d6f872327fd342da9",
            ("Native or rendered observations changed", digest))
    # Preserve the historical inventory after checking each new certificate.
    for index in COLLATION_QUERIES:
        records[index][3] = PROFILE
        snapshots[index] = dict(status="unsupported", evidence="none", assurance="declarative",
            profile="sqlean-pg16-system-catalog-v0.1", diagnostic=dict(code="system_catalog_snapshot",
            message="Supply all stock system relation fields, effective visibility, and an unshadowed pg_catalog function environment"))
    require(hashlib.sha256(json.dumps(snapshots, sort_keys=True).encode()).hexdigest() ==
            "0e2a004b4f88e08faa1674e72f4ebc59d3b16704c5cd62d0f2eea25b31f5b5c5", "Prior explicit behavior changed")
    require(hashlib.sha256(json.dumps(records, sort_keys=True).encode()).hexdigest() ==
            "fd1af59eac2d0a8ebacff45bcbcc04ba2b12cf7bab5512daeb059585fa551c65", "Prior native observations changed")
    return dict(stock_ranges=140, fields=fields, inputs=dict(counts), controls=dict(controls),
                spellings=len(records) * 2, observed_sha256=digest, explicit_sha256=snapshot,
                collation_spellings=2 * (len(COLLATION_QUERIES) + 1), missing_join_spellings=2)


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    binary_sha = hashlib.sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as tmp, connection(args, utc=True) as pg, psycopg.connect(
            host=pg[pg.index("-h") + 1], user=pg[pg.index("-U") + 1], dbname="postgres",
            autocommit=True, options="-c default_transaction_read_only=on") as conn:
        report = check(conn, args.binary, Path(tmp) / "empty.json")
    require(binary_sha == hashlib.sha256(args.binary.read_bytes()).hexdigest(), "Binary changed")
    print(json.dumps(dict(binary_sha256=binary_sha, **report), sort_keys=True))


if __name__ == "__main__":
    main()
