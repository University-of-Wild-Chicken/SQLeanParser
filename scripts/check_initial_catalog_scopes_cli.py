#!/usr/bin/env python3
"""Check the fresh-catalog query scopes against PostgreSQL 16.15.

All source statements are hash-selected from reviewed static SELECT probes.
The server only receives Parse and Describe for these inputs. The four
metadata reads are fixed, read-only queries against the stock catalog.
"""
import argparse
import ast
from collections import Counter
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_application_contracts import observe, same_type
from check_assurance_cli import EXE, ROOT
from check_initial_catalog_select_cli import PROFILE, compare, direct
from check_initial_expressions_cli import typed
from check_initial_standalone_calls_cli import previous as previous_call
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require

SOURCES = {
    "check_aggregate_decorations_cli.py": (
        (0, "bd6427855536281d"),
    ),
    "check_alter_object_cli.py": (
        (1, "f85614c73302b35b"),
    ),
    "check_catalog_sql_bodies_cli.py": (
        (2, "0effd426c9b3451a"),
    ),
    "check_composite_alterations_cli.py": (
        (3, "141558a1099c01b5"),
    ),
    "check_conversion_identities_cli.py": (
        (111, "d807185f6d35b230"),
    ),
    "check_copy_cli.py": (
        (4, "0611c0361d4edad2"),
    ),
    "check_create_population_cli.py": (
        (5, "ddc005fc3be0aa25"),
    ),
    "check_create_table_vendored_contract_cli.py": (
        (112, "7c31f791652eac73"), (113, "f559d69523c75aa5"),
    ),
    "check_database_ddl_cli.py": (
        (6, "83c1847460b95a6b"),
    ),
    "check_default_privileges_cli.py": (
        (7, "0692bc7de67e48a1"), (8, "cc501e44f3420516"), (9, "060cedc8ea585a38"),
        (10, "4a0f3209467f0a1e"),
    ),
    "check_exact_builtins_cli.py": (
        (11, "d362d318bcf52212"), (12, "5221c6709c5aef0c"), (114, "3a6fca965d552b81"),
    ),
    "check_extended_privileges_cli.py": (
        (13, "b180b7b52aa74972"),
    ),
    "check_extensions_cli.py": (
        (14, "8cad758f88d7f11f"), (15, "ff9d1177da28d4f5"),
    ),
    "check_handler_cli.py": (
        (16, "314e9e20022ffa12"),
    ),
    "check_initial_access_cli.py": (
        (17, "a5a03e8afd3660d9"), (18, "c5f692daa702e6d2"),
    ),
    "check_initial_definitions_cli.py": (
        (19, "f523cb5839434acd"),
    ),
    "check_initial_describe_cli.py": (
        (20, "be8960ba791e3280"), (21, "8552edeb805419b2"),
    ),
    "check_initial_external_registration_cli.py": (
        (22, "f2c68309904ae085"),
    ),
    "check_initial_pl_bodies_cli.py": (
        (23, "9e1504868dad5672"), (24, "aadee337e401d5c5"),
    ),
    "check_initial_pl_entry_flow_cli.py": (
        (25, "176efed1aff8002f"),
    ),
    "check_initial_pl_stock_relations_cli.py": (
        (26, "d4add16e624eef94"), (27, "a3654db0569068f9"),
    ),
    "check_initial_replication_cli.py": (
        (28, "dc2103fd795bac67"), (29, "057819bc8c6f2fcd"),
    ),
    "check_initial_sql_bodies_cli.py": (
        (30, "81254484f2ea12ee"),
    ),
    "check_initial_system_relations_cli.py": (
        (31, "7b91c8b90ac1b42e"), (32, "34220f54ccd43cf2"), (33, "3a374c430c4e130d"),
        (34, "f9a730025e496863"), (35, "d07ac956234ded16"), (36, "396546072ae85390"),
        (37, "12eea2d93adc1576"), (38, "c19ee64f5bb46ee7"), (39, "dfca9cf688045028"),
        (40, "a91f970859a51223"), (41, "b498a3c550766509"), (42, "ca590df7dc7eb1a3"),
        (43, "d302f325fb28c327"), (44, "262e769d1247a9b7"), (45, "e5e887ad55c25ed6"),
        (46, "70208e910ec584d0"), (47, "b652955afc688cb1"), (48, "2147aedc86c7f93a"),
        (49, "2e9cc9a216ff0e36"), (50, "e2ee4806166b812f"), (51, "52415967f0deb967"),
        (52, "99d7483042c068c8"), (53, "3c01e22cffa73e7c"), (54, "6955dad732db7483"),
        (55, "5f8e748ef9dbd2ea"), (56, "a2974d24037083ca"), (57, "131ccd8b296a807f"),
        (58, "4b83a7a5fb762914"), (59, "9411f244eda5172b"), (60, "8acff09fbb0f487b"),
        (61, "8655460bdc8b858f"), (62, "5ab11517801cd62c"), (63, "9d25c8819d9f4ed5"),
        (64, "4f9aadf91e47c57b"), (65, "2280e68c9789acd4"),
    ),
    "check_initial_type_transitions_cli.py": (
        (66, "ce004d4e5880edde"),
    ),
    "check_materialization_cli.py": (
        (67, "27c23e9e14512ea9"),
    ),
    "check_merged_join_cli.py": (
        (68, "c0f56438a63753be"),
    ),
    "check_named_arguments_cli.py": (
        (69, "f680726f8c402799"),
    ),
    "check_object_owner_cli.py": (
        (70, "d7a3745f1d578e1f"),
    ),
    "check_object_privileges_cli.py": (
        (71, "89a3843d6257ea45"),
    ),
    "check_ownership_cli.py": (
        (72, "2d76e53f682d6f3f"),
    ),
    "check_pg_is_predicates_cli.py": (
        (115, "7eb6248842a3f69b"),
    ),
    "check_pg_system_catalog_cli.py": (
        (73, "f7fbc35759d2eeca"), (74, "df434ba87e3a99c5"), (75, "e0468ce0a757cdb0"),
    ),
    "check_plpgsql_foreach_rows_cli.py": (
        (76, "b925d85578a8838a"),
    ),
    "check_postgresql_module_functions.py": (
        (77, "e986845fe436abd6"),
    ),
    "check_prepared_materialization_cli.py": (
        (78, "e82d803298ddf30b"),
    ),
    "check_relation_alterations_cli.py": (
        (79, "ba499fb971565694"),
    ),
    "check_relation_settings_cli.py": (
        (80, "0f489e65f4dd118a"),
    ),
    "check_rename_cli.py": (
        (81, "e82fe1d394cb0c89"), (82, "06da14047ffe4fe9"),
    ),
    "check_replication_cli.py": (
        (83, "d02fabfe0b2d05cf"), (84, "655071cfd3247bd6"), (85, "7d72a404825d284b"),
    ),
    "check_role_settings_cli.py": (
        (86, "d51f61d626c83459"),
    ),
    "check_routine_cli.py": (
        (87, "84f961266353871d"),
    ),
    "check_routine_declaration_options_cli.py": (
        (88, "5347cb0ad30bfeb1"),
    ),
    "check_routine_properties_cli.py": (
        (89, "ae19fecfc248ea25"), (90, "01ac3a34268f3f03"), (116, "1492d57aaa02443f"),
        (117, "40c6e32d5163745e"),
    ),
    "check_routine_type_refs_cli.py": (
        (91, "afd63db65d89ad8b"), (92, "bf26ff1529f4ffb4"),
    ),
    "check_row_policy_cli.py": (
        (93, "e3e45a552cfca926"), (94, "a7b2914aecad5977"),
    ),
    "check_scalar_forms_cli.py": (
        (95, "31c6bb214e7c64e3"),
    ),
    "check_schema_moves_cli.py": (
        (96, "7c120f638e1ec7bf"),
    ),
    "check_schema_table_cli.py": (
        (97, "cc5192a54ceeecea"),
    ),
    "check_security_label_cli.py": (
        (98, "2f06a82f4a876ee5"), (99, "8fe35688d05736a0"),
    ),
    "check_session_guc_cli.py": (
        (100, "585187257b60c770"),
    ),
    "check_sql_extended_invocations_cli.py": (
        (101, "e8fbb22bee902432"),
    ),
    "check_statistics_cli.py": (
        (102, "9be66a5c517bd1d6"),
    ),
    "check_structured_types_cli.py": (
        (103, "da341ec52af9a30d"),
    ),
    "check_subqueries_cli.py": (
        (104, "11a9df8781c0e2dc"),
    ),
    "check_table_ddl_cli.py": (
        (105, "1a72aa5789440d30"),
    ),
    "check_tablespaces_cli.py": (
        (106, "fe569166f62911ea"),
    ),
    "check_text_search_cli.py": (
        (107, "88bd0c0a160268c3"), (108, "8ea8c5c3f147803d"),
    ),
    "check_trigger_cli.py": (
        (109, "ea9a85f9990d0be4"), (110, "57341234c7fa4978"),
    ),
}
CONTROLS = [
    "SELECT c FROM pg_catalog.pg_class AS c",
    "SELECT x FROM pg_proc AS x",
    "SELECT relname FROM pg_class relname",
    "SELECT p.xmin, p.tableoid, p.ctid FROM pg_proc p",
    "SELECT p.xmin FROM pg_roles p",
    "SELECT x.oid FROM pg_class x JOIN pg_namespace x ON true",
    "SELECT oid FROM pg_proc p JOIN pg_class c ON true",
    "SELECT missing FROM pg_class p WHERE oid='absent'::regclass",
    "SELECT c.oid FROM pg_class c WHERE EXISTS (SELECT 1 FROM pg_namespace c WHERE c.relname='x')",
    "SELECT 'absent'::regclass FROM pg_class p WHERE missing",
    "SELECT 'absent'::regnamespace FROM pg_proc p WHERE p.oid='absent'::regclass",
    "SELECT public.no_fn(oid) FROM pg_class",
    "SELECT 1 FROM pg_class WHERE 42 AND oid='absent'::regclass",
    "SELECT current_database() FROM pg_class WHERE oid='pg_temp.missing'::regclass",
    "SELECT c.oid FROM pg_class c ORDER BY 2",
    "SELECT tableoid FROM pg_stats",
    "SELECT oid::regclass::regtype FROM pg_type",
    "SELECT 'pg_catalog.rank()'::regprocedure FROM pg_type",
    "SELECT 'pg_catalog.make_interval(int,int,int,int,int,int,float8)'::regprocedure FROM pg_type",
    "SELECT '<>(bool,boolean)'::regoperator FROM pg_proc",
    "SELECT 'missing[]'::regtype FROM pg_proc",
    "SELECT 'int[]'::regtype FROM pg_proc",
    "SELECT 'pg_catalog.bool[]'::regtype FROM pg_proc",
    "SELECT array_agg(prosqlbody) FROM pg_proc",
    "SELECT json_agg(p.proname ORDER BY p.oid) FILTER (WHERE p.proretset) FROM pg_proc p",
    "SELECT p.prosrc, json_agg(p.prokind) FROM pg_proc p GROUP BY p.oid",
    "SELECT k.v, k.i FROM pg_proc p CROSS JOIN LATERAL unnest(p.proargtypes) WITH ORDINALITY k(v,i)",
    "SELECT g.grantor FROM pg_default_acl d CROSS JOIN LATERAL aclexplode(d.defaclacl) g",
    "SELECT s.x FROM pg_stats t JOIN pg_mcv_list_items(t.most_common_vals) s ON true",
    "SELECT pg_wal_lsn_diff(local_lsn,'a/b') FROM pg_replication_origin_status",
    "SELECT pg_wal_lsn_diff(local_lsn,'123456789/0') FROM pg_replication_origin_status",
    "SELECT m.is_updatable::oid FROM information_schema.views m",
    "SELECT * FROM information_schema.views ORDER BY 200",
    "SELECT json_agg(t) FROM pg_class t",
    "SELECT (SELECT 1 FROM pg_namespace n WHERE relname='x') FROM pg_class c",
    "SELECT json_agg(p.prokind ORDER BY p.not_a_field) FROM pg_proc p",
    "SELECT oid FROM pg_proc WHERE oid IN (SELECT missing FROM pg_am)",
    "SELECT array_agg(adbin) OVER () FROM pg_attrdef",
    "WITH r AS (SELECT oid AS id FROM pg_class) SELECT json_agg(id) FROM r",
    "WITH p AS (SELECT oid FROM pg_type) SELECT absent FROM p",
    "SELECT json_agg(row_to_json(x)) FROM (SELECT oid FROM pg_proc) x",
    "SELECT p.proname FROM pg_proc p UNION ALL SELECT p.prosrc FROM pg_proc p",
    "SELECT p.prosrc FROM pg_proc p UNION ALL SELECT p.proname FROM pg_proc p",
    "SELECT 'x' FROM pg_proc p UNION ALL SELECT p.proname FROM pg_proc p",
    "SELECT p.xmin < p.xmin FROM pg_proc p",
    "SELECT has_column_privilege(p.oid, 1, 'SELECT') FROM pg_proc p",
    "SELECT has_column_privilege(a.attrelid,a.attnum,'SELECT') FROM pg_attribute a",
    "SELECT p.oid, k.r FROM pg_proc p CROSS JOIN LATERAL (SELECT p.proname r) k",
    "SELECT p.oid, k.r FROM pg_proc p CROSS JOIN (SELECT p.proname r) k",
    "SELECT (SELECT json_agg(n.nspname) FROM pg_namespace n WHERE n.oid=p.pronamespace) FROM pg_proc p",
    "SELECT json_agg(p.proname ORDER BY p.oid), p.prosrc FROM pg_proc p GROUP BY p.proname",
    "SELECT p.proname AS x, json_agg(p.oid) FROM pg_proc p GROUP BY x",
    "SELECT count(*) FROM pg_proc p WHERE EXISTS (SELECT 1 FROM pg_proc s ORDER BY p.oid)",
    "SELECT json_agg(p.oid) FROM pg_proc p WHERE EXISTS (SELECT 1 FROM pg_namespace p WHERE p.proname='x')",
    "SELECT ARRAY(SELECT json_build_array(p.oid) FROM pg_proc p) FROM pg_type",
    "SELECT 'int[]'::regtype FROM pg_namespace",
    "SELECT lower(proname ORDER BY missing) FROM pg_proc",
    "SELECT bool_and(proname ORDER BY missing) FROM pg_proc",
    "SELECT bool_and(proretset ORDER BY missing) FROM pg_proc",
    "SELECT array_agg(prosqlbody ORDER BY missing) FROM pg_proc",
    "SELECT json_agg('x' ORDER BY missing) FROM pg_proc",
    "SELECT json_agg(proname ORDER BY missing) FROM pg_proc",
]
FUNCTIONS = [
    "acldefault", "aclexplode", "array_agg", "array_to_string", "bool_and", "bool_or", "boolout", "count",
    "current_database", "current_schema", "current_schemas", "current_setting", "dense_rank", "encode",
    "format_type", "has_column_privilege", "has_database_privilege", "has_foreign_data_wrapper_privilege",
    "has_function_privilege", "has_language_privilege", "has_parameter_privilege", "has_schema_privilege",
    "has_sequence_privilege", "has_table_privilege", "has_tablespace_privilege", "has_type_privilege",
    "json_agg", "json_build_array", "json_build_object", "json_extract_path", "json_object_agg",
    "jsonb_agg", "jsonb_build_array", "jsonb_build_object", "jsonb_extract_path", "jsonb_object_agg",
    "left", "lower", "make_interval", "obj_description", "oidvectortypes", "pg_backend_pid",
    "pg_char_to_encoding", "pg_collation_actual_version", "pg_collation_is_visible",
    "pg_database_collation_actual_version", "pg_encoding_to_char", "pg_event_trigger_table_rewrite_oid",
    "pg_get_expr", "pg_get_statisticsobjdef_expressions", "pg_get_userbyid", "pg_has_role",
    "pg_index_has_property", "pg_mcv_list_items", "pg_my_temp_schema", "pg_replication_origin_advance",
    "pg_replication_origin_progress", "pg_table_is_visible", "pg_tablespace_databases",
    "pg_tablespace_location", "pg_terminate_backend", "pg_type_is_visible", "pg_wal_lsn_diff", "rank",
    "regexp_matches", "regexp_replace", "row_number", "row_security_active", "row_to_json",
    "shobj_description", "split_part", "string_agg", "strpos", "substr", "substring", "to_jsonb",
    "to_regclass", "to_regtype", "ts_token_type", "unnest", "upper", "version",
]


def facts(conn):
    pk = conn.execute("""
        SELECT c.relname::text FROM pg_catalog.pg_index x
        JOIN pg_catalog.pg_class c ON c.oid=x.indrelid
        JOIN pg_catalog.pg_attribute a ON a.attrelid=c.oid AND a.attname='oid'
        WHERE c.relnamespace=11 AND x.indisprimary AND x.indisvalid AND x.indimmediate AND
              x.indnkeyatts=1 AND x.indkey[0]=a.attnum
        ORDER BY c.oid
    """).fetchall()
    functions = conn.execute("""
        SELECT oid,proname,proargtypes::text,proargnames,prorettype,proallargtypes,
               provariadic,pronargdefaults,proretset,prokind
        FROM pg_catalog.pg_proc WHERE pronamespace=11 AND proname=ANY(%s)
        ORDER BY oid
    """, (FUNCTIONS,)).fetchall()
    operators = conn.execute("""
        SELECT oid,oprname,oprleft,oprright,oprresult
        FROM pg_catalog.pg_operator WHERE oprnamespace=11 AND oprname IN ('=', '<>', '||', '+', '-', '<', '>', '<=', '>=')
        ORDER BY oid
    """).fetchall()
    casts = conn.execute("""
        SELECT castsource,casttarget,castcontext,castmethod
        FROM pg_catalog.pg_cast WHERE castsource IN (16,18,19,20,21,22,23,25,26,27,28,30,194,700,
          2205,2206,2277,3220,5017) ORDER BY castsource,casttarget
    """).fetchall()
    return pk, functions, operators, casts



def digest(records):
    return hashlib.sha256(json.dumps(records, sort_keys=True).encode()).hexdigest()


def sources():
    rows = {}
    for file, entries in SOURCES.items():
        expected = dict((h, i) for i, h in entries)
        tree = ast.parse((ROOT / "scripts" / file).read_text())
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, str):
                # Some fixtures store several independent SELECTs together.
                # Only preselected fragments can enter the source list.
                for s in [node.value, *node.value.split(";")]:
                    text = s.strip()
                    key = hashlib.sha256(text.encode()).hexdigest()[:16]
                    if key in expected:
                        require(rows.setdefault(expected[key], text) == text, ("collision", file, key))
        require(all(i in rows for i in expected.values()), ("changed fixture", file, entries))
    result = [rows[i] for i in range(118)]
    require(len(set(result)) == 118 and
            digest(result) == "c33de3e2e1e6e4f350c03e2c20f88684d5325e020da6c46b541672ca5c401566",
            "Reviewed catalog queries changed")
    return result


def other_control(sql, reply, native, tier):
    """Older profiles retain their own evidence and diagnostics."""
    status = reply["status"]
    if status == "unsupported":
        require(reply["evidence"] == "none", (sql, reply))
        return
    if native["status"] == "prepare_error":
        require(status == ("invalid" if tier == "contract" else "rejected") and
                reply["diagnostic"]["code"] == "postgresql." + native["sqlstate"], (sql, reply, native))
        return
    columns = reply.get("outputColumns", [])
    require(status == ("valid" if tier == "contract" else "checked") and
            not native["parameters"] and len(columns) == len(native["columns"]) and all(
                c["name"] == name and same_type(c["type"], typ)
                for c, (name, typ) in zip(columns, native["columns"])), (sql, reply, native))


def check(conn, binary, explicit):
    require(conn.info.server_version == 160015, conn.info.server_version)
    stock = sources()
    metadata = facts(conn)
    sizes = list(map(len, metadata))
    require(sizes == [42, 182, 462, 101] and
            digest(metadata) == "8890d42c5dff483bd44cad93dfac6a1fe7e925437924c0cccca8f6473538a26d",
            ("Catalog facts changed", sizes, digest(metadata)))
    explicit.write_text('{"tables":[]}')
    cache, records, saved, checks = {}, [], [], []
    decisions, controls = Counter(), Counter()
    for i, sql in enumerate(stock + CONTROLS):
        expected, canonical = typed(binary, sql)
        observations, snapshots = [], []
        for spelling in (sql, canonical):
            native = observe(conn, spelling, cache)
            require(native["status"] in ("described", "prepare_error"), (spelling, native))
            observations.append(native)
            current, replay = typed(binary, spelling)
            require(current == expected and canonical == replay, (spelling, current, expected, replay))
            snapshot, rendered = typed(binary, spelling, explicit)
            require(snapshot["profile"] != PROFILE and rendered == canonical, (spelling, snapshot))
            snapshots.append(previous_call(snapshot, native))
            for tier in ("contract", "checked"):
                answer = direct(binary, tier, spelling)
                if tier == "contract":
                    require(answer == current, (spelling, answer, current))
                if i < len(stock) or expected["profile"] == PROFILE:
                    compare(spelling, answer, native, tier)
                else:
                    require(answer["profile"] == current["profile"] and
                            (answer["status"] == "unsupported") == (current["status"] == "unsupported"),
                            (spelling, answer, current))
                    other_control(spelling, answer, native, tier)
        require(observations[0] == observations[1], (sql, canonical, observations))
        require(snapshots[0] == snapshots[1], (sql, canonical, snapshots))
        if i < len(stock):
            decisions[expected["status"]] += 1
            records.append([sql, canonical, observations[0]])
            saved.append(snapshots[0])
        else:
            key = expected["status"]
            if expected["profile"] != PROFILE and key != "unsupported":
                key = "existing_" + key
            controls[key] += 1
            checks.append([sql, canonical, observations[0], expected["profile"], expected["status"]])
    require(decisions == {"valid": 51, "invalid": 67} and
            digest(records) == "3a1c7bcec758f76b8ec32309cfb82b90629b6df38a4f80513c33ed0b947d2ac0",
            ("Unexpected PostgreSQL decisions", decisions, digest(records)))
    # Keep the exact prior reports outside the new SELECT refutations.
    missing = {102: ["public", "items"], 111: ["app", "sample"]}
    kept = [(i, row) for i, row in enumerate(saved) if i not in missing]
    require(digest(kept) == "ff1205266bd817c4417a6b93c6a9b447eb72ff879615ae63c87ad858139fbf71",
            ("Unrelated explicit catalog behavior changed", digest(kept)))
    for i, target in missing.items():
        row = saved[i]
        require(row["status"] == "invalid" and row["refutation"] == "select-dependency" and
                row["diagnostic"]["code"] == "select.missing_regclass" and
                row["staticContract"]["missingRelation"] == target, (stock[i], row))
    require(digest(saved) == "1d9574afa3c6c90c740e8a8a5215fbcebbf280dcd1d31a966c2bd1891a43a6e0",
            ("Explicit catalog behavior changed", digest(saved)))
    require(controls == {"valid": 22, "invalid": 29, "existing_valid": 7, "existing_invalid": 4} and
            digest(checks) == "d36bd4e391f958a01157bc0d3595a5992eaf4ac6c47f1c1958018d4affb05b6c",
            ("Guard decisions changed", controls, digest(checks)))
    return dict(queries=dict(decisions), controls=dict(controls), spellings=2 * (len(records) + len(checks)),
                facts=sizes, facts_sha256=digest(metadata), observed_sha256=digest(records),
                explicit_sha256=digest(saved), controls_sha256=digest(checks))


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
