#!/usr/bin/env python3
"""Check the implicit fresh PostgreSQL catalog and its boundary with supplied snapshots."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import ROOT, EXIT_CODES, invoke
from check_create_schema_cli import native, canonical
from check_postgresql_cli import connection
from initial_catalog_calls import CALLS

INVENTORY = ROOT / "SQLean/InitialCatalog/Relations.lean"


def inventory(pg):
    names = json.loads(native(pg, """SELECT json_agg(relname ORDER BY relname COLLATE "C")
        FROM pg_class WHERE relnamespace='pg_catalog'::regnamespace"""))
    assert len(names) == len(set(names)) == 264
    assert native(pg, "SELECT count(*) FROM pg_class WHERE relnamespace='public'::regnamespace") == "0"
    assert native(pg, "SELECT count(*) FROM pg_statistic_ext") == "0"
    assert native(pg, "SELECT current_schemas(true)::text") == "{pg_catalog,public}"
    assert native(pg, """SELECT string_agg(amname, ',' ORDER BY amname COLLATE "C")
                          FROM pg_am WHERE amtype='i'""") == "brin,btree,gin,gist,hash,spgist"
    assert native(pg, "SELECT array_agg(amname)::text FROM pg_am WHERE amtype='t'") == "{heap}"
    assert native(pg, "SELECT array_agg(spcname ORDER BY spcname)::text FROM pg_tablespace") == "{pg_default,pg_global}"
    lines = [", ".join(map(json.dumps, names[i:i+4])) for i in range(0, len(names), 4)]
    return """/-! PostgreSQL 16.15 pg_class names in the implicit pg_catalog namespace.
Reproduce with scripts/check_initial_catalog_cli.py --write on a fresh cluster. -/
namespace SQLean.InitialCatalog

def relationNames : List String :=
  [""" + ",\n   ".join(lines) + "]\n\nend SQLean.InitialCatalog\n"


def contract(sql, status, code=None, supplied=None):
    result = None
    for tier in ("contract", "checked"):
        args = ["--assurance", tier]
        if supplied is not None:
            args.extend(["--schema", str(supplied)])
        proc = invoke(args, stdin=sql)
        doc = json.loads(proc.stdout)
        expected = status if tier == "contract" else {"valid": "checked", "invalid": "rejected"}.get(status, status)
        assert (proc.returncode, doc["status"]) == (EXIT_CODES[expected], expected), (sql, doc)
        if code:
            assert doc["diagnostic"]["code"] == "postgresql." + code, (sql, doc)
        if tier == "contract":
            result = doc
    return result


def check_scoping(pg):
    with TemporaryDirectory() as directory:
        empty = Path(directory) / "open.json"
        empty.write_text('{"tables":[]}')
        for source, code in [
            ("DROP FUNCTION missing_ns.f(missing_type)", "42704"),
            ("DROP FUNCTION f(missing_ns.t)", "3F000"),
            ("DROP FUNCTION f(internal[])", "42704"),
            ("DROP FUNCTION f(OUT missing_type)", "42883"),
            ("DROP PROCEDURE absent(bigint)", "42883"),
            ("DROP ROUTINE pg_temp.absent()", "3F000"),
            ("DROP FUNCTION concat(text,anyarray)", "42883"),
            ("DROP FUNCTION f(varchar(0))", "22023"),
            ("DROP FUNCTION IF EXISTS pg_catalog.concat", "2BP01"),
            ("CALL absent(1/0)", "42883"),
            ("CALL absent(a => 1, b => 'x')", "42883"),
            ("CALL public.random()", "42883"),
            ("CALL random()", "42809"),
            ("CALL version()", "42809"),
            ("CALL sum(1)", "42809"),
            ("CALL int4(1)", "42809"),
            ("CREATE TABLE t TABLESPACE absent AS EXECUTE missing(1)", "26000"),
            ("CREATE TEMP TABLE t AS EXECUTE missing(1) WITH NO DATA", "26000"),
            ("EXPLAIN CREATE TABLE absent.t AS EXECUTE missing", "3F000"),
        ]:
            for sql in (source, canonical(source)):
                contract(sql, "invalid", code)
                contract(sql, "unsupported", supplied=empty)
                native(pg, "BEGIN;" + sql.rstrip(";") + ";ROLLBACK", code)
        # The zero-argument now() function is pinned in the bootstrap catalog.
        contract("DROP FUNCTION pg_catalog.now()", "invalid", "2BP01")
        # Standalone execution matters for VACUUM and concurrent REINDEX.
        for source, code in [
            ("ANALYZE missing(a), pg_class", "42P01"),
            ("ANALYZE pg_class, missing", "42P01"),
            ("VACUUM (ANALYZE) nowhere.t", "3F000"),
            ("REINDEX TABLE CONCURRENTLY missing", "42P01"),
            ("REINDEX (TABLESPACE nowhere) INDEX missing", "42704"),
            ("REINDEX SCHEMA nowhere", "3F000"),
            ("REINDEX SYSTEM CONCURRENTLY postgres", "0A000"),
            ("REINDEX DATABASE other", "0A000"),
        ]:
            for sql in (source, canonical(source)):
                contract(sql, "invalid", code)
                contract(sql, "unsupported", supplied=empty)
                native(pg, sql, code)
        for source, action, target in [
            ("VACUUM pg_class", "vacuum", "pg_class"),
            ("REINDEX TABLE pg_class", "reindex table", "pg_class"),
            ("REINDEX SCHEMA pg_catalog", "reindex schema", "pg_catalog"),
            ("REINDEX INDEX pg_class_oid_index", "reindex index", "pg_class_oid_index"),
        ]:
            for sql in (source, canonical(source)):
                result = contract(sql, "valid")
                assert result["initialAdministration"] == {"maintenance": {"action": action, "target": target}}
                contract(sql, "unsupported", supplied=empty)
                native(pg, sql)
        for source, code in [
            ("CREATE STATISTICS pg_temp.control ON x,y FROM missing_table", "42P01"),
            ("CREATE STATISTICS pg_temp.control ON x,y FROM absent.unknown_table", "3F000"),
            ("ALTER STATISTICS absent SET STATISTICS 1", "42704"),
            ("ALTER STATISTICS public.absent SET STATISTICS -1", "42704"),
            ("ALTER STATISTICS pg_temp.absent SET STATISTICS 0", "3F000"),
            ("ALTER STATISTICS unknown_schema.absent SET STATISTICS 0", "3F000"),
            ("ALTER STATISTICS IF EXISTS public.absent SET STATISTICS -2", "22023"),
            ("CREATE INDEX test ON pg_catalog.pg_class(relname)", "42501"),
            ("CREATE INDEX g ON missing(i)", "42P01"),
            ("CREATE INDEX g ON nowhere.missing(i)", "3F000"),
            ("DROP INDEX missing", "42704"),
            ("ALTER TABLE missing ALTER COLUMN a SET STATISTICS 10", "42P01"),
            ("DROP TRIGGER t ON missing", "42P01"),
            ("DROP TABLE public.pg_attrdef CASCADE", "42P01"),
            ("CREATE RULE rr AS ON DELETE TO missing DO INSTEAD NOTHING", "42P01"),
            ("CREATE TRIGGER t BEFORE INSERT ON missing FOR EACH ROW EXECUTE FUNCTION f()", "42P01"),
            ("DROP TYPE no_such_type", "42704"),
            ("DROP TYPE IF EXISTS no_such_type,pg_catalog.int4", "2BP01"),
        ]:
            for sql in (source, canonical(source)):
                contract(sql, "invalid", code)
                contract(sql, "unsupported", supplied=empty)
                native(pg, "BEGIN;" + sql.rstrip(";") + ";ROLLBACK", code)
        for sql in ("DROP ROUTINE IF EXISTS missing(), missing2(int)",
                    "DROP FUNCTION IF EXISTS f(missing_type)", "DROP PROCEDURE IF EXISTS missing_ns.p()",
                    "DROP INDEX IF EXISTS missing", "DROP TRIGGER IF EXISTS t ON missing",
                    "ALTER STATISTICS IF EXISTS absent SET STATISTICS 0",
                    "ALTER STATISTICS IF EXISTS unknown_schema.absent SET STATISTICS 0",
                    "ALTER STATISTICS IF EXISTS public.absent SET STATISTICS 99999",
                    "ALTER TABLE IF EXISTS missing ADD COLUMN v integer"):
            for form in (sql, canonical(sql)):
                out = contract(form, "valid")
                assert out["catalogUnchanged"] and out["skipped"] and out["outputCatalog"] == {"tables": []}
                contract(form, "unsupported", supplied=empty)
                native(pg, "BEGIN;" + form.rstrip(";") + ";ROLLBACK")
        # Neither the system namespace nor mixed lists of absent and
        # existing objects allow the all-missing IF EXISTS rule.
        contract("DROP INDEX CONCURRENTLY IF EXISTS pg_type_oid_index", "invalid", "42501")
        contract("DROP TABLE IF EXISTS missing,information_schema.tables", "invalid", "42809")
        contract("CREATE STATISTICS pg_temp.control ON oid,typname FROM pg_catalog.pg_type", "invalid", "42501")
        contract("DROP EXTENSION plpgsql CASCADE", "valid")
        # A supplied relation changes how the application statement binds.
        sql = "CREATE INDEX g ON missing(i)"
        with_table = Path(directory) / "table.json"
        with_table.write_text(json.dumps({"tables": [{"schema": "public", "name": "missing",
            "exposeUnqualified": True, "columns": [{"name": "i", "type": "int", "nullable": True}]}]}))
        contract(sql, "unsupported", supplied=with_table)
        native(pg, "BEGIN; CREATE TABLE missing(i int);" + sql + ";ROLLBACK")


def check_regclass_signatures(pg):
    """The first argument can require a relation lookup only after overload selection."""
    signatures = {
        "regclass": ["currval", "nextval", "pg_relation_size", "pg_partition_root", "pg_partition_tree",
                     "pg_partition_ancestors",
                     "pg_relation_filenode", "pg_relation_filepath", "pg_indexes_size", "pg_table_size",
                     "pg_total_relation_size", "gin_clean_pending_list", "brin_summarize_new_values"],
        "regclass, bigint": ["setval", "brin_summarize_range", "brin_desummarize_range"],
        "regclass, bigint, boolean": ["setval"],
        "regclass, text": ["pg_relation_size"],
        "regclass, boolean, boolean, text": ["table_to_xml", "table_to_xmlschema", "table_to_xml_and_xmlschema"],
    }
    expected = sorted([name, args, 0, 0] for args, names in signatures.items() for name in names)
    selected = ", ".join("'" + name + "'" for name in sorted({item[0] for item in expected}))
    actual = native(pg, f"""SELECT json_agg(json_build_array(proname, oidvectortypes(proargtypes),
        pronargdefaults, provariadic::int)) FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace
        AND proname IN ({selected})""")
    assert sorted(json.loads(actual)) == expected
    stock = native(pg, """SELECT json_agg(json_build_array(proname, proargtypes::text, prokind,
          pronargdefaults, provariadic::int) ORDER BY proname COLLATE "C")
        FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace AND
        (proname IN ('concat', 'random', 'version') OR (proname='sum' AND proargtypes::text='23'))""")
    assert json.loads(stock) == [["concat", "2276", "f", 0, 2276], ["random", "", "f", 0, 0],
                                 ["sum", "23", "a", 0, 0], ["version", "", "f", 0, 0]]


def check_query_order(pg):
    """Distinguish absence from an unmodeled overload and preserve error order."""
    check_regclass_signatures(pg)
    for examples in CALLS.values():
        for source, code in examples:
            for sql in (source, canonical(source)):
                contract(sql, "invalid", code)
                native(pg, "BEGIN; PREPARE probe AS " + sql.rstrip(";") + ";ROLLBACK", code)
    for code, examples in {
        "42883": [
            "SELECT undeclared('ok'::text, ARRAY[1,2])", "SELECT undeclared('ok', x => 1)",
            "SELECT * FROM undeclared('z') AS x(i int)", "SELECT public.abs(1)",
            "SELECT pg_catalog.undeclared(1)", "SELECT * FROM (SELECT no_f(1)) x",
            "SELECT no_f(1) UNION SELECT 1", "SELECT 'a'::no_type FROM undeclared()",
            "SELECT * FROM no_call(1) JOIN unbound ON true",
        ],
        "42704": ["SELECT 'x'::no_type[]", "SELECT 'x'::public.no_type", "SELECT undeclared()::no_type",
                  "SELECT ('a'::no_type, 5)"],
        "3F000": ["SELECT 'x'::absent.zz", "SELECT absent.fn('test')"],
        "42P01": ["SELECT pg_relation_size('ABSENT')", "SELECT pg_relation_size('public.pg_class')",
                  "SELECT pg_relation_size('unknown.x')", "SELECT nextval('missing')",
                  "SELECT 'z'::regclass"],
    }.items():
        for source in examples:
            for sql in (source, canonical(source)):
                result = contract(sql, "invalid", code)
                assert result["externalConditions"] and result["refutation"] == "initial-catalog"
                native(pg, "BEGIN;" + sql.rstrip(";") + ";ROLLBACK", code)

    # A preparation check suffices. Looking up the object at runtime can
    # still fail for a literal OID, or for a missing file behind an object.
    for sql, code in [
        ("SELECT pg_relation_size('pg_class')", None),
        ("SELECT pg_relation_size('42')", None),
        ("SELECT pg_relation_size('missing',true)", "42883"),
        ("SELECT no_call(1,missing => 2, missing => 3)", "42601"),
        ("SELECT no_call('x'::integer)", "22P02"),
    ]:
        for form in (sql, canonical(sql)):
            reply = json.loads(invoke(["--assurance", "contract"], stdin=form).stdout)
            assert reply.get("refutation") != "initial-catalog", (form, reply)
            if code is not None:
                assert reply["status"] == "invalid" and reply["diagnostic"]["code"] == "postgresql." + code, (form, reply)
            else:
                assert reply["status"] == "valid" and reply["outputColumns"][0]["type"] == "bigint", (form, reply)
            native(pg, "BEGIN; PREPARE probe AS " + form.rstrip(";") + "; ROLLBACK", code)

    with TemporaryDirectory() as directory:
        snapshot = Path(directory) / "open.json"
        snapshot.write_text('{"tables":[]}')
        for source in ("SELECT public.abs(1)", "SELECT nextval('missing')", "SELECT 1::no_type"):
            for sql in (source, canonical(source)):
                reply = json.loads(invoke(["--assurance", "contract", "--schema", str(snapshot)], stdin=sql).stdout)
                assert reply["status"] == "unsupported" and "refutation" not in reply, (sql, reply)
        native(pg, "BEGIN; CREATE FUNCTION public.abs(i int) RETURNS int LANGUAGE sql RETURN i; "
                   "CREATE SEQUENCE missing; CREATE DOMAIN no_type AS int; "
                   "SELECT public.abs(1),nextval('missing'),1::no_type; ROLLBACK")


def check_partition_collations(pg):
    for column_collation, key, expected in [
        ("C", "v", "C"), ("POSIX", "v", "POSIX"), ("C", 'v COLLATE "POSIX"', "POSIX"),
        ("C", "(substr(v, 1))", "C"), ("POSIX", '(substr(v, 1) COLLATE "C")', "C")
    ]:
        source = f'CREATE TABLE partition_probe(v text COLLATE "{column_collation}") PARTITION BY RANGE ({key})'
        for sql in (source, canonical(source)):
            result = contract(sql, "valid")
            entry, = result["outputCatalog"]["tableStorage"]["stored"]
            part, = entry["properties"]["partition"][1]
            actual = native(pg, "BEGIN;" + sql.rstrip(";") + """;SELECT c.collname
                 FROM pg_partitioned_table p JOIN pg_collation c ON p.partcollation[0] = c.oid
                 WHERE p.partrelid = 'partition_probe'::regclass; ROLLBACK""")
            assert part["collation"] == actual == expected, (source, part, actual)
    result = contract("CREATE TEMP TABLE temp_probe(i int PRIMARY KEY)", "valid")
    assert result["outputCatalog"]["tables"][0]["schema"] == "pg_temp"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--local-bin", required=True, type=Path)
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    with connection(args) as pg:
        assert native(pg, "SHOW server_version_num") == "160015"
        generated = inventory(pg)
        if args.write:
            INVENTORY.write_text(generated)
        assert INVENTORY.read_text() == generated
        if not args.write:
            check_scoping(pg)
            check_query_order(pg)
            check_partition_collations(pg)
    print("Verified PostgreSQL 16.15 initial catalog")


if __name__ == "__main__":
    main()
