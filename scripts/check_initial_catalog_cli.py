#!/usr/bin/env python3
"""Check the implicit fresh PostgreSQL catalog and its boundary with supplied snapshots."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import ROOT, EXIT_CODES, invoke
from check_create_schema_cli import native, canonical
from check_index_definitions_cli import INSPECT
from check_postgresql_cli import connection
from check_supplied_indexes_cli import COMPACT as SUPPLIED_INDEX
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


def check_missing_relation(sql, empty, with_table, *, attached=None, guarded=False):
    absent = contract(sql, "valid" if guarded else "invalid", supplied=empty)
    plan = absent["staticContract"]
    if attached:
        assert plan["missingRelation"] == ["missing"] and plan["resolution"] == "closed-tables", absent
        assert absent["diagnostic"]["code"] == attached + ".missing_relation", absent
        assert absent["refutation"] == "closed-" + attached + "-target", absent
    else:
        assert plan["absentPaths"] == [["missing"]] and plan["resolution"] == "closed-relations", absent
        if guarded:
            assert absent["catalogUnchanged"] and absent["skipped"] and absent["removedAddresses"] == [], absent
        else:
            assert absent["diagnostic"]["code"] == "object_drop.missing_relation", absent
            assert absent["refutation"] == "closed-drop-target", absent
    # Supplying the name leaves ownership and attached-object metadata open.
    present = contract(sql, "unsupported", supplied=with_table)
    assert present["diagnostic"]["code"] == (attached or "object_drop") + ".catalog", present
    assert "refutation" not in present and "skipped" not in present, present


def check_scoping(pg):
    with TemporaryDirectory() as directory:
        empty = Path(directory) / "open.json"
        empty.write_text('{"tables":[]}')
        with_table = Path(directory) / "table.json"
        with_table.write_text(json.dumps({"tables": [{"schema": "public", "name": "missing",
            "exposeUnqualified": True, "columns": [{"name": "i", "type": "int", "nullable": True}]}]}))
        for source, code in [
            ("DROP FUNCTION missing_ns.f(missing_type)", "42704"),
            ("DROP FUNCTION f(missing_ns.t)", "3F000"),
            ("DROP FUNCTION f(internal[])", "42704"),
            ("DROP FUNCTION f(OUT missing_type)", "42883"),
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
                if source in {"CALL random()", "CALL version()", "CALL sum(1)"}:
                    compact = contract(sql, "invalid", code, supplied=empty)
                    action = compact["procedureTransition"]
                    kind = "a" if source == "CALL sum(1)" else "f"
                    assert action["issue"] == "42809" and action["signature"]["kind"] == kind
                    assert action["signature"]["schema"] == "pg_catalog" and compact["externalConditions"]
                    contract(sql, "unsupported", supplied=with_table)
                elif source in {"DROP ROUTINE pg_temp.absent()", "DROP FUNCTION concat(text,anyarray)"}:
                    compact = contract(sql, "valid", supplied=empty)
                    action = compact["procedureTransition"]
                    ns, inputs = ("pg_temp", []) if code == "3F000" else ("public", [25, 2277])
                    assert action["schema"] == ns and action["inputOids"] == inputs
                    assert action["targets"] == [32768] and compact["externalConditions"]
                    assert action["removed"] == [dict(catalog="pg_proc", oid=32768, subId=0)]
                    contract(sql, "unsupported", supplied=with_table)
                elif "AS EXECUTE missing" in source:
                    # The compact registry supplies a typed definition. No such entry exists at startup.
                    outcome = "42704" if "TABLESPACE absent" in source else None
                    compact = contract(sql, "invalid" if outcome else "valid", outcome, supplied=empty)
                    cert = compact["preparedProjection"]
                    assert cert["prepared"] == "missing" and cert["sqlstate"] == outcome
                    assert cert["run"] == (not source.startswith("EXPLAIN")) and compact["externalConditions"]
                    contract(sql, "unsupported", supplied=with_table)
                elif source.startswith("CALL ") or source in {
                        "DROP FUNCTION f(varchar(0))", "DROP FUNCTION IF EXISTS pg_catalog.concat"}:
                    from check_role_routine_lookup_cli import restore
                    compact = contract(sql, "invalid", code, supplied=empty)
                    restore(compact, code)
                    contract(sql, "unsupported", supplied=with_table)
                elif source == "DROP FUNCTION f(OUT missing_type)":
                    # OUT arguments do not participate in the input identity.
                    compact = contract(sql, "valid", supplied=empty)
                    assert compact["externalConditions"] and compact["routineDropAction"]["remove"] == [
                        dict(inputTypes=[], kind="f", name="f", signatureOmitted=False)]
                    contract(sql, "unsupported", supplied=with_table)
                elif source == "DROP FUNCTION f(missing_ns.t)":
                    # Resolve the argument type's namespace before routine lookup.
                    from check_initial_standalone_objects_cli import restore
                    compact = contract(sql, "invalid", code, supplied=empty)
                    assert compact["standaloneObjects"]["rule"] == "namespace", compact
                    prior = restore(compact, code)
                    assert prior["diagnostic"]["code"] == "call_environment" and prior["staticContract"]
                    assert prior == contract(sql, "unsupported", supplied=with_table)
                elif source in {"DROP FUNCTION missing_ns.f(missing_type)", "DROP FUNCTION f(internal[])"}:
                    # The stock signature rejects the type before routine lookup.
                    compact = contract(sql, "invalid", code, supplied=empty)
                    assert compact["externalConditions"] and compact["refutation"] == "initial-catalog"
                    assert compact["priorDiagnostic"]["code"] == "call_environment" and compact["staticContract"]
                    contract(sql, "unsupported", supplied=with_table)
                else:
                    contract(sql, "unsupported", supplied=empty)
                native(pg, "BEGIN;" + sql.rstrip(";") + ";ROLLBACK", code)
        # Only the initial catalog and a closed registry establish absence.
        closed = Path(directory) / "empty-registry.json"
        closed.write_text(json.dumps({"tables": [], "routineRegistry": {
            "searchPath": ["public"], "definitions": [],
            "dropConditions": {"mayDropAll": True, "noDependents": True}}}))
        source = "DROP PROCEDURE absent(bigint)"
        for sql in (source, canonical(source)):
            contract(sql, "invalid", "42883")
            native(pg, "BEGIN;" + sql.rstrip(";") + ";ROLLBACK", "42883")
            result = contract(sql, "valid", supplied=empty)
            assert result["profile"] == "sqlean-pg16-drop-routine-v0.1", result
            assert result["routineEffect"] == {
                "kind": "conditional-routine-removal", "target": "procedure",
                "name": "absent", "schema": None, "inputTypes": ["BIGINT"],
                "whenAbsent": "excluded", "whenPresent": "remove-exact-identity",
                "requiresNoDependents": True, "survivors": "preserve-order-and-revalidate"}, result
            assert result["staticContract"]["obligations"] == [
                "routineRegistry", "exact-input-identity", "routine-kind",
                "dropConditions.mayDropAll", "dropConditions.noDependents"], result
            assert not {"routineDropped", "outputRoutineRegistry", "outputCatalog"} & result.keys(), result
            absent = contract(sql, "invalid", supplied=closed)
            assert absent["diagnostic"]["code"] == "drop_routine_missing", absent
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
                if source == "REINDEX SYSTEM CONCURRENTLY postgres":
                    rejected = contract(sql, "invalid", supplied=empty)
                    assert rejected["diagnostic"]["code"] == "index_maintenance.concurrent_system", rejected
                    assert rejected["staticContract"]["obstruction"] == "concurrent_system", rejected
                elif source.startswith(("ANALYZE ", "VACUUM ", "REINDEX TABLE ", "REINDEX (TABLESPACE ")):
                    absent = contract(sql, "invalid", supplied=empty)
                    family = "index_maintenance" if source.startswith("REINDEX ") else "maintenance"
                    assert absent["diagnostic"]["code"] == family + ".missing_relation", absent
                    target = ["nowhere", "t"] if source.startswith("VACUUM ") else ["missing"]
                    assert absent["staticContract"]["missingRelation"] == target, absent
                    if target == ["missing"]:
                        contract(sql, "unsupported", supplied=with_table)
                else:
                    rejected = contract(sql, "invalid", code, supplied=empty)
                    plan = rejected["catalogMaintenance"]
                    assert plan["target"] == source.split()[-1] and plan["sqlstate"] == code
                    assert rejected["externalConditions"]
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
                compact = contract(sql, "valid", supplied=empty)
                plan = compact["catalogMaintenance"]
                assert plan["target"] == target and plan["sqlstate"] is None and compact["externalConditions"]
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
                if source.startswith(("CREATE INDEX ", "CREATE STATISTICS ")) and code in {"42P01", "3F000"}:
                    # The target is absent in both cases. Only the initial
                    # catalog can identify which namespace lookup fails first.
                    reply = contract(sql, "invalid", supplied=empty)
                    assert reply["diagnostic"]["code"] == "stored.missing_table", (sql, reply)
                    assert reply["refutation"] == "closed-table-binding", (sql, reply)
                    assert reply["staticContract"]["resolution"] == "closed-tables", (sql, reply)
                elif source.startswith("CREATE INDEX ") and code == "42501":
                    compact = contract(sql, "invalid", code, supplied=empty)
                    assert compact["controlQuery"] == dict(rule="system-catalog", sqlstate=code), compact
                    assert compact["externalConditions"] and compact["priorDiagnostic"]["code"] == "index_environment"
                    plan = compact["staticContract"]
                    assert (plan["schema"], plan["table"]) == ("pg_catalog", "pg_class"), plan
                    supplied = contract(sql, "unsupported", supplied=with_table)
                    assert supplied["diagnostic"]["code"] == "index_environment" and "controlQuery" not in supplied
                elif source.startswith(("DROP INDEX ", "DROP TRIGGER ")):
                    check_missing_relation(sql, empty, with_table)
                elif source.startswith(("CREATE RULE ", "CREATE TRIGGER ")):
                    check_missing_relation(sql, empty, with_table, attached=source.split()[1].lower())
                elif source.startswith("ALTER STATISTICS "):
                    from check_maintenance_lookup_cli import inspect
                    compact = contract(sql, "invalid", code, supplied=empty)
                    inspect(compact, dict(kind="statistics", state=code))
                    assert compact["externalConditions"], compact
                elif source in {"DROP TABLE public.pg_attrdef CASCADE",
                                "DROP TYPE IF EXISTS no_such_type,pg_catalog.int4"}:
                    from check_object_visibility_cli import restore
                    restore(contract(sql, "invalid", code, supplied=empty), code)
                elif source == "DROP TYPE no_such_type":
                    # The initial catalog proves absence. Tables alone leave type lookup open.
                    reply = contract(sql, "valid", supplied=empty)
                    effect = reply["objectEffect"]
                    assert effect["kind"] == "conditional-object-removal" and effect["catalog"] == "pg_type", reply
                    assert effect["paths"] == [["no_such_type"]] and effect["whenAbsent"] == "excluded", reply
                    assert effect["whenPresent"] == "resolve-authorize-delete" and not effect["ifExists"], reply
                    assert "catalogUnchanged" not in reply and "removedAddresses" not in reply, reply
                elif source.startswith("ALTER TABLE "):
                    reply = contract(sql, "invalid", supplied=empty)
                    assert reply["diagnostic"]["code"] == "alter.missing_table", (sql, reply)
                    assert reply["refutation"] == "closed-alter-target", (sql, reply)
                    assert reply["staticContract"]["missingTable"] == "missing", (sql, reply)
                else:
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
                if sql.startswith("ALTER TABLE IF EXISTS"):
                    absent = contract(form, "valid", supplied=empty)
                    assert absent["catalogUnchanged"] and absent["skipped"], absent
                    assert absent["staticContract"]["missingTable"] == "missing", absent
                elif sql.startswith(("DROP INDEX ", "DROP TRIGGER ")):
                    check_missing_relation(form, empty, with_table, guarded=True)
                elif sql.startswith("ALTER STATISTICS IF EXISTS "):
                    from check_maintenance_lookup_cli import inspect
                    compact = contract(form, "valid", supplied=empty)
                    inspect(compact, dict(kind="statistics", state="00000"))
                    assert compact["externalConditions"], compact
                elif sql.startswith("DROP ROUTINE IF EXISTS"):
                    compact = contract(form, "valid", supplied=empty)
                    action = compact["routineDropAction"]
                    assert action["remove"] == [
                        dict(name="missing", inputTypes=[], kind="f", signatureOmitted=False),
                        dict(name="missing2", inputTypes=["int4"], kind="f", signatureOmitted=False)]
                    assert action["routineDropState"]["closed"] == [
                        dict(catalog="pg_proc", oid=i, subId=0) for i in (32768, 32769)]
                    contract(form, "unsupported", supplied=with_table)
                elif sql.startswith("DROP FUNCTION IF EXISTS"):
                    compact = contract(form, "valid", supplied=empty)
                    assert compact["contextRoutine"] == dict(rule="guarded-function", sqlstate=None,
                                                              absence="42704"), compact
                    assert compact["externalConditions"] and compact["catalogUnchanged"] and compact["skipped"]
                    assert compact["priorDiagnostic"]["code"] == "call_environment"
                    rich = contract(form, "unsupported", supplied=with_table)
                    assert rich["diagnostic"] == compact["priorDiagnostic"] and "contextRoutine" not in rich
                elif sql.startswith("DROP PROCEDURE IF EXISTS"):
                    compact = contract(form, "valid", supplied=empty)
                    assert compact["catalogUnchanged"] and compact["skipped"], compact
                    assert compact["outputCatalog"] == out["outputCatalog"] and compact["externalConditions"]
                    assert compact["staticContract"]["kind"] == "registry-drop-prerequisites"
                    rich = contract(form, "unsupported", supplied=with_table)
                    assert rich["diagnostic"]["code"] == "call_environment"
                    assert compact["snapshotObligation"] == rich["diagnostic"] and "skipped" not in rich
                else:
                    contract(form, "unsupported", supplied=empty)
                native(pg, "BEGIN;" + form.rstrip(";") + ";ROLLBACK")
        # Neither the system namespace nor mixed lists of absent and
        # existing objects allow the all-missing IF EXISTS rule.
        contract("DROP INDEX CONCURRENTLY IF EXISTS pg_type_oid_index", "invalid", "42501")
        contract("DROP TABLE IF EXISTS missing,information_schema.tables", "invalid", "42809")
        contract("CREATE STATISTICS pg_temp.control ON oid,typname FROM pg_catalog.pg_type", "invalid", "42501")
        contract("DROP EXTENSION plpgsql CASCADE", "valid")
        # The same name failed with 42P01 in the bootstrap catalog above.
        # Supplying its heap now determines the physical B-tree key.
        sql = "CREATE INDEX g ON missing(i)"
        for form in (sql, canonical(sql)):
            reply = contract(form, "valid", supplied=with_table)
            assert reply["profile"] == SUPPLIED_INDEX and reply["catalogUnchanged"] is False, reply
            assert reply["externalConditions"] and "outputCatalog" not in reply, reply
            actual = native(pg, "BEGIN; CREATE TABLE missing(i int);" + form.rstrip(";") + ";"
                            + INSPECT.format(name="'g'") + ";ROLLBACK")
            entry, expression, predicate = actual.split("|")
            assert not expression and not predicate, actual
            assert reply["indexDefinition"] == dict(index=json.loads(entry), guarded=False, predicate=None), reply
        sql = "CREATE STATISTICS st ON x,y FROM ONLY (public.items)"
        with_table.write_text(json.dumps({"tables": [{"schema": "public", "name": "items",
            "exposeUnqualified": True, "columns": [{"name": n, "type": "int"} for n in ("x", "y")]}]}))
        for form in (sql, canonical(sql)):
            reply = contract(form, "unsupported", supplied=with_table)
            assert "refutation" not in reply and reply["diagnostic"]["code"] == "statistics.catalog", reply
            native(pg, "BEGIN; CREATE TABLE public.items(x int, y int);" + form.rstrip(";") + ";ROLLBACK")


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
                if source == "SELECT nextval('missing')":
                    # A compact stock binding resolves the regclass argument at parse time.
                    from check_call_actions_cli import inspect
                    reply = contract(sql, "invalid", "42P01", supplied=snapshot)
                    plan, _, _ = inspect(reply, True)
                    assert plan["missingRelation"] == ["missing"] and "refutation" not in reply
                    assert plan["bindings"] == [dict(provider="pg_catalog", name="nextval", actual=["unknown"],
                                                    arguments=["regclass"], result="int8", returnsSet=False,
                                                    defaults=0, omitted=0)]
                elif source == "SELECT 1::no_type":
                    reply = contract(sql, "invalid", "42704", supplied=snapshot)
                    assert reply["expressionResolution"]["name"] == "no_type" and reply["externalConditions"]
                else:
                    # The empty-public premise rules out public.abs, while
                    # a nonempty snapshot retains the signature obligation.
                    reply = contract(sql, "invalid", "42883", supplied=snapshot)
                    proof = reply["standaloneCalls"]
                    assert proof["rule"] == "name-lookup" and proof["sqlstate"] == "42883"
                    assert proof["priorDiagnostic"]["code"] == "function_signature"
                    assert reply["externalConditions"] and "refutation" not in reply
                    rich = Path(directory) / "nonempty.json"
                    rich.write_text('{"tables":[{"name":"u","columns":[{"name":"v","type":"int"}]}]}')
                    pending = json.loads(invoke(["--assurance", "contract", "--schema", str(rich)], stdin=sql).stdout)
                    assert pending["status"] == "unsupported" and "standaloneCalls" not in pending
                    assert pending["diagnostic"] == proof["priorDiagnostic"]
                    assert "staticContract" not in pending
                    obligation = reply["staticContract"]
                    assert obligation["kind"] == "select-application" and obligation["path"] == ["public", "abs"]
                    assert obligation["actualArity"] == 1 and obligation["status"] == "conditional"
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
