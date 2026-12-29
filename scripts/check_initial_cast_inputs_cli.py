#!/usr/bin/env python3
"""PG16.15 temporal casts, event handlers, foreign defaults and view truncation.

Both spellings are pinned before PostgreSQL starts. All DDL runs in isolated,
rollback-only transactions on a fresh private cluster. No cast or trigger
function is invoked, and the TRUNCATE targets are views or indexes.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_initial_definitions_cli import typed
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance


# The first five commands were formerly unresolved stock-action probes.
# The remaining pairs pin generalizations, including errors before a
# server lookup, assignment context, aliases, and TRUNCATE target order.
CASES = [
    ('CREATE CAST (timestamp AS uuid) WITH INOUT', '00000'),
    ('CREATE CAST (numeric AS uuid) WITHOUT FUNCTION', '42P17'),
    ('CREATE EVENT TRIGGER watcher ON sql_drop EXECUTE FUNCTION pg_catalog.version()', '42P17'),
    ('CREATE FOREIGN TABLE uncertain (n date DEFAULT 1) SERVER absent_server', '42804'),
    ('TRUNCATE TABLE information_schema.tables', '42809'),
    ('CREATE CAST (date AS uuid) WITH INOUT AS ASSIGNMENT', '00000'),
    ('CREATE CAST (time AS uuid) WITH INOUT', '00000'),
    ('CREATE CAST (timestamp with time zone AS uuid) WITH INOUT', '00000'),
    ('CREATE CAST (time with time zone AS uuid) WITH INOUT', '00000'),
    ('CREATE CAST (pg_catalog.interval AS uuid) WITH INOUT', '00000'),
    ('CREATE CAST (timestamp AS uuid) WITHOUT FUNCTION', '42P17'),
    ('CREATE CAST (uuid AS numeric) WITHOUT FUNCTION', '42P17'),
    ('CREATE CAST (interval AS uuid) WITHOUT FUNCTION', '42P17'),
    ('CREATE EVENT TRIGGER check_result ON ddl_command_start EXECUTE FUNCTION version()', '42P17'),
    ('CREATE EVENT TRIGGER check_result ON ddl_command_start EXECUTE PROCEDURE pg_catalog.current_database()', '42P17'),
    ('CREATE EVENT TRIGGER check_result ON sql_drop EXECUTE FUNCTION pg_catalog.current_schema()', '42P17'),
    ('CREATE EVENT TRIGGER check_result ON sql_drop EXECUTE FUNCTION public.version()', '42883'),
    ('CREATE FOREIGN TABLE f (d timestamp DEFAULT 1) SERVER absent_server', '42804'),
    ('CREATE FOREIGN TABLE f (d timestamp with time zone DEFAULT 1) SERVER absent_server', '42804'),
    ('CREATE FOREIGN TABLE f (d boolean DEFAULT 1) SERVER absent_server', '42804'),
    ('CREATE FOREIGN TABLE f (d date DEFAULT 0, d integer) SERVER absent_server', '42701'),
    ('CREATE FOREIGN TABLE f (k smallint DEFAULT 7, d date DEFAULT 1) SERVER absent_server', '42804'),
    ('CREATE FOREIGN TABLE f (n numeric DEFAULT 1, t text DEFAULT 9) SERVER absent_server', '42704'),
    ('CREATE FOREIGN TABLE f (n integer DEFAULT 42000, t text DEFAULT 9) SERVER absent_server', '42704'),
    ('CREATE FOREIGN TABLE f (n date DEFAULT 42000) SERVER absent_server', '42804'),
    ('TRUNCATE TABLE pg_catalog.pg_indexes', '42809'),
    ('TRUNCATE pg_catalog.pg_type_oid_index', '42809'),
    ('TRUNCATE ONLY information_schema.views', '42809'),
    ('TRUNCATE postgres.information_schema.columns RESTART IDENTITY CASCADE', '42809'),
    ('TRUNCATE TABLE information_schema.routines, public.missing', '42809'),
]
REVIEWED = "13c443175349420593d8f6fa1004069c8aa485f7d58d4f671268c4d9f454e4dc"
NATIVE = "79442ed5903e4feb7616753506f5c960966f1950b1a5e7946271d4266e335d65"


def snapshot(conn):
    import check_initial_stock_actions_cli as stock
    import check_initial_functions_cli as methods
    import check_initial_system_relations_cli as relations
    stock.stock(conn)
    # Both checks run as read-only metadata queries. Do not invoke a trigger
    # handler or scan the view, even for SQL with a valid signature.
    with conn.transaction(force_rollback=True):
        conn.execute("SET TRANSACTION READ ONLY")
        signatures = list(methods.signatures(conn))
        require(methods.render(signatures) == methods.MODULE.read_text(), "changed pg_proc inventory")
        require(conn.execute("""
            SELECT oid FROM pg_type WHERE typnamespace='pg_catalog'::regnamespace AND typname='event_trigger'
        """).fetchone() == (3838,), "changed event trigger result type")
        info, _ = relations.information_descriptors(conn)
        module = relations.MODULE.read_text()
        actual = module[module.index("private def info0"):module.index("\n\nprivate def Descriptor.table")]
        require(relations.render(info, "info", "informationViews") == actual,
                "changed information_schema view inventory")
        require(conn.execute("""
            SELECT oid,typname,typarray,typlen,typbyval,typalign,typtype
              FROM pg_type WHERE typname IN ('date','time','timestamp','timestamptz','interval','timetz')
               AND typnamespace='pg_catalog'::regnamespace ORDER BY oid
        """).fetchall() == [
            (1082, 'date', 1182, 4, True, 'i', 'b'), (1083, 'time', 1183, 8, True, 'd', 'b'),
            (1114, 'timestamp', 1115, 8, True, 'd', 'b'), (1184, 'timestamptz', 1185, 8, True, 'd', 'b'),
            (1186, 'interval', 1187, 16, False, 'd', 'b'), (1266, 'timetz', 1270, 12, False, 'd', 'b')],
            "changed temporal type layouts")
        require(conn.execute("""
            SELECT casttarget,castcontext FROM pg_cast
             WHERE castsource=23 AND casttarget IN (16,20,21,25,1082,1114,1184,1700) ORDER BY casttarget
        """).fetchall() == [(16, 'e'), (20, 'i'), (21, 'a'), (1700, 'i')],
            "changed integer assignment casts")
        require(conn.execute("""
            SELECT NOT EXISTS(TABLE pg_foreign_server) AND NOT EXISTS(TABLE pg_event_trigger)
              AND NOT EXISTS(SELECT FROM pg_cast WHERE castsource IN (1082,1083,1114,1184,1186,1266,1700)
                             AND casttarget=2950)
              AND EXISTS(SELECT FROM pg_class WHERE relname='pg_indexes' AND relkind='v'
                         AND relnamespace='pg_catalog'::regnamespace)
              AND EXISTS(SELECT FROM pg_class WHERE relname='pg_type_oid_index' AND relkind='i'
                         AND relnamespace='pg_catalog'::regnamespace)
        """).fetchone() == (True,), "expected empty foreign and event catalogs or stock view and index")


def replay(bins, pairs):
    import check_initial_stock_actions_cli as stock
    require(digest(encoded(pairs)) == REVIEWED, "changed input, outcome or rendering")
    rows = []
    with local_cluster(bins) as conn:
        snapshot(conn)
        for source, canonical, code in pairs:
            a, b = [stock.observe(conn, text, None, None) for text in (source, canonical)]
            require(a == b and a[0] == code, (source, code, a, b))
            rows.append(a)
        snapshot(conn)
    require(digest(encoded(rows)) == NATIVE, "changed PG16.15 cast rows or first errors")
    return rows


def check_ddl(result, state, truncate, checked=False):
    from check_supplied_catalog_checks_cli import check
    marker = result["standaloneDDL"]
    require(result["status"] == ("rejected" if checked else "invalid") and result["externalConditions"]
            and result["diagnostic"]["code"] == "postgresql." + state and result["evidence"] == "none"
            and marker == dict(rule="administration" if truncate else "foreign-column", sqlstate=state)
            and result["priorDiagnostic"]["code"] == ("truncate_namespace" if truncate else "foreign_table.catalog"),
            result)
    if state in ("42804", "42809"):
        check(dict(status="unsupported", staticContract=result["staticContract"]), state, conditional=True)
    elif not truncate:
        require(result["staticContract"]["kind"] == "foreign-table-prerequisites", result)


def check_supplied(query, result, state, checked=False):
    from check_supplied_catalog_checks_cli import check
    if state == "42804" or query.startswith("TRUNCATE postgres."):
        check_ddl(result, state, query.startswith("TRUNCATE"), checked)
    elif ((state == "42P17" and query.startswith("CREATE CAST")) or
            (state == "42701" and query.startswith("CREATE FOREIGN TABLE")) or
            (state == "42809" and query.startswith("TRUNCATE"))):
        check(result, state, checked=checked)
    elif state == "42704" and query.startswith("CREATE FOREIGN TABLE"):
        from check_foreign_server_lookup_cli import restore
        request = restore(result, False)["staticContract"]
        require(request["server"] == "absent_server" and request["target"] == ["f"], (query, result))
    else:
        from check_initial_standalone_objects_cli import restore as prior_object
        prior_object(result, state, checked=checked)


def main():
    import check_initial_stock_actions_cli as stock
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    inputs = (args.binary, args.local_bin / "postgres")
    hashes = [digest(p.read_bytes()) for p in inputs]
    pairs = [(query, typed(args.binary, query)[1], code) for query, code in CASES]
    records = replay(args.local_bin, pairs)
    with TemporaryDirectory() as tmp:
        empty = Path(tmp) / "empty.json"
        empty.write_text('{"tables":[]}')
        for (query, canonical, _), record in zip(pairs, records, strict=True):
            for text in (query, canonical):
                result, stable = typed(args.binary, text)
                require(stable == canonical, ("changed rendering", text))
                stock.check(result, record, text, None)
                for tier in ("contract", "checked"):
                    stock.check(assurance(args.binary, text, tier), record, text, None, tier == "checked")
                supplied = typed(args.binary, text, empty)[0]
                check_supplied(query, supplied, record[0])
                if query.startswith("TRUNCATE"):
                    from check_initial_routine_options_cli import assurance as direct
                    require(supplied == direct(args.binary, text, "contract", empty), text)
                    check_supplied(query, direct(args.binary, text, "checked", empty), record[0], True)
    counts = dict(Counter(code for code, _, _ in records))
    require(hashes == [digest(p.read_bytes()) for p in inputs], "binary changed during replay")
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in inputs}, "report overwrites an input")
        report = {"binarySha256": hashes[0], "postgresSha256": hashes[1], "serverVersion": 160015,
                  "counts": counts, "pairs": pairs, "observations": records,
                  "reviewedSha256": REVIEWED, "nativeSha256": NATIVE}
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"Passed {len(records)} PG16.15 paired cast, trigger, foreign and TRUNCATE checks {counts}")


if __name__ == "__main__":
    main()
