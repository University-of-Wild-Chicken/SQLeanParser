#!/usr/bin/env python3
"""Check the fresh-catalog query scopes against PostgreSQL 16.15.

The server receives Parse and Describe for reviewed SELECT probes and
their controls. One projection is also analyzed as a temporary view to
check its collations and against a public overload created in a rolled-back
transaction. Metadata probes verify the stock procedure, operator, cast
and type inventories. No SELECT under test is executed.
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
from check_select_obligations_cli import inspect_pending
from check_session_parameters_cli import direct as supplied

from check_initial_call_contexts_cli import PROFILE as CALL_PROFILE, compare as compare_call

SOURCES = {
    "check_extension_entry_cli.py": (
        (0, "96e021415b4e0a21"),
        (1, "95effd92c7902fcf"),
    ),
    "check_initial_call_contexts_cli.py": (
        (2, "11bd41f1ec87ee08"),
        (3, "e6f36abef4219062"),
        (4, "88935dd85076ee87"),
        (5, "0e61d03ea5f37d65"),
    ),
    "check_initial_catalog_inputs_cli.py": (
        (6, "be2ce73a3b58c17d"),
        (7, "7fe431483a650d04"),
    ),
    "check_initial_catalog_scopes_cli.py": (
        (8, "93f8c654b6497b4f"),
        (9, "b63daca2486690b5"),
        (10, "e2503bb4d5d3cea8"),
        (11, "d97306bfff0028b9"),
        (12, "ffb621bcab162b04"),
        (13, "dd27f32486c5819d"),
        (14, "0bc4ac5c8dc7e91a"),
        (15, "d09e40280d9e5e26"),
        (16, "4ac3244381db63b6"),
        (17, "f43b7000b543233b"),
        (18, "439ea2842003dc0f"),
    ),
    "check_initial_catalog_select_cli.py": (
        (19, "44b049b3247d4f25"),
        (20, "62a1121b110dcc80"),
        (21, "e9f98046a2811c7b"),
        (22, "c4ca7040ecf1bab9"),
        (23, "ff2091f053ab5100"),
        (24, "5f62a7b738f869a0"),
        (25, "b8fd81f5daf7926d"),
        (26, "2616f44f7266e2e3"),
        (27, "497d06b57b166739"),
        (28, "3a47875134aa414c"),
        (29, "6cea3edb5e1f77af"),
    ),
    "check_initial_operator_ddl_cli.py": (
        (30, "9face6efd2e5ca3b"),
        (31, "9aa32d8ac002a66d"),
    ),
    "check_initial_stock_actions_cli.py": (
        (32, "41d4e366b6bcff9a"),
    ),
    "check_initial_table_inputs_cli.py": (
        (33, "82ad68312ded1311"),
        (34, "6137391b37074f78"),
    ),
    "check_invocation_supplements_cli.py": (
        (35, "3972c43a2f027d22"),
    ),
}

CONTROLS = [
    "SELECT json_agg(c) AS j, jsonb_agg(c) AS b FROM pg_type AS c",
    "SELECT json_agg(p) AS j FROM pg_proc p GROUP BY p.oid",
    "SELECT json_agg(oid ORDER BY oid),proname FROM pg_proc GROUP BY oid",
    "SELECT oid AS k,json_agg(typname) FROM pg_type GROUP BY k",
    "SELECT proname AS k,json_agg(oid),prosrc FROM pg_proc GROUP BY k",
    "SELECT json_agg(oid ORDER BY proname) AS a FROM pg_proc WHERE 1",
    "SELECT json_agg(oid) FROM pg_proc GROUP BY proname ORDER BY pronamespace",
    "SELECT json_agg(jsonb_agg(oid)) FROM pg_proc",
    "SELECT json_agg(proname) FILTER (WHERE count(*) = 2) FROM pg_proc",
    "SELECT json_agg(oid) FROM pg_type ORDER BY 1 DESC",
    "SELECT json_agg(oid ORDER BY typname COLLATE missing_collation) FROM pg_type",
    "SELECT json_agg(oid ORDER BY typname COLLATE \"C\") FROM pg_type",
    "SELECT json_agg(oid) FROM pg_type WHERE typnamespace='42'::regnamespace",
    "SELECT json_agg(oid) FROM pg_type WHERE typnamespace='pg_temp'::regnamespace",
    "SELECT json_agg(oid) FROM pg_type WHERE typnamespace='public'::regnamespace",
    "SELECT 1 FROM pg_class WHERE 5 OR oid='absent'::regclass",
    "SELECT 1 FROM pg_class WHERE oid='absent'::regclass OR 5",
    "SELECT 1 FROM pg_class WHERE missing AND oid='absent'::regclass",
    "SELECT 1 FROM pg_class WHERE oid='absent'::regclass AND missing",
    "SELECT json_agg(c.oid) FROM pg_cast c LEFT JOIN pg_type t ON t.oid",
    "SELECT (SELECT oid,proname FROM pg_proc) AS broken FROM pg_type",
    "SELECT (SELECT oid,missing FROM pg_proc) AS broken FROM pg_type",
    "SELECT xmin > xmax AS r FROM pg_class",
    "SELECT has_column_privilege(oid, 2, 'SELECT') FROM pg_class",
    "SELECT array_agg(prosqlbody ORDER BY lower(prosrc)) FROM pg_proc",
    "SELECT array_agg(prosqlbody) OVER (PARTITION BY proname) FROM pg_proc",
    "SELECT bool_or(proname ORDER BY missing) FROM pg_proc",
    "SELECT upper(proname ORDER BY missing) FROM pg_proc",
    "SELECT jsonb_agg(NULL ORDER BY missing) FROM pg_proc",
    "SELECT lower(missing ORDER BY proname) FROM pg_proc",
    "SELECT max(oid),min(oid) FROM pg_proc",
    "SELECT i.indkey::text FROM pg_index AS i",
    "SELECT array_agg(k.conname) FROM pg_constraint k WHERE k.contypid='information_schema.yes_or_no'::regtype",
    "SELECT pg_typeof(ids)::oid,array_length(ids,1)::smallint FROM (VALUES (ARRAY['int','bool'])) AS d(t), LATERAL (SELECT array_agg(a::regtype ORDER BY pos) ids FROM unnest(t) WITH ORDINALITY x(a,pos)) z",
    "SELECT current_schema(), to_regnamespace('a'), to_regprocedure('now()'),quote_ident(current_schema())",
    "SELECT NOT EXISTS (SELECT FROM pg_type WHERE oid='information_schema.yes_or_no'::regtype)",
    "SELECT OPERATOR(pg_catalog.?-) '[(2,3),(5,7)]'::lseg",
    "SELECT OPERATOR(pg_catalog.?|) '(0,0),(1,1)'::line AS answer",
    "SELECT '<doc xmlns:p=\"urn:a\" xmlns:q=\"urn:b\" xmlns:z=\"urn:x\"/>' IS NOT DOCUMENT AS test",
    "SELECT (x.f).n FROM (SELECT information_schema._pg_expandarray(array[9]) AS f) x WHERE bad_name",
    "SELECT pg_notify('y','x'::text COLLATE \"C\")<>pg_catalog.pg_notify('a','b')",
    "SELECT pg_notify('a'::text COLLATE \"C\",'b'::text COLLATE \"POSIX\")=pg_notify('x','y')",
]


FUNCTIONS = [
    "array_subscript_handler", "dispell_init", "count", "array_to_string", "quote_ident", "replace",
    "pg_typeof", "array_length", "to_regnamespace", "to_regprocedure", "min", "max", "lower", "upper",
    "json_agg", "jsonb_agg", "array_agg", "bool_and", "bool_or", "has_column_privilege", "pg_notify",
    "unnest", "current_schema", "pg_my_temp_schema", "pg_get_expr", "current_schemas",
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
        FROM pg_catalog.pg_operator WHERE oprnamespace=11 AND oprname IN ('=', '<>', '||', '+', '-', '<', '>', '<=', '>=', '?|', '?-')
        ORDER BY oid
    """).fetchall()
    casts = conn.execute("""
        SELECT castsource,casttarget,castcontext,castmethod
        FROM pg_catalog.pg_cast WHERE castsource IN (16,18,19,20,21,22,23,25,26,27,28,30,194,700,
          2205,2206,2277,3220,5017,2207,2281,601,628) ORDER BY castsource,casttarget
    """).fetchall()
    required = conn.execute("""
        SELECT t.typname,t.typtype,t.typarray = 0 FROM pg_catalog.pg_type t
        JOIN pg_catalog.pg_namespace n ON t.typnamespace=n.oid
        WHERE (n.nspname='information_schema' AND t.typname='yes_or_no')
           OR (n.nspname='pg_catalog' AND t.typname IN ('pg_node_tree','xid','regtype','lseg','line'))
        ORDER BY t.typname
    """).fetchall()
    require(conn.execute("SHOW xmloption").fetchone() == ("content",), "xmloption=CONTENT")
    return pk, functions, operators, casts, required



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
    result = [rows[i] for i in range(36)]
    require(len(set(result)) == 36 and
            digest(result) == "cef044ef33b56ae8f6f760a1e1511e792516610d1e6353439a4e149af7df16b4",
            "Reviewed SELECT probes changed")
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


def prior_reports(rows, expected):
    """Check each newly exposed binding and retain the prior report for comparison."""
    previous = [row.copy() for row in rows]
    for i, (site, name, arity) in expected.items():
        binding = inspect_pending(previous[i])
        require((binding["site"], binding["path"], binding["actualArity"]) == (site, [name], arity),
                (i, name, binding))
        del previous[i]["staticContract"]
    return previous


def schema_projection(conn, binary, explicit, sql, snapshot, fresh, native):
    """A name-to-text cast now exposes stock table references in later targets."""
    compare(sql, snapshot, native, "contract")
    require(snapshot == fresh and "default search path, an empty public schema" in fresh["externalConditions"][0]
            and snapshot["typePrecision"] == "exact" and "standaloneCalls" not in snapshot, (sql, snapshot))
    contract = supplied(binary, explicit, sql, "contract")
    checked = supplied(binary, explicit, sql, "checked")
    require(contract == snapshot and checked == dict(
        snapshot, assurance="executable", status="checked", evidence="checker-acceptance", typePrecision="family"),
        (sql, snapshot, contract, checked))
    # Describe supplies original names, including duplicates. The view needs
    # distinct aliases and supplies the collation OIDs without reading any rows.
    with conn.transaction(force_rollback=True):
        conn.execute("SET TRANSACTION READ WRITE")
        conn.execute("CREATE TEMP VIEW schema_projection(a,b,c,d,e,f,g,h) AS " + sql)
        fields = conn.execute("""
            SELECT format_type(a.atttypid, a.atttypmod), c.collname
            FROM pg_attribute a LEFT JOIN pg_collation c ON c.oid=a.attcollation
            WHERE a.attrelid='pg_temp.schema_projection'::regclass AND a.attnum>0
            ORDER BY a.attnum""").fetchall()
    require([t for t, _ in fields] == [t for _, t in native["columns"]]
            and [c for _, c in fields] == snapshot["outputCollations"], (sql, fields, snapshot))


def competing_quote_ident(conn, binary, path, source, canonical, stock):
    """An exact public overload beats the implicit cast to pg_catalog.quote_ident(text)."""
    ddl = "CREATE FUNCTION public.quote_ident(name) RETURNS boolean LANGUAGE SQL AS $$SELECT true$$"
    path.write_text(json.dumps(dict(tables=[], routineRegistry=dict(searchPath=["public"], definitions=[ddl]))))
    require(stock["columns"][1] == ["quote_ident", "text"], stock)
    columns = stock["columns"].copy()
    columns[1] = ["quote_ident", "boolean"]
    with conn.transaction(force_rollback=True):
        conn.execute("SET TRANSACTION READ WRITE")
        conn.execute(ddl)
        search, = conn.execute("SELECT current_schemas(true)").fetchone()
        require(search == ["pg_catalog", "public"], search)
        for spelling in (source, canonical):
            native = observe(conn, spelling, {})
            require(native == dict(stock, columns=columns), (spelling, native))
            snapshot, rendered = typed(binary, spelling, path)
            require(rendered == canonical and snapshot["status"] == "unsupported"
                    and snapshot["evidence"] == "none" and "outputColumns" not in snapshot
                    and snapshot["diagnostic"]["code"] == "function_signature"
                    and "competing signature" in snapshot["diagnostic"]["message"], (spelling, snapshot))
            contract = supplied(binary, path, spelling, "contract")
            checked = supplied(binary, path, spelling, "checked")
            require(contract == snapshot and checked == dict(snapshot, assurance="executable"),
                    (spelling, contract, checked))
    require(observe(conn, source, {}) == stock, "The public overload survived rollback")


def missing_relations(conn, binary, explicit, source, conditions):
    """Neither the wrong schema nor an absent relation admits catalog recovery."""
    for name in ("public.pg_proc", "public.missing_application", "pg_catalog.missing_relation"):
        sql = source.replace("FROM pg_proc WHERE", f"FROM {name} WHERE")
        expected, canonical = typed(binary, sql, explicit)
        for spelling in (sql, canonical):
            native = observe(conn, spelling, {})
            require(native == dict(status="prepare_error", sqlstate="42P01"), (spelling, native))
            snapshot, rendered = typed(binary, spelling, explicit)
            require(snapshot == expected and rendered == canonical and snapshot["status"] == "invalid"
                    and snapshot["diagnostic"]["code"] == "postgresql." + native["sqlstate"]
                    and snapshot["profile"] == PROFILE and snapshot["externalConditions"] == conditions
                    and snapshot["refutation"] == "initial-catalog-select" and snapshot["evidence"] == "none"
                    and "outputColumns" not in snapshot, (spelling, snapshot))
            contract = supplied(binary, explicit, spelling, "contract")
            checked = supplied(binary, explicit, spelling, "checked")
            require(contract == snapshot and checked == dict(snapshot, assurance="executable", status="rejected"),
                    (spelling, contract, checked))

    # A missing table in a later subquery cannot preempt an error in an
    # earlier target. Exercise the same projection with both error orders.
    missing = source.replace("FROM pg_proc WHERE", "FROM public.pg_proc WHERE")
    for target, state in (("to_hex(1::smallint)", "42725"), ("CAST('abc' AS int)", "22P02")):
        sql = missing.replace("current_schema(),quote_ident", target + ",quote_ident")
        expected, canonical = typed(binary, sql, explicit)
        for spelling in (sql, canonical):
            native = observe(conn, spelling, {})
            require(native == dict(status="prepare_error", sqlstate=state), (spelling, native))
            snapshot, rendered = typed(binary, spelling, explicit)
            require(snapshot == expected and rendered == canonical
                    and supplied(binary, explicit, spelling, "contract") == snapshot, (spelling, snapshot))
            checked = supplied(binary, explicit, spelling, "checked")
            for reply, status in ((snapshot, "invalid"), (checked, "rejected")):
                require(reply["status"] == status and reply["evidence"] == "none"
                        and reply["diagnostic"]["code"] == "postgresql." + state
                        and "outputColumns" not in reply, (spelling, reply))


def check(conn, binary, explicit):
    require(conn.info.server_version == 160015, conn.info.server_version)
    stock = sources()
    metadata = facts(conn)
    sizes = list(map(len, metadata))
    require(sizes == [42, 89, 469, 102, 6] and
            digest(metadata) == "68596463b028238fa85af6d3039b5b48dfd2c19198bc249e58cdf5f67abf6ab0",
            ("Catalog facts changed", sizes, digest(metadata)))
    explicit.write_text('{"tables":[]}')
    cache, records, saved, checks, explicit_controls = {}, [], [], [], []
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
            require(rendered == canonical, (spelling, rendered))
            if i == 1:
                schema_projection(conn, binary, explicit, spelling, snapshot, current, native)
            else:
                require(snapshot["profile"] not in (PROFILE, CALL_PROFILE), (spelling, snapshot))
            snapshots.append(previous_call(snapshot, native))
            for tier in ("contract", "checked"):
                answer = direct(binary, tier, spelling)
                if tier == "contract":
                    require(answer == current, (spelling, answer, current))
                if expected["profile"] == CALL_PROFILE:
                    compare_call(spelling, answer, native, tier)
                elif i < len(stock) or expected["profile"] == PROFILE:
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
            explicit_controls.append(snapshots[0])
            key = expected["status"]
            if expected["profile"] not in (PROFILE, CALL_PROFILE) and key != "unsupported":
                key = "existing_" + key
            controls[key] += 1
            checks.append([sql, canonical, observations[0], expected["profile"], expected["status"]])
    require(decisions == {"valid": 15, "invalid": 21} and
            digest(records) == "bb28dd9a1bc6f3de2ede7810f6f0cad629f6c93a220f82abd80d28f974a54be2",
            ("Unexpected PostgreSQL decisions", decisions, digest(records)))
    competing_quote_ident(conn, binary, explicit.with_name("visible.json"), *records[1])
    missing_relations(conn, binary, explicit, stock[1], saved[1]["externalConditions"])
    require(digest(saved) == "2ea46f8d19ad77b11470e1e65235587ee0962435b4cd70844817f213065f4308",
            ("Explicit catalog projections changed", digest(saved)))
    # Replay the historical hashes separately. Prior binary afed2aa65c85
    # reported the same current_schema() obligation at 1 and 35, with
    # different messages for the unresolved function signature.
    historical = saved.copy()
    historical[1] = dict(saved[35], diagnostic=dict(code="function_signature",
        message="These arguments require inference outside the exact built-in signature profile"))
    schema = ("target", "current_schema", 0)
    notify = ("operand", "pg_notify", 2)
    prior = prior_reports(historical, {1: schema, 5: notify, 6: ("operand", "pg_my_temp_schema", 0), 35: schema})
    prior_controls = prior_reports(explicit_controls, {34: schema, 40: notify, 41: notify})
    require(digest(prior_controls) == "9c2f806c410bca9248504399c3a6ef3d59fe01a02a2a856bd6eb4caaf2de23be" and
            digest(explicit_controls) == "744d34614a12dfde965c3496d12506f753a7bd87fd6b2873bd7985e3202733fb",
            ("Explicit controls changed", digest(prior_controls), digest(explicit_controls)))
    missing = {8: ["absent"]}
    kept = [(i, row) for i, row in enumerate(prior) if i not in missing]
    require(digest(kept) == "1708807c770c8ee951ff8dd7a1dc99395cc404f94581d9a8d5bfa11006159cc5",
            ("Unrelated explicit catalog behavior changed", digest(kept)))
    for i, target in missing.items():
        row = saved[i]
        require(row["status"] == "invalid" and row["refutation"] == "select-dependency" and
                row["diagnostic"]["code"] == "select.missing_regclass" and
                row["staticContract"]["missingRelation"] == target, (stock[i], row))
    require(digest(prior) == "54132099cfd6226e5b865aea38a42e39925e8cede3e107d96518433523d23268" and
            digest(historical) == "6301af5c8f017cd194e1dad1adad4c20d8963a14cc5903b2dbc6f5bc3d4e8b6c",
            ("Explicit catalog behavior changed", digest(prior), digest(historical)))
    require(controls == {"valid": 14, "invalid": 23, "existing_valid": 2, "existing_invalid": 3} and
            digest(checks) == "710d77cad6f6d4cde24234b11fabcd6314e41b5a4e128816ac8e0ecee558b389",
            ("Guard decisions changed", controls, digest(checks)))
    return dict(queries=dict(decisions), controls=dict(controls), spellings=2 * (len(records) + len(checks)),
                facts=sizes, facts_sha256=digest(metadata), observed_sha256=digest(records),
                explicit_sha256=digest(saved), controls_sha256=digest(checks), missing_relation_spellings=6,
                earlier_error_spellings=4, competing_overload_spellings=2)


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
