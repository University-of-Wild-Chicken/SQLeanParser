#!/usr/bin/env python3
"""Check PostgreSQL catalog vector expressions and prefix-operator binding.

Each selected statement is parsed in a fresh initial catalog with no psql
substitutions or preceding regression objects. The server observes the source
and canonical SELECT with Parse and Describe only. Metadata checks are read-only.
"""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_application_contracts import observe
from check_assurance_cli import EXE
from check_initial_catalog_select_cli import PROFILE as CATALOG, compare, direct
from check_initial_database_transitions_cli import local_cluster
from check_initial_expressions_cli import typed
from check_initial_standalone_calls_cli import compare as compare_call
from check_postgresql_grammar_cli import ROOT, require
from check_postgresql_raw_actions_cli import digest
from check_vendored_postgresql_cli import source_spans

RIVER = ROOT / "fixtures/external_postgresql/sources/river/riverdriver/riverpgxv5/internal/dbsqlc/schema.sql"
SANITY = ROOT / "fixtures/factor_sources/sources/postgres/src/test/regress/sql/opr_sanity.sql"
SOURCES = {
    RIVER: "7317d17f54c69e4bfa6ac2780aecf06787d434cc74d7d728d99226fc64b81eaa",
    SANITY: "a9af06187e52622c54b5ea9965cdedc06eeb2772ab8f189e35ecfa79bd5ada82",
}
RELATIONS = "sqlean-pg16-initial-relations-v0.1"

# Source file, native result, explicit empty-schema diagnostic, expected profile, initial lines.
SOURCE_CASES = [
    (RIVER, "42883", "system_view_snapshot", RELATIONS,
     [2]),
    (RIVER, "42703", "system_catalog_snapshot", CATALOG,
     [11, 21, 37]),
    (RIVER, "42703", "system_view_snapshot", RELATIONS,
     [52]),
    (SANITY, "00000", "relation_binding", CATALOG,
     [25, 219, 229, 246, 256, 268, 285, 298, 308, 313, 318, 339, 353, 367, 1135, 1344, 1366, 1389, 1415]),
    (SANITY, "42883", "relation_binding", CATALOG,
     [867, 943, 964, 1376]),
]
EXAMPLES = [
    ("SELECT array_lower(proargtypes,1) AS lo, array_upper(proargtypes,1) AS hi FROM pg_proc",
     "00000", "relation_binding", CATALOG),
    ("SELECT array_length(proargtypes,1) FROM pg_proc",
     "00000", "relation_binding", CATALOG),
    ("SELECT array_dims(p.proargtypes) d FROM pg_catalog.pg_proc p",
     "00000", "relation_binding", CATALOG),
    ("SELECT array_dims(indclass), array_upper(indkey,1) FROM pg_index",
     "00000", "relation_binding", CATALOG),
    ("SELECT 'internal'::regtype = ANY(proargtypes) AS arg FROM pg_proc",
     "00000", "relation_binding", CATALOG),
    ("SELECT 'int4'::regtype = ALL(proargtypes) AS ints FROM pg_proc",
     "00000", "relation_binding", CATALOG),
    ("SELECT oid::regprocedure, 'shell_in(cstring)'::regprocedure FROM pg_proc",
     "00000", "relation_binding", CATALOG),
    ("SELECT oid::regprocedure, 'shell_out(void)'::regprocedure FROM pg_proc",
     "00000", "relation_binding", CATALOG),
    ("SELECT 'btequalimage'::regproc AS f FROM pg_proc",
     "00000", "relation_binding", CATALOG),
    ("SELECT '\"any\"'::regtype AS pseudo FROM pg_proc",
     "00000", "relation_binding", CATALOG),
    ("SELECT 0::oid = ANY(p.proargtypes) AS present FROM pg_proc p",
     "00000", "relation_binding", CATALOG),
    ("SELECT 1::smallint::oid AS n FROM pg_proc",
     "00000", "relation_binding", CATALOG),
    ("SELECT CASE WHEN proretset THEN 'int4'::regtype ELSE oid END AS c FROM pg_proc",
     "00000", "relation_binding", CATALOG),
    ("SELECT x.oid FROM pg_proc x WHERE x.proname = @missing_name::text",
     "42703", "relation_binding", CATALOG),
    ("SELECT x.oid FROM pg_proc x WHERE x.proname = @proname::text",
     "42883", "relation_binding", CATALOG),
    ("SELECT @no_column::text FROM pg_proc",
     "42703", "relation_binding", CATALOG),
    ("WITH q AS (SELECT @no_name::text FROM pg_proc) SELECT * FROM q",
     "42703", "relation_binding", CATALOG),
    ("SELECT EXISTS (SELECT column_name FROM information_schema.columns WHERE table_name = @column_name::text)",
     "42883", "system_view_snapshot", RELATIONS),
    ("SELECT schema_name FROM information_schema.schemata WHERE schema_name LIKE @not_a_column",
     "42703", "system_view_snapshot", RELATIONS),
    ("SELECT table_name::text FROM information_schema.tables WHERE table_name = @table_name::text",
     "42883", "system_view_snapshot", RELATIONS),
    ("SELECT c.column_name FROM information_schema.columns AS c WHERE c.table_name = @c.table_name::text",
     "42883", "system_view_snapshot", RELATIONS),
    ("SELECT column_name FROM information_schema.columns WHERE table_name LIKE @prefix ORDER BY column_name",
     "42703", "system_view_snapshot", RELATIONS),
    ("SELECT column_name FROM information_schema.columns WHERE table_name = @prefix::text",
     "42703", "system_view_snapshot", RELATIONS),
    ("SELECT column_name FROM information_schema.columns WHERE table_name = @table_name",
     "42883", "system_view_snapshot", RELATIONS),
    ("SELECT p1.oid, ARRAY(SELECT unnest(p1.proargtypes)) AS args FROM pg_proc p1",
     "00000", "relation_binding", CATALOG),
    ("SELECT ARRAY(SELECT i FROM generate_series(1,array_length(proallargtypes,1)) AS g(i)) AS a FROM pg_proc",
     "00000", "relation_binding", CATALOG),
    ("SELECT array_upper(proargtypes, 'invalid') FROM pg_proc",
     "22P02", "relation_binding", CATALOG),
    ("SELECT oid::regprocedure, 'bad_signature(unknown_type)'::regprocedure FROM pg_proc",
     "42704", "relation_binding", CATALOG),
    ("SELECT @proname::text FROM pg_proc",
     "42883", "relation_binding", CATALOG),
    ("SELECT 'shell_in(cstring)'::regprocedure FROM pg_catalog.pg_type",
     "00000", "relation_binding", CATALOG),
    ("SELECT pg_catalog.array_dims(proargtypes) AS a FROM pg_proc",
     "00000", "relation_binding", CATALOG),
    ("SELECT 'btequalimage'::regproc IS DISTINCT FROM oid AS d FROM pg_proc",
     "00000", "relation_binding", CATALOG),
    ("SELECT EXISTS (SELECT schema_name FROM information_schema.schemata WHERE schema_name LIKE @missing)",
     "42703", "system_view_snapshot", RELATIONS),
    ("SELECT EXISTS (SELECT 1 FROM information_schema.columns WHERE column_name = @prefix::text)",
     "42703", "system_view_snapshot", RELATIONS),
    ("SELECT 1 FROM information_schema.schemata WHERE schema_name LIKE @schema_name",
     "42883", "system_view_snapshot", RELATIONS),
    ("SELECT table_name FROM information_schema.views WHERE table_name = @other",
     "42703", "relation_binding", RELATIONS),
    ("SELECT array_upper(proargtypes,'2147483648') AS hi FROM pg_proc",
     "22003", "relation_binding", CATALOG),
    ("SELECT array_upper(proargtypes,'1') AS hi FROM pg_proc",
     "00000", "relation_binding", CATALOG),
    ("SELECT ARRAY(SELECT unnest(indclass)) = ARRAY(SELECT unnest(indcollation)) AS d FROM pg_index",
     "00000", "relation_binding", CATALOG),
    ("SELECT array_lower(proargtypes,0),array_length(proargtypes,0),array_upper(proargtypes,0) FROM pg_proc",
     "00000", "relation_binding", CATALOG),
    ("SELECT array_lower('bad_array',1) FROM pg_proc",
     "42804", "relation_binding", CATALOG),
    ("SELECT p.oid FROM pg_proc p WHERE p.proname = @missing::text OR absent_function(1)",
     "42703", "relation_binding", CATALOG),
    ("SELECT 'pg_catalog.shell_in(cstring)'::regprocedure FROM pg_proc",
     "00000", "relation_binding", CATALOG),
    ("SELECT 'pg_catalog.btequalimage'::regproc FROM pg_amproc",
     "00000", "relation_binding", CATALOG),
    ("SELECT ('shell_in(cstring)'::regprocedure)::oid FROM pg_proc",
     "00000", "relation_binding", CATALOG),
]
GUARDS = [
    ("SELECT 'x' = ANY(proargmodes) AS modes FROM pg_proc", "00000", "valid", None),
    ("SELECT unnest(proargtypes) FROM pg_proc", "00000", "valid", None),
    ("SELECT unnest(indclass), unnest(indkey), unnest(indcollation) FROM pg_index", "00000", "valid", None),
    ("SELECT proargtypes::regtype[] FROM pg_proc", "00000", "valid", None),
    ("SELECT procost > 1, prorows = 0 FROM pg_proc", "00000", "valid", None),
    ("SELECT greatest(pronargs,1) AS n FROM pg_proc", "00000", "valid", None),
    ("SELECT binary_coercible(oid,prorettype) FROM pg_proc", "42883", "invalid", "postgresql.42883"),
    ("SELECT binary_coercible(bad_name,prorettype) FROM pg_proc", "42703", "invalid", "postgresql.42703"),
    ("SELECT missing_col FROM information_schema.columns WHERE table_name = @column_name::text", "42703", "invalid", "postgresql.42703"),
    ("SELECT column_name FROM information_schema.columns WHERE table_name = 't'", "00000", "valid", None),
    ("SELECT p.proargtypes FROM pg_proc p", "00000", "valid", None),
    ("SELECT @1", "00000", "valid", None),
    ("SELECT p.oid FROM pg_proc p WHERE p.proname = 'length'", "00000", "valid", None),
    ("SELECT * FROM absent_table WHERE x = @x::text", "42P01", "invalid", "relation_binding"),
    ("SELECT p.oid FROM pg_proc p WHERE unknown_col = @bad_name::text", "42703", "invalid", "postgresql.42703"),
    ("SELECT pg_catalog.unnest(proargtypes) AS argument FROM pg_proc", "00000", "valid", None),
    ("SELECT x.i FROM generate_series(1,3) x(i)", "00000", "valid", None),
    ("SELECT oid = ANY(proallargtypes) AS a FROM pg_proc", "00000", "valid", None),
    ("SELECT prorettype::regtype = ANY(proallargtypes) AS a FROM pg_proc", "00000", "valid", None),
    ("SELECT indnatts = ANY(indkey::smallint[]) AS a FROM pg_index", "00000", "valid", None),
    ("SELECT array_dims(proallargtypes) AS d FROM pg_proc", "00000", "valid", None),
    ("SELECT a.oid, b.oid FROM pg_proc a, pg_type b WHERE a.oid < b.oid", "00000", "valid", None),
    ("SELECT oid::regprocedure FROM pg_proc WHERE proargtypes::regtype[] IS NOT NULL", "00000", "valid", None),
]


def cases():
    selected = {(path, line): (state, code, profile) for path, state, code, profile, lines in SOURCE_CASES for line in lines}
    found = {}
    for path, key in SOURCES.items():
        require(digest(path) == key, ("source drift", path))
        text = path.read_bytes().decode()
        for kind, start, end in source_spans(text):
            if kind != "sql":
                continue
            pos = path, text.count("\n", 0, start) + 1
            if pos in selected:
                sql = text[start:end].rstrip().removesuffix(";")
                require(pos not in found and sql.lower().startswith(("select ", "with ")), (pos, sql))
                found[pos] = (sql, *selected[pos])
    require(found.keys() == selected.keys() and len(found) == 28, "source selection drift")
    inputs = list(found.values()) + EXAMPLES
    require(len(inputs) == len({row[0] for row in inputs}) == 73 and len(GUARDS) == 23, "coverage drift")
    return inputs


def inventory(conn):
    require(conn.info.server_version == 160015, conn.info.server_version)
    conn.execute("SET default_transaction_read_only=on")
    funcs = conn.execute("""
        SELECT p.proname,oidvectortypes(p.proargtypes),p.prorettype::regtype::text,p.proretset
        FROM pg_catalog.pg_proc p
        WHERE p.pronamespace='pg_catalog'::regnamespace
          AND (p.proname IN ('array_dims','array_length','array_upper','array_lower',
                             'shell_in','shell_out','btequalimage','binary_coercible')
               OR p.proname='generate_series' AND p.proargtypes='23 23'::oidvector
               OR p.proname='unnest' AND p.proargtypes='2277'::oidvector)
    """).fetchall()
    require(set(funcs) == {
        ("array_dims", "anyarray", "text", False),
        ("array_length", "anyarray, integer", "integer", False),
        ("array_lower", "anyarray, integer", "integer", False),
        ("array_upper", "anyarray, integer", "integer", False),
        ("btequalimage", "oid", "boolean", False),
        ("generate_series", "integer, integer", "integer", True),
        ("shell_in", "cstring", "void", False),
        ("shell_out", "void", "cstring", False),
        ("unnest", "anyarray", "anyelement", True),
    }, funcs)
    casts = conn.execute("""
        SELECT castsource::regtype::text,castcontext,castmethod FROM pg_catalog.pg_cast
        WHERE casttarget='oid'::regtype AND castsource IN ('int2'::regtype,'int4'::regtype,
            'int8'::regtype,'regtype'::regtype,'regproc'::regtype)
    """).fetchall()
    require(set(casts) == {("bigint", "i", "f"), ("integer", "i", "b"), ("smallint", "i", "f"),
                           ("regproc", "i", "b"), ("regtype", "i", "b")}, casts)
    prefix = conn.execute("""
        SELECT format_type(oprright,NULL) FROM pg_catalog.pg_operator
        WHERE oprname='@' AND oprkind='l'
    """).fetchall()
    require({n for n, in prefix} == {"bigint", "integer", "smallint", "numeric", "real", "double precision"},
            prefix)


def verdict(doc):
    return doc["status"], doc.get("diagnostic", {}).get("code")


def verify(conn, binary, schema):
    inventory(conn)
    cache, totals = {}, Counter()

    def pair(sql, expected):
        original, canonical = typed(binary, sql)
        rendered, again = typed(binary, canonical)
        require(original == rendered and canonical == again, ("render drift", sql, canonical))
        native = observe(conn, sql, cache)
        require(native == observe(conn, canonical, cache) and native.get("sqlstate", "00000") == expected
                and native["status"] == ("described" if expected == "00000" else "prepare_error"),
                (sql, native, expected))
        return original, canonical, native

    for sql, state, code, profile in cases():
        original, canonical, native = pair(sql, state)
        for text in (sql, canonical):
            require(direct(binary, "contract", text) == original, ("direct report", text))
            for tier, doc in (("contract", original), ("checked", direct(binary, "checked", text))):
                if profile == RELATIONS:
                    status = "invalid" if tier == "contract" else "rejected"
                    require(doc["profile"] == RELATIONS and verdict(doc) == (status, "postgresql." + state)
                            and doc["evidence"] == "none" and doc["externalConditions"]
                            and "outputColumns" not in doc, (sql, doc))
                else:
                    compare(text, doc, native, tier)
            explicit, _ = typed(binary, text, schema)
            if code == "system_view_snapshot" and profile == RELATIONS:
                require(verdict(explicit) == ("invalid", "postgresql." + state) and
                        explicit["systemSource"]["priorReason"] == code and explicit["externalConditions"] and
                        explicit["systemSource"]["rule"] == "binding", ("projected view", text, explicit))
            elif code == "relation_binding":
                require(verdict(explicit) == ("invalid", code), ("explicit schema", text, explicit))
            else:
                compare_call(explicit, native)
                require(explicit["standaloneCalls"]["priorDiagnostic"]["code"] == code, (text, explicit))
        totals[state] += 1

    for sql, state, status, code in GUARDS:
        original, canonical, _ = pair(sql, state)
        require(verdict(original) == (status, code), (sql, original))
        for text in (sql, canonical):
            require(direct(binary, "contract", text) == original, ("prior report", text))
    return totals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin.resolve()) as conn:
        schema = Path(tmp) / "empty.json"
        schema.write_text('{"tables":[]}')
        totals = verify(conn, args.binary, schema)
    print(f"Catalog vector Parse/Describe: {dict(totals)}, both spellings, {len(GUARDS)} guards")


if __name__ == "__main__":
    main()
