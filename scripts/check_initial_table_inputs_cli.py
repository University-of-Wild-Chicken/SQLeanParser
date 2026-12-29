#!/usr/bin/env python3
"""Replay reviewed CREATE TABLE inputs, first errors and stored catalog effects
inside forced rollbacks on an isolated PostgreSQL 16.15 server."""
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
from check_standalone_placement_cli import registration
from check_table_declaration_actions_cli import legacy_control


CASES = [
    ('CREATE TABLE t(a text COMPRESSION "default")', '00000'),
    ("CREATE TABLE t(a int DEFAULT ('(1)'::t).a)", '00000'),
    ("CREATE TABLE t(a int DEFAULT length('four'))", '00000'),
    ('CREATE TABLE t(a money) PARTITION BY HASH(a)', '42704'),
    ('CREATE TABLE t(x int4range, y int, EXCLUDE USING gist (x WITH &&) INCLUDE(x))', '00000'),
    ('CREATE TABLE t(x int4range, y int, EXCLUDE USING gist (x WITH &&) INCLUDE(z))', '42703'),
    ('CREATE TABLE t(a int, EXCLUDE USING gist(a WITH &&))', '42704'),
    ("CREATE TABLE t(a int DEFAULT 'not_an_int')", '22P02'),
    ("CREATE TABLE t(a bit(4) DEFAULT '201x')", '22P02'),
    ("CREATE TABLE t(a timestamp DEFAULT '2023-02-29')", '22008'),
    ("CREATE TABLE t(d date CHECK (d < DATE '2001-02-29'))", '22008'),
    ("CREATE TABLE t(a int, g bool GENERATED ALWAYS AS (tableoid = 'missing_target'::regclass) STORED)", '42P01'),
    ('CREATE TABLE t(g int GENERATED ALWAYS AS (t::int + 1) STORED, t date)', '42846'),
    ('CREATE TABLE t(a int DEFAULT now())', '42804'),
    ("CREATE TABLE t(a text DEFAULT pretend.repeatz('x',2))", '3F000'),
    ('CREATE TABLE t(a text, CHECK ((a::never_registered) IS NULL))', '42704'),
    ('CREATE TABLE parent(a int) PARTITION BY LIST(lower(a))', '42883'),
    ('CREATE TABLE parent(a text) PARTITION BY LIST(substr(a,1,2147483648))', '42883'),
    ('CREATE TABLE parent(a int) PARTITION BY LIST((NOT a))', '42804'),
    ('CREATE TABLE t(a int, CHECK (length(a) > 0))', '42883'),
    ('CREATE TABLE t(a int, b int[], CHECK (cardinality(a) = cardinality(b)))', '42883'),
    ('CREATE TABLE t(a int, b int GENERATED ALWAYS AS (nullif(c, 1)) STORED, c int GENERATED ALWAYS AS (a + 1) STORED)', '42P17'),
    ('CREATE TABLE blank (CHECK (badexpr), CHECK(DEFAULT))', '42703'),
    ('CREATE TABLE bad(a int,PRIMARY KEY(z))', '42703'),
    ('CREATE TABLE bad(a int,PRIMARY KEY (a,a))', '42701'),
    ('CREATE TABLE bad(a int PRIMARY KEY,b int PRIMARY KEY)', '42P16'),
    ("CREATE TABLE modifier_t(a custom_typmod('label'))", '42704'),
    ("CREATE TABLE modifier_t(a mod_enum('label'))", '42704'),
    ('CREATE TABLE orders(total text COMPRESSION DEFAULT)', '00000'),
    ("CREATE TABLE inventory(num int DEFAULT ('(526)'::inventory).num)", '00000'),
    ("CREATE TABLE tally(num int DEFAULT pg_catalog.length('words'))", '00000'),
    ('CREATE TABLE blocks(n int, span int4range, EXCLUDE USING gist (span WITH =) INCLUDE(span))', '00000'),
    ('CREATE TABLE coins(s money) PARTITION BY HASH(s)', '42704'),
    ('CREATE TABLE sample_keys(x int, EXCLUDE USING gist(x WITH &&) INCLUDE(missing))', '42703'),
    ('CREATE TABLE sample_keys(x int, EXCLUDE USING gist(x WITH &&))', '42704'),
    ("CREATE TABLE sample_input(n smallint DEFAULT '40000')", '22003'),
    ("CREATE TABLE sample_input(n bigint DEFAULT 'badInt')", '22P02'),
    ("CREATE TABLE sample_input(n bit(6) DEFAULT '01x')", '22P02'),
    ("CREATE TABLE sample_input(t date DEFAULT '1900-02-29')", '22008'),
    ("CREATE TABLE sample_input(t date, CHECK(t < DATE '2007-04-31'))", '22008'),
    ("CREATE TABLE sample_input(g boolean GENERATED ALWAYS AS (tableoid = 'another_missing'::regclass) STORED)", '42P01'),
    ('CREATE TABLE sample_input(d date, g int GENERATED ALWAYS AS (d::int + 2) STORED)', '42846'),
    ('CREATE TABLE sample_input(d int DEFAULT now())', '42804'),
    ("CREATE TABLE sample_input(d text DEFAULT imaginary.foo('x', 3))", '3F000'),
    ('CREATE TABLE sample_input(k int, CHECK((k::missing_t) IS NOT NULL))', '42704'),
    ('CREATE TABLE sample_input(k int) PARTITION BY HASH(length(k))', '42883'),
    ('CREATE TABLE sample_input(k text) PARTITION BY RANGE(substr(k,3,2147483649))', '42883'),
    ('CREATE TABLE sample_input(k int) PARTITION BY HASH((NOT k))', '42804'),
    ('CREATE TABLE sample_input(k int CHECK (lower(k) > 0))', '42883'),
    ('CREATE TABLE sample_input(k int, CHECK(cardinality(k) = 3))', '42883'),
    ('CREATE TABLE sample_input(c int GENERATED ALWAYS AS (nullif(b, 4)) STORED, b int GENERATED ALWAYS AS (n + 3) STORED, n int)', '42P17'),
    ('CREATE TABLE pk_err(k int, PRIMARY KEY (k, missing))', '42703'),
    ('CREATE TABLE pk_err(k int,PRIMARY KEY (k,k,missing))', '42701'),
    ('CREATE TABLE pk_err(a int PRIMARY KEY,b int,c int PRIMARY KEY)', '42P16'),
    ("CREATE TABLE mod_test(a unknown_modifier('unit'))", '42704'),
]
GUARDS = [
    ("CREATE TABLE flags(v int DEFAULT ('(x)'::flags).v)", 'invalid'),
    ("CREATE TABLE flags(v int DEFAULT ('(1)'::flags).other)", 'invalid'),
    ("CREATE TABLE flags(v int DEFAULT ('(1)'::flags).v, w int)", 'invalid'),
    ("CREATE TABLE flags(k int, g bool GENERATED ALWAYS AS (tableoid = 'flags'::regclass) STORED)", 'valid'),
    ("CREATE TABLE flags(k int, g bool GENERATED ALWAYS AS (tableoid = '123'::regclass) STORED)", 'valid'),
    ('CREATE TABLE flags(k int, CHECK ((k::flags) IS NULL))', 'invalid'),
    ("CREATE TABLE flags(a int, b int DEFAULT 'abc', c int DEFAULT now())", 'invalid'),
    ('CREATE TABLE flags(a text COMPRESSION "default", b text COMPRESSION "default")', 'valid'),
    ('CREATE TABLE flags(g int DEFAULT length(12))', 'invalid'),
]
REVIEWED = "8207ca2e28bd8422abcf29f94f9e15b6db4a9623568a40d6f79052e667247fa0"
NATIVE = "516852773242cd7f331514b0d755367b8388a9c19cdaf454e953d5babf175258"


def assumptions(conn):
    require(conn.execute("""
        SELECT current_schemas(true)='{pg_catalog,public}'::name[]
           AND NOT EXISTS(TABLE pg_event_trigger)
           AND NOT EXISTS(SELECT FROM pg_class WHERE relnamespace='public'::regnamespace)
           AND NOT EXISTS(SELECT FROM pg_type WHERE typnamespace='public'::regnamespace)
           AND NOT EXISTS(SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace)
           AND NOT EXISTS(SELECT FROM pg_extension WHERE extname <> 'plpgsql')
           AND NOT EXISTS(SELECT FROM pg_cast
              WHERE castsource='date'::regtype AND casttarget='int4'::regtype
                 OR castsource='timestamptz'::regtype AND casttarget='int4'::regtype AND castcontext<>'e'
                 OR castsource='int8'::regtype AND casttarget='int4'::regtype AND castcontext='i')
           AND NOT EXISTS(SELECT FROM pg_opclass JOIN pg_am ON opcmethod=pg_am.oid
              WHERE opcdefault AND ((amname='gist' AND opcintype='int4'::regtype)
              OR (amname='hash' AND opcintype='money'::regtype)))
           AND to_regprocedure('length(integer)') IS NULL
           AND to_regprocedure('lower(integer)') IS NULL
           AND to_regprocedure('cardinality(integer)') IS NULL
           AND to_regprocedure('substr(text,integer,bigint)') IS NULL
           AND to_regprocedure('length(text)') IS NOT NULL
        """).fetchone() == (True,), "expected the fresh PG16.15 catalog and implicit casts")


def observe(conn, text):
    import psycopg
    require(text.startswith("CREATE TABLE ") and ";" not in text.removesuffix(";"), text)
    with conn.transaction(force_rollback=True):
        try:
            conn.execute(text, prepare=False)
        except psycopg.Error as exc:
            return exc.sqlstate, exc.diag.source_function, None
        rows = conn.execute("""
            SELECT c.relname,a.attname,t.typname,a.attcompression::text,pg_get_expr(d.adbin,d.adrelid)
            FROM pg_class c JOIN pg_attribute a ON c.oid=a.attrelid JOIN pg_type t ON t.oid=a.atttypid
            LEFT JOIN pg_attrdef d ON a.attrelid=d.adrelid AND a.attnum=d.adnum
            WHERE c.relnamespace='public'::regnamespace AND c.relkind='r' AND a.attnum>0
            ORDER BY a.attnum
        """).fetchall()
        indexes = conn.execute("""
            SELECT k.conname, k.conkey, i.indkey::text, i.indnkeyatts, am.amname, op.oprname,
                   ARRAY(SELECT attname FROM pg_attribute WHERE attrelid=i.indexrelid AND attnum>0
                         ORDER BY attnum)
            FROM pg_constraint k JOIN pg_index i ON i.indexrelid=k.conindid
            JOIN pg_class c ON c.oid=i.indexrelid JOIN pg_am am ON am.oid=c.relam
            JOIN pg_operator op ON op.oid=k.conexclop[1]
            WHERE k.connamespace='public'::regnamespace AND k.contype='x'
        """).fetchall()
        return "00000", None, (rows, indexes)


def replay(bins, pairs):
    require(digest(encoded(pairs)) == REVIEWED, "unreviewed table spellings")
    records = []
    with local_cluster(bins) as conn:
        assumptions(conn)
        for query, canonical, code in pairs:
            first, second = (observe(conn, text) for text in (query, canonical))
            require(first == second and first[0] == code, (query, first, second, code))
            records.append(first)
        assumptions(conn)
    require(digest(encoded(records)) == NATIVE, "changed catalog records or first errors")
    return records


def check(result, observation, canonical, executable=False):
    code, _, effect = observation
    valid = code == "00000"
    status = ("checked" if executable else "valid") if valid else ("rejected" if executable else "invalid")
    require(result["status"] == status, (canonical, result))
    if not valid:
        require(result["profile"] == "sqlean-pg16-initial-catalog-v0.1" and
                result["diagnostic"]["code"] == "postgresql." + code and
                result.get("refutation") == "initial-create-table" and "outputCatalog" not in result,
                (canonical, code, result))
        return
    require(result["profile"] == "sqlean-pg16-table-storage-v0.1" and not result["catalogUnchanged"] and
            result["evidence"] == ("checker-acceptance" if executable else "declarative-derivation"),
            (canonical, result))
    rows, keys = effect
    output = result["outputCatalog"]
    table, = output["tables"]
    stored, = output["tableStorage"]["stored"]
    props = stored["properties"]
    require(stored["id"] == ["public", table["name"]] and not props["attributes"], stored)
    for col, (rel, name, ty, compression, default) in zip(table["columns"], rows, strict=True):
        types = {"int4": "INTEGER", "text": "TEXT", "int4range": '"pg_catalog"."int4range"'}
        require((rel, name, types[ty], compression) == (table["name"], col["name"], col["type"], ""),
                (col, rel, name, ty, compression))
        if default is None:
            require("default" not in col, col)
        else:
            written = canonical.split(" DEFAULT ", 1)[1].removesuffix(");")
            require(col["default"] == written, (col, written, default))
            if "length" in written:
                value = written.split("'")[1]
                require(default == f"length('{value}'::text)", (default, written))
            else:
                value = written.split("'")[1]
                require(default == f"('{value}'::{rel}).{name}", (default, written))
    for constraint, (label, conkey, indkey, nkeys, method, op, labels) in zip(
            props["constraints"], keys, strict=True):
        number, = conkey
        key, payload = indkey.split()
        require(nkeys == 1 and key == payload == str(number) and labels[1] == labels[0] + "1" and
                constraint["kind"] == "x" and constraint["name"] == label and
                constraint["definition"] == [method, "var", key, op, "include", payload] and
                ["public", label] in output["tableNamespace"]["relations"], (constraint, keys))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    inputs = [args.binary, args.local_bin / "postgres"]
    hashes = [digest(p.read_bytes()) for p in inputs]
    pairs = [(query, typed(args.binary, query)[1], code) for query, code in CASES]
    records = replay(args.local_bin, pairs)
    declarations = Counter()
    with TemporaryDirectory() as tmp:
        empty = Path(tmp) / "empty.json"
        empty.write_text('{"tables":[]}')
        for (query, canonical, _), record in zip(pairs, records, strict=True):
            for form in (query, canonical):
                result, stable = typed(args.binary, form)
                require(stable == canonical, ("rendering", form))
                check(result, record, canonical)
                for tier in ("contract", "checked"):
                    check(assurance(args.binary, form, tier), record, canonical, tier == "checked")
                explicit = typed(args.binary, form, empty)[0]
                from check_initial_standalone_ddl_cli import previous as before_ddl
                explicit = before_ddl(explicit, result, form)
                if query == "CREATE TABLE blank (CHECK (badexpr), CHECK(DEFAULT))":
                    # The stock cluster fails on badexpr first. DEFAULT in
                    # CHECK independently rules out every successful CREATE.
                    plan = explicit["staticContract"]
                    require(explicit["status"] == plan["status"] == "invalid" and
                            explicit["diagnostic"]["code"] == "ddl.check_default" and
                            explicit["refutation"] == "table-declaration" and
                            plan["kind"] == "table-prerequisites" and
                            plan["resolution"] == "declaration-refutation" and
                            "outputCatalog" not in explicit, (form, explicit))
                elif query in ("CREATE TABLE t(a int DEFAULT length('four'))",
                               "CREATE TABLE tally(num int DEFAULT pg_catalog.length('words'))"):
                    # Compare the conditional registration with the table
                    # whose default expression was checked against pg_attrdef.
                    placed = registration(explicit, None)["table"]
                    initial, = result["outputCatalog"]["tables"]
                    require(placed["name"] == initial["name"] and placed["columns"] == initial["columns"],
                            (form, placed, initial))
                elif query in ("CREATE TABLE t(x int4range, y int, EXCLUDE USING gist (x WITH &&) INCLUDE(x))",
                               "CREATE TABLE blocks(n int, span int4range, EXCLUDE USING gist (span WITH =) INCLUDE(span))"):
                    placed = registration(explicit, None)
                    stored, = result["outputCatalog"]["tableStorage"]["stored"]
                    constraint, = stored["properties"]["constraints"]
                    require(placed["properties"] == stored["properties"] and constraint["kind"] == "x" and
                            set(placed["relations"]) == {stored["id"][1], constraint["name"]} and
                            not placed["table"]["namedKeys"], (form, placed))
                else:
                    if "tableDeclarationAction" in explicit:
                        action = explicit["tableDeclarationAction"]
                        declarations[action["rule"]] += 1
                        if record[0] == "00000":
                            table, = result["outputCatalog"]["tables"]
                            storage, = result["outputCatalog"]["tableStorage"]["stored"]
                            require(action["registration"] == dict(name=table["name"],
                                columns=[col["name"] for col in table["columns"]], primaryKey=table["primaryKey"],
                                domains=[], persistence=storage["persistence"], onCommit=storage["onCommit"]),
                                (form, action, table))
                        explicit = legacy_control(explicit, record[0])
                    require(explicit["status"] == "unsupported",
                            ("fresh cluster used with explicit inventory", form, explicit))
        require(declarations == {"storage-registration": 8, "definition-refusal": 86}, declarations)
        for query, status in GUARDS:
            result, canonical = typed(args.binary, query)
            require(result["status"] == typed(args.binary, canonical)[0]["status"] == status, query)
    counts = dict(Counter(code for code, _, _ in records))
    require([digest(p.read_bytes()) for p in inputs] == hashes, "changed binary during replay")
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in inputs}, "refusing to overwrite inputs")
        report = {"binarySha256": hashes[0], "postgresSha256": hashes[1], "serverVersion": 160015,
                  "counts": counts, "pairs": pairs, "observations": records,
                  "reviewedSha256": REVIEWED, "nativeSha256": NATIVE}
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"Passed {len(records)} paired PG16.15 table declarations and {len(GUARDS)} controls {counts}")


if __name__ == "__main__":
    main()
