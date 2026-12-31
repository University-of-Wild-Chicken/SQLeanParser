#!/usr/bin/env python3
"""Check identity option parsing, sequence ownership and the first generated value."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require, strict_json


HISTORY = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-23-object-removal/new-sql-probe.json"
PIN = "8b82549b6bce9d21509ea766f310a0a74eccaf37565a0c3f7028279abfa5b12c"
SOURCE = "CREATE TABLE t (x {typ} GENERATED ALWAYS AS IDENTITY ({options}));"
FORM = 'CREATE TABLE "t" ("x" {typ} GENERATED ALWAYS AS IDENTITY ({options}));'
# These constants are the only option lists executed in the native server.
GOOD = [
    ("START WITH 5", None), ("START WITH 5 INCREMENT BY 3 CYCLE", None), ("NO CYCLE", None),
    ("SEQUENCE NAME t_s", 'SEQUENCE NAME "t_s"'),
    ("SEQUENCE NAME t_s START WITH 5", 'SEQUENCE NAME "t_s" START WITH 5'),
    ('SEQUENCE NAME public."MiX.ed"', 'SEQUENCE NAME "public"."MiX.ed"'),
    ("MINVALUE 1", None), ("MAXVALUE 20", None), ("NO MINVALUE", None),
    ("CACHE 5", None), ("START WITH 5 CACHE 3", None), ("UNLOGGED", None), ("LOGGED", None),
    ("START 4 RESTART 6", "START WITH 4 RESTART WITH 6"),
    ("START 4 RESTART", "START WITH 4 RESTART"),
    ("START WITH +10", "START WITH 10"),
    ("OWNED BY NONE", 'OWNED BY "none"'),
    ("INCREMENT -2 NO MAXVALUE CYCLE", "INCREMENT BY -2 NO MAXVALUE CYCLE"),
    ("MINVALUE -50 MAXVALUE -3 INCREMENT BY -1 CACHE 4", None),
    ("START WITH 4 RESTART WITH 5 MINVALUE 2 MAXVALUE 6 CACHE 3 CYCLE UNLOGGED", None),
    ('SEQUENCE NAME "seq""uence" START WITH 2', None),
    ("NO MINVALUE NO MAXVALUE INCREMENT BY +3", "NO MINVALUE NO MAXVALUE INCREMENT BY 3"),
]
ERRORS = [
    ("CACHE 0", None, "22023"), ("CACHE -2", None, "22023"), ("INCREMENT 0", "INCREMENT BY 0", "22023"),
    ("MINVALUE 7 MAXVALUE 7", None, "22023"), ("MAXVALUE 4000000000", None, "22023"),
    ("START WITH 6 MAXVALUE 5", None, "22023"), ("RESTART WITH -1", None, "22023"),
    ("CACHE 1e3", None, "22P02"), ("MINVALUE 1.5", None, "22P02"),
    ("START WITH 9223372036854775808", None, "22003"), ("NO MINVALUE MINVALUE 1", None, "42601"),
    ("CACHE 3 CACHE 4", None, "42601"), ("CYCLE NO CYCLE", None, "42601"),
    ("AS BIGINT", None, "42601"), ("AS INTEGER", None, "42601"),
]
OPEN = [
    ("SEQUENCE NAME absent.s", 'SEQUENCE NAME "absent"."s"', "3F000"),
    ("OWNED BY absent.x", 'OWNED BY "absent"."x"', "42P01"),
    ("SEQUENCE NAME t", 'SEQUENCE NAME "t"', "42P07"),
]


def run(binary, sql, path=None):
    cmd = [binary, "--postgres-typed"]
    if path:
        cmd.extend(["--schema", path])
    p = subprocess.run(cmd, input=sql, text=True, capture_output=True, timeout=30)
    r = strict_json(p.stdout)
    require(p.returncode == 0 and r["status"] == "typed" and not p.stderr, (sql, r))
    item, = r["statements"]
    return item


def observe(db, sql, expected):
    from psycopg import Error
    from psycopg.sql import Identifier, SQL

    with db.transaction(force_rollback=True):
        try:
            db.execute(sql, prepare=True)
        except Error as exc:
            require(expected == exc.sqlstate, (sql, exc.sqlstate, exc.diag.message_primary))
            return dict(sqlstate=exc.sqlstate)
        require(expected == "00000", ("unexpected success", sql))
        sequence, = db.execute("""
            SELECT json_build_object('name', c.relname, 'persistence', c.relpersistence,
                'type', s.seqtypid::regtype::text, 'start', s.seqstart, 'increment', s.seqincrement,
                'min', s.seqmin, 'max', s.seqmax, 'cycle', s.seqcycle, 'cache', s.seqcache,
                'dependency', d.deptype, 'column', a.attname, 'identity', a.attidentity, 'notNull', a.attnotnull)
            FROM pg_sequence s JOIN pg_class c ON c.oid=s.seqrelid
            JOIN pg_depend d ON d.classid='pg_class'::regclass AND d.objid=c.oid
            JOIN pg_attribute a ON a.attrelid=d.refobjid AND a.attnum=d.refobjsubid
            WHERE d.refclassid='pg_class'::regclass AND a.attrelid='public.t'::regclass
              AND c.oid=pg_get_serial_sequence('public.t','x')::regclass
        """).fetchone()
        first, called = db.execute(SQL("SELECT last_value, is_called FROM {}").format(
            Identifier("public", sequence["name"]))).fetchone()
        require(not called and db.execute("INSERT INTO t DEFAULT VALUES RETURNING x").fetchone() == (first,),
                ("sequence initialization", sql, first))
        return dict(sqlstate=expected, first=first, **sequence)


def check_storage(result, observed, compact):
    require(result["status"] == "valid", result)
    if compact:
        table = result["tableRegistration"]
    else:
        table, = result["outputCatalog"]["tableStorage"]["stored"]
    props = table["properties"]
    attr, = props["attributes"]
    seq, = props["sequences"]
    settings = seq.get("settings", dict(first=seq["start"], cycle=False, cache=1,
                                         persistence=table["persistence"]))
    projection = {k: v for k, v in seq.items() if k != "settings"}
    require(attr["column"] == seq["column"] and attr["identity"] == "a" and seq["dependency"] == "i"
            and observed == dict(sqlstate="00000", identity="a", notNull=True, **projection, **settings),
            ("sequence projection", observed, projection, settings))


def check_prior(binary, rows):
    for row in rows:
        p = subprocess.run([binary, "--postgres-typed"], input=row["sql"], text=True, capture_output=True,
                           timeout=30)
        r = strict_json(p.stdout)
        require(r["status"] == row["status"] and not p.stderr, (row["sql"], r))
        if p.returncode:
            require(p.returncode == 3 and r["diagnostic"] == row["diagnostic"], r)
        else:
            item, = r["statements"]
            require(item["canonical"] == row["canonical"] and
                    sha256(json.dumps(item["ast"], sort_keys=True).encode()).hexdigest() == row["astSha256"], row)


def cases():
    for typ in ["integer", "smallint", "bigint"]:
        for src, form in GOOD:
            yield typ, src, form or src, "00000", "valid"
    for controls, status in [(ERRORS, "invalid"), (OPEN, "unsupported")]:
        for src, form, code in controls:
            yield "integer", src, form or src, code, status


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    before = sha256(args.binary.read_bytes()).hexdigest()
    data = HISTORY.read_bytes()
    require(sha256(data).hexdigest() == PIN, "unreviewed SQL probe")
    rows = [r for r in strict_json(data)["records"] if r["family"] == "CreateStmt"]
    require(len(rows) == 13 and Counter(r["status"] for r in rows) == {"typed": 3, "typed-unavailable": 10},
            "identity controls")
    if args.baseline:
        check_prior(args.binary, rows)
        print("Prior identity cases matched 3 typed and 10 unavailable")
        return
    observations = []
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin.resolve()) as db:
        path = Path(tmp) / "schema.json"
        path.write_text('{"tables":[]}')
        db.execute("CREATE ROLE sequence_probe NOLOGIN")
        db.execute("GRANT USAGE, CREATE ON SCHEMA public TO sequence_probe")
        db.execute("SET ROLE sequence_probe")
        require(db.info.server_version == 160015 and db.execute("SHOW is_superuser").fetchone() == ("off",),
                "expected PostgreSQL 16.15 ordinary role")
        for i, (typ, src, rendered, code, expected) in enumerate(cases()):
            sql = SOURCE.format(typ=typ, options=src)
            form = FORM.format(typ=typ.upper(), options=rendered)
            if i < len(rows):
                require(rows[i]["sql"] == sql, "probe input changed")
            item = run(args.binary, sql)
            require(item["canonical"] == form, (sql, form, item["canonical"]))
            compact = run(args.binary, sql, path)
            for ref, schema in [(item, None), (compact, path)]:
                other = run(args.binary, form, schema)
                require(ref["ast"] == other["ast"] == item["ast"] and other["canonical"] == form
                        and ref["static"] == other["static"], ("identity round trip", sql))
            native = observe(db, sql, code)
            require(native == observe(db, form, code), ("native round trip", sql))
            require(db.execute("SELECT count(*) FROM pg_class WHERE relnamespace='public'::regnamespace")
                    .fetchone() == (0,), "relation survived rollback")
            initial = item["static"]
            supplied = compact["static"]
            if expected == "valid":
                check_storage(initial, native, False)
                check_storage(supplied, native, True)
            else:
                require(initial["status"] == supplied["status"] == expected, (sql, initial, supplied))
                if expected == "invalid":
                    require(initial["diagnostic"]["code"] == supplied["diagnostic"]["code"] == "postgresql." + code,
                            (sql, initial, supplied))
                    require(supplied["tableDeclarationAction"]["rule"] == "storage-refusal", (sql, supplied))
            observations.append(dict(sql=sql, canonical=form, native=native, initial=initial["status"],
                                     compact=supplied["status"],
                                     astSha256=sha256(json.dumps(item["ast"], sort_keys=True).encode()).hexdigest()))
    require(before == sha256(args.binary.read_bytes()).hexdigest(), "binary changed")
    counts = {key: Counter(r[key] for r in observations) for key in ["initial", "compact"]}
    print("Identity option pairs", len(observations), counts)
    if args.report_json:
        report = dict(postgres=160015, parserSha256=before, counts=counts, cases=observations)
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
