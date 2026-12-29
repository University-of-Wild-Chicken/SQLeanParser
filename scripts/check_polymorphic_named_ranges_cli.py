#!/usr/bin/env python3
"""Specialize SQL bodies with installed user-defined range constructors on PostgreSQL 16.15."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_obligations_cli import BASE, typed
from check_polymorphic_search_path_cli import context, pending, reports, statements
from check_polymorphic_source_calls import digest, encoded, population
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import definition, observe


def cases(binary):
    prefix = "src/test/regress/sql/"
    rows = population(json.loads(BASE.read_bytes()), "sql")
    row = rows[72]
    original = definition(row)
    require(row["source"] == prefix + "rangefuncs.sql" and row["line"] == 419, row)
    setup, = [s for n, s in statements(prefix + "test_setup.sql") if n == 244]
    call, = [s for n, s in statements(row["source"]) if n == 423]
    functions = [
        ("dup", original),
        ("bounds", """CREATE FUNCTION bounds(f1 anyrange, f2 OUT anyelement, f3 OUT anyarray,
          f4 OUT anyrange, f5 OUT anymultirange, f6 OUT bool)
          AS $$SELECT upper(f1), ARRAY[lower(f1), upper(f1)], $1, multirange($1), isempty($1)$$ LANGUAGE sql;"""),
        ("endpoints", """CREATE FUNCTION endpoints(anyrange) RETURNS anyarray
          AS $$SELECT ARRAY[upper($1), pg_catalog.lower($1), upper($1)]$$ LANGUAGE sql;"""),
        ("first_point", """CREATE FUNCTION first_point(x anycompatiblerange) RETURNS anycompatible
          AS $$SELECT pg_catalog.lower(x)$$ LANGUAGE sql;"""),
        ("to_spans", """CREATE FUNCTION to_spans(anycompatiblerange) RETURNS anycompatiblemultirange
          AS $$SELECT pg_catalog.multirange($1)$$ LANGUAGE sql;"""),
        ("copy_span", """CREATE FUNCTION copy_span(anyrange) RETURNS anyrange
          AS $$SELECT $1$$ LANGUAGE sql;"""),
        ("bad_span", """CREATE FUNCTION bad_span(anyrange) RETURNS anyrange
          AS $$SELECT lower($1)$$ LANGUAGE sql;"""),
        ("bad_vector", """CREATE FUNCTION bad_vector(anycompatiblerange) RETURNS anycompatiblearray
          AS $$SELECT upper($1)$$ LANGUAGE sql;"""),
    ]
    multi_inputs = {21, 22, 23, 25, 39, 41, 42, 43}
    named = [(i, typed(binary, definition(rows[i]))["static"]["outputRoutine"]["name"], definition(rows[i]))
             for i in (21, 22, 23, 24, 25, 31, 38, 39, 40, 41, 42, 43, 79, 80, 81, 82, 83)]
    for index, name, decl in [(None, n, s) for n, s in functions] + named:
        canonical = typed(binary, decl)["canonical"]
        forms = decl, canonical
        require(typed(binary, canonical)["canonical"] == canonical, forms)
        installed = canonical.replace(f'"{name}"', f'public."{name}"', 1)
        require(installed != canonical, forms)
        for kind, ddl, low, high in [
                ("textrange", setup, "'aaa'", "'bbb'"),
                ("word_span", 'CREATE TYPE public.word_span AS RANGE (subtype=text, collation="POSIX")',
                 "'aé'", "'éé'"),
                ("count_range", "CREATE TYPE count_range AS RANGE (subtype=int4)", "-17", "3")]:
            args = [f"{low},{high}", f"{low},NULL", f"NULL,{high}", "NULL,NULL",
                    f"{high},{low}", f"{high},{low},'xx'", f"{low},{high},NULL",
                    f"{low},{high},'['", f"{low},{high},true",
                    "1,2" if kind != "count_range" else "1,true"]
            args.extend(f"{low},{low},'{flag}'" for flag in ("[]", "()", "[)", "(]"))
            args.extend([f"{low},{high},'[]'", f"{low},{high},'()'"])
            if index is not None:
                args = [args[i] for i in (0, 2, 4, 10)]
            if kind == "textrange" and name == "dup":
                yield forms, installed, kind, ddl, call, False
            for i, text in enumerate(args):
                target = ("public." if i % 3 == 1 else "") + name
                constructor = ("public." if i % 2 else "") + kind
                star = i % 3 != 1
                arg = f"{constructor}({text})"
                if index in multi_inputs:
                    wrapper = "pg_catalog.multirange" if star else "multirange"
                    arg = f"{wrapper}({arg})"
                sql = "SELECT " + ("* FROM " if star else "") + f"{target}({arg})"
                yield forms, installed, kind, ddl, sql, star


def catalog(db, kind):
    return db.execute("""SELECT r.rngtypid::regtype::text, r.rngsubtype::regtype::text,
                                r.rngmultitypid::regtype::text, c.collname, o.opcname,
                                r.rngcanonical = 0, r.rngsubdiff = 0
                         FROM pg_range r
                         JOIN pg_opclass o ON o.oid = r.rngsubopc
                         LEFT JOIN pg_collation c ON c.oid = r.rngcollation
                         WHERE r.rngtypid = %s::regtype""", (kind,)).fetchone()


def environment(installed, ddl, sql):
    return dict(context(sql, [installed]), routineRangeType=ddl)


def controls(args, path, first):
    forms, installed, _, ddl, sql, _ = first
    ctx = environment(installed, ddl, sql)
    for extra in [
        dict(routineRangeType=ddl.replace("textrange", "other")),
        dict(routineRangeType=ddl.replace('"C"', '"default"')),
        dict(routineRangeType=ddl + " SELECT 1"),
        dict(routineRangeType=ddl.replace("text,", "text, subtype=text,")),
        dict(routineRangeType="CREATE TYPE textrange AS (a int)"),
        dict(routineRegistry={"searchPath": ["public"], "definitions": []}),
        dict(routineRegistry={"searchPath": ["public"], "definitions": [installed, installed]}),
        dict(routineRegistry={"searchPath": ["public"], "definitions": [installed.replace("lower", "upper")]}),
        dict(routineRegistry={"searchPath": ["elsewhere", "public"], "definitions": [installed]}),
        dict(routineNamedCall=sql.replace("textrange", "other.textrange")),
        dict(routineNamedCall=sql.replace("'aaa'", "now()")),
        dict(routineNamedCall=sql.replace(";", " WHERE false")),
        dict(routineInvocationTypes=["int4range"]),
    ]:
        bad = dict(ctx, **extra)
        pending(reports(args, forms, path, bad), bad)


def compare(args, db, path, case):
    forms, installed, kind, ddl, sql, star = case
    with db.transaction(force_rollback=True):
        db.execute(ddl)
        info = catalog(db, kind)
        result, other = [observe(db, f, sql) for f in forms]
        require(result == other, (case, result, other))
        fields = None
        if result["sqlstate"] == "00000":
            expanded = sql if star else sql.replace("SELECT ", "SELECT * FROM ", 1)
            detail = observe(db, forms[0], expanded)
            require(detail["sqlstate"] == "00000", (case, detail))
            fields = detail["fields"]
    answers = reports(args, forms, path, environment(installed, ddl, sql))
    key = case, info, result, str(answers[0])[:650]
    if args.baseline:
        pending(answers, key)
    else:
        state = result["sqlstate"]
        statuses = ["valid", "checked"] if state == "00000" else ["invalid", "rejected"]
        require([d["status"] for d in answers] == statuses * 2 and all(
            d["externalConditions"] and d["namedRangeCall"] == answers[0]["namedRangeCall"] and
            d.get("diagnostic") == answers[0].get("diagnostic") for d in answers), key)
        report = answers[0]["namedRangeCall"]
        require(info[5:] == (True, True) and report["schema"] == "public"
                and [report[k] for k in ("range", "subtype", "multirange", "collation")] == list(info[:4])
                and report["expanded"] == star, key)
        if state == "00000":
            require(report["columns"] == result["fields"] and report["bodyColumns"] == fields, key)
        else:
            require(answers[0]["diagnostic"]["code"] == "postgresql." + state, key)
    return result["sqlstate"], info, result, fields


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    batch = list(cases(args.binary))
    inputs = digest(encoded(batch))
    require(inputs == "b5ec320fb0376a92f6b3d93f6c349076ccb15a6417c6459babfe040b4e3795d6", inputs)
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db, ThreadPoolExecutor(max_workers=4) as pool:
        args.pool = pool
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        db.execute("SET search_path=public")
        path = Path(tmp) / "context.json"
        controls(args, path, batch[0])
        results = [compare(args, db, path, case) for case in batch]
    observations = digest(encoded(results))
    counts = dict(sorted(Counter(row[0] for row in results).items()))
    require(observations == "d01fd3ff9ee0ddcd4289cad6939dea6fc602b7d004128aa23b16807d67c455a7", (observations, counts))
    print("Named range SQL calls", len(batch), len({c[0][1] for c in batch}), 1,
          counts, inputs, observations)


if __name__ == "__main__":
    main()
