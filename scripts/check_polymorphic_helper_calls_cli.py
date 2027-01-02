#!/usr/bin/env python3
"""Resolve public scalar helpers in polymorphic SQL callers against PostgreSQL 16.15."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_obligations_cli import BASE, typed
from check_polymorphic_search_path_cli import pending, reports, statements
from check_polymorphic_source_calls import digest, encoded, population
from check_polymorphic_table_calls_cli import metadata, setup, collations
from check_polymorphic_targets_cli import format_name
from check_postgresql_cli import sql_identifier
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import canonical_pin, definition, observe


LEGACY_INPUTS = "a9140328ad682bb6066eb2d06f2f703a3d2ba868d28e8d8aba7011427927fb01"
INPUTS = "669516901bc0119789c8e682aa0ffa71cd9eb2d379bdadd890a6fc8528f8d21a"


def installed_form(binary, sql):
    answer = typed(binary, sql)
    label = sql_identifier(answer["static"]["outputRoutine"]["name"])
    return answer["canonical"].replace(label, "public." + label, 1)


def cases(binary, *, baseline=False):
    rows = population(json.loads(BASE.read_bytes()), "sql")
    declarations = {}

    def entry(i, line, query, helper, ddl=None, path=("public",)):
        row = rows[i]
        if i not in declarations:
            original = definition(row)
            canonical = typed(binary, original)["canonical"]
            require(digest(canonical.encode()) == canonical_pin(row, baseline=baseline)
                    and typed(binary, canonical)["canonical"] == canonical, original)
            declarations[i] = (original, canonical), installed_form(binary, original)
        forms, target = declarations[i]
        return i, line, forms, target, query, helper, ddl, path

    def source(i, line):
        item, = [q for n, q in statements(rows[i]["source"]) if n == line]
        return item

    first = ("public", "pg_catalog")
    connections = ("CREATE FUNCTION public.dblink_get_connections() RETURNS text[] "
                   "AS '$libdir/dblink', 'dblink_get_connections' LANGUAGE C PARALLEL RESTRICTED")
    creator = "CREATE TABLE int4_tbl(f1 integer);INSERT INTO int4_tbl VALUES (2147483647),(-1),(0)"
    bleat = installed_form(binary, source(50, 555))
    yield entry(50, 566, source(50, 566), bleat, creator)
    yield entry(0, 439, source(0, 439), connections, path=first)
    yield entry(50, 0, source(50, 566), None, creator)
    yield entry(0, 0, source(0, 439), None, path=first)

    params = [
        ("integer", "k"), ("bigint", "b"), ("numeric", "n"), ("boolean", "flag"),
        ("text", "txt"), ("text", "word"), ("integer[]", "nums"),
        ("numeric[]", "vals"), ("text[]", "letters"),
    ]
    tables = ";".join(setup(50, {}, "", False))
    for typ, col in params:
        helper = f"CREATE FUNCTION public.echo_arg({typ}) RETURNS {typ} LANGUAGE SQL AS 'SELECT $1'"
        wrong = "k" if typ == "boolean" else "flag"
        for term, order in [
            (f"flag, echo_arg({col}), {col}", "1"),
            (f"k>0, {col}, public.echo_arg({col})", "2 DESC"),
            (f"flag, echo_arg({col}), echo_arg({col})", "choice"),
            (f"flag, echo_arg({col}), {col}", "0"),
            (f"flag, echo_arg({wrong}), {col}", "1"),
            (f"flag, echo_arg({col}), {wrong}", "1"),
        ]:
            yield entry(50, 0, f"SELECT k, sql_if({term}) AS choice FROM inputs ORDER BY {order}",
                        helper, tables)
        yield entry(50, 0, f"SELECT sql_if(flag, ghost({col}), {col}) FROM inputs", None, tables)
        targets = ([29, 30] if typ.endswith("[]") else [27, 28] if col in ("k", "b", "n") else [])
        for i in targets:
            for arg in (col, wrong):
                for order in (1, 3):
                    yield entry(i, 0, f"SELECT public.polyf(echo_arg({arg})), k FROM inputs ORDER BY {order}",
                                helper, tables)
        if col in ("word", "k", "b", "n", "txt", "flag"):
            for order in ("1", "0"):
                yield entry(32, 0, f"SELECT polyf(echo_arg({col}), {col}) AS vals FROM inputs ORDER BY {order}",
                            helper, tables)

    for typ, val in [("integer", "1"), ("bigint", "2"), ("numeric", "1.5"),
                     ("boolean", "true"), ("text", "'x'"), ("date", "'2000-01-01'")]:
        for i, name in ((0, "unnest"), (2, "unnest1"), (3, "unnest2")):
            items = f"ARRAY[{val}::{typ},NULL]"
            if i == 3:
                items = "ARRAY[" + items + "]"
            helper = (f"CREATE FUNCTION public.fetch_values() RETURNS {typ}[] LANGUAGE SQL "
                      f"AS $$SELECT {items}$$")
            for order in ("1", "1 DESC", "0", "2"):
                clause = "public." if order == "1 DESC" else ""
                path = ("public",) if clause or i != 0 else first
                sql = f"SELECT * FROM {clause}{name}({clause}fetch_values()) ORDER BY {order}"
                yield entry(i, 0, sql, helper, path=path)


def environment(db, case):
    i, line, forms, target, query, helper, ddl, path = case
    db.execute("SET LOCAL search_path=" + ",".join(path))
    if ddl:
        db.execute(ddl)
    if helper:
        if "dblink_get_connections" in helper:
            db.execute("CREATE EXTENSION dblink")
        else:
            db.execute(helper)
    ctx = metadata(db, query, target)
    ctx["routineRegistry"]["searchPath"] = list(path)
    if helper:
        ctx["routineRegistry"]["definitions"].append(helper)
    return ctx

def compare(args, db, path, case, seen):
    i, line, forms, target, query, helper, ddl, search = case
    with db.transaction(force_rollback=True):
        # PostgreSQL estimates a million rows for unnest2's two subscript
        # generators. Avoid charging a cold LLVM load to the first spelling
        # while keeping observe()'s three-second execution limit for both.
        db.execute("SET LOCAL jit = off")
        ctx = environment(db, case)
        notices = []

        def notice(diagnostic):
            if diagnostic.message_primary.startswith("bleat "):
                notices.append(diagnostic.message_primary)

        if line == 566:
            db.add_notice_handler(notice)
        try:
            native, other = [observe(db, form, query) for form in forms]
        finally:
            if line == 566:
                db.remove_notice_handler(notice)
        require(native == other and native["sqlstate"] != "57014", (case, native, other))
        state = native["sqlstate"]
        labels = collations(db, forms[0], query) if state == "00000" else None
        if line == 439:
            db.execute(forms[0])
            require(db.execute("""SELECT pg_function_is_visible('public.unnest(anyarray)'::regprocedure),
                               pg_function_is_visible('pg_catalog.unnest(anyarray)'::regprocedure),
                               pg_get_function_result('public.dblink_get_connections()'::regprocedure)
                               """).fetchone() == (True, False, "text[]"), "uninstalled helper or hidden user definition")
        elif line == 566:
            require(notices == ["bleat 2147483647", "bleat 0", "bleat 1"] * 2, ("unselected argument", notices))
            require(native["rows"] == [["2147483647", "2147483647"], ["-1", "0"], ["0", "1"]],
                    ("inlined CASE", native))
    result = reports(args, forms, path, ctx)
    doc = result[0]
    key = i, line, state
    if args.baseline:
        pending(result, key)
        require(all("helperCall" not in d for d in result), doc)
    else:
        expected = ["valid", "checked"] if state == "00000" else ["invalid", "rejected"]
        require([d["status"] for d in result] == expected * 2 and all(
            "helperCall" in d and d["externalConditions"] and d["helperCall"] == doc["helperCall"] and
            d.get("diagnostic") == doc.get("diagnostic") for d in result), (key, query, native, str(doc)[:500]))
        report = doc["helperCall"]
        require(report["schema"] == "public" and report["searchPath"] == list(search)
                and report["positions"] and report["helper"] in query, (key, report))
        if state == "00000":
            require(report["stage"] == "body" and
                    [x["evidence"] for x in result] == ["declarative-derivation", "checker-acceptance"] * 2,
                    (key, report))
            cols = report["columns"]
            require([[c["name"], format_name(c["type"])] for c in cols] == native["fields"]
                    and [c["collation"] for c in cols] == labels, (key, query, native, cols, labels))
        else:
            require(doc["diagnostic"]["code"] == "postgresql." + state, (key, doc))
            if helper is None:
                require(report["stage"] == "helper-lookup", (key, doc))
    if key not in seen:
        seen.add(key)
        for form in forms:
            st = typed(args.binary, form, path)["static"]
            body = st.get("bodyAssurance", st)
            require(all(body.get(k) == doc.get(k) for k in ("status", "helperCall", "diagnostic")),
                    (key, body, doc))
    return state, native, labels


def controls(args, db, path, batch):
    for item in batch[:2]:
        _, line, forms, target, query, helper, _, _ = item
        with db.transaction(force_rollback=True):
            ctx = environment(db, item)
            reg = ctx["routineRegistry"]
            if line == 439:
                db.execute(forms[0])
                db.execute("SET LOCAL search_path=public")
                require(db.execute("""SELECT pg_function_is_visible('public.unnest(anyarray)'::regprocedure),
                                   pg_function_is_visible('pg_catalog.unnest(anyarray)'::regprocedure)
                                   """).fetchone() == (False, True), "wrong implicit path")
                hidden = dict(ctx, routineRegistry=dict(reg, searchPath=["public"]))
                pending(reports(args, forms, path, hidden), hidden)
        for extra in (
            dict(routineRegistry=dict(reg, definitions=[target, helper, helper])),
            dict(routineRegistry=dict(reg, definitions=[target, target, helper])),
            dict(routineRegistry=dict(reg, definitions=[target, helper.replace("public.", "elsewhere.")])),
            dict(routineRegistry=dict(reg, searchPath=[])),
            dict(routineNamedCall=query.rstrip(";") + "; SELECT 1"),
            dict(routineInvocationTypes=["integer"]),
        ):
            bad = dict(ctx, **extra)
            answers = reports(args, forms, path, bad)
            pending(answers, bad)
            require(all("helperCall" not in d for d in answers), bad)



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    input_pin = LEGACY_INPUTS if args.baseline else INPUTS
    batch = list(cases(args.binary, baseline=args.baseline))
    seen, results = set(), []
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db, ThreadPoolExecutor(max_workers=4) as pool:
        args.pool = pool
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        path = Path(tmp) / "schema.json"
        controls(args, db, path, batch)
        for case in batch:
            results.append(compare(args, db, path, case, seen))
    counts = Counter(row[0] for row in results)
    require(digest(encoded(batch)) == input_pin
            and digest(encoded(results)) == "4df6c523658fd1bf6f27495f0447a431fb249f88e6ea79178cccac650b45e1bf",
            ("changed nested inputs or native results", digest(encoded(batch)), digest(encoded(results))))
    print("SQL helper calls", len(batch), len({c[2][1] for c in batch}), sum(bool(c[1]) for c in batch),
          dict(sorted(counts.items())), digest(encoded(batch)), digest(encoded(results)))


if __name__ == "__main__":
    main()
