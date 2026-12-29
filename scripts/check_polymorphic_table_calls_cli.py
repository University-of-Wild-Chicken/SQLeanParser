#!/usr/bin/env python3
"""Check positional polymorphic SQL callers and stock overload resolution on PostgreSQL 16.15."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from unittest.mock import patch

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_source_bodies import SOURCES
from check_polymorphic_obligations_cli import BASE, typed
from check_polymorphic_search_path_cli import context, pending, reports, statements
from check_polymorphic_source_calls import digest, encoded, population
from check_polymorphic_targets_cli import format_name
from check_postgresql_cli import sql_identifier
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import definition, observe
from collation_source_contracts import builtin_snapshot

INPUTS = "b5c0f60e110fba33251c3c97b257bd68cb9bcd96e94e279b99b8ff64c437b856"
RESULTS = "f23b62d93bfce41ad020dc136e243cd0d8ac088e7922acc9ab369250d0bc0c9b"
ORIGINAL = {4: (327, 328, 329), 5: (338, 339, 340), 6: (196, 197),
            29: (29,), 30: (39,), 50: (568,), 53: (711,), 54: (682, 683, 684, 685)}
COLUMNS = {"k": "integer", "val": "integer", "b": "bigint", "n": "numeric", "flag": "boolean",
           "txt": "text", "word": "text", "nums": "integer[]", "vals": "numeric[]",
           "letters": "text[]", "span": "int4range", "spans": "int4multirange"}


@contextmanager
def cluster(bins, tmp):
    # Generate only private locale trees. initdb need not enumerate either
    # locale and the system locale archive stays unchanged.
    for name in ("en_US", "sv_SE"):
        subprocess.run(["localedef", "--no-archive", "-i", name, "-f", "UTF-8", str(tmp / (name + ".utf8"))],
                       check=True, capture_output=True)
    with patch.dict(os.environ, LOCPATH=str(tmp)), local_cluster(bins) as db:
        db.execute("SET search_path = public")
        for name in ("en_US", "sv_SE"):
            db.execute(f"""CREATE COLLATION IF NOT EXISTS pg_catalog."{name}"
                            (provider=libc, locale='{name}.utf8')""")
        require(db.execute("SELECT current_schemas(true)").fetchone()[0] == ["pg_catalog", "public"],
                "unexpected search path")
        yield db


def setup(i, row, sql, original):
    if i in (53, 54) or "pg_typeof(" in sql:
        return []
    if original and i in (4, 5, 6):
        name = sql.split(" FROM ")[1].split()[0]
        ddl, = re.findall(r"^CREATE TABLE " + re.escape(name) + r" \([^;]+\);",
                          (SOURCES / row["source"]).read_text(), re.MULTILINE)
        return [ddl, f"INSERT INTO {name} VALUES (1,'a'),(2,'b')"]
    if original and i == 50:
        return ["CREATE TABLE int8_tbl(q1 bigint, q2 bigint)", "INSERT INTO int8_tbl VALUES (1,2),(2,-1)"]
    if i in (29, 30) and "pg_" in sql:
        return []
    cols = ", ".join(f"{k} {v}" + (' COLLATE "C"' if k == "word" else "") for k, v in COLUMNS.items())
    return [f"CREATE TABLE inputs({cols})",
            """INSERT INTO inputs VALUES
                (1,2,3,4.5,true,'a','b',ARRAY[1,2],ARRAY[2.1,3.2],ARRAY['x','y'],
                 int4range(1,3),multirange(int4range(2,4))),
                (2,NULL,NULL,NULL,NULL,NULL,NULL,NULL,NULL,NULL,NULL,NULL)"""]


def cases(binary):
    rows = population(json.loads(BASE.read_bytes()), "sql")
    declarations = {}

    def case(i, sql, line=0):
        row = rows[i]
        if i not in declarations:
            source = definition(row)
            info = typed(binary, source)
            canonical = info["canonical"]
            require(digest(canonical.encode()) == row["canonicalSha256"] and
                    typed(binary, canonical)["ast"] == info["ast"], (i, source))
            name = sql_identifier(info["static"]["outputRoutine"]["name"])
            declarations[i] = (source, canonical), canonical.replace(name, "public." + name, 1)
        forms, installed = declarations[i]
        return i, line, forms, installed, sql, setup(i, row, sql, bool(line))

    for i, lines in ORIGINAL.items():
        for line in lines:
            q, = [s for n, s in statements(rows[i]["source"]) if n == line]
            yield case(i, q, line)
    for i, terms in [(53, ["1,2,3", "2.4,1.5", "VARIADIC ARRAY[1,2]"]),
                     (27, ["1", "4.5"]), (28, ["2", "3.5"]),
                     (29, ["ARRAY[2,4]", "ARRAY[1.5,2.4]"]), (30, ["ARRAY[1,2]"])]:
        fn = "myleast" if i == 53 else "polyf"
        for term in terms:
            yield case(i, f"SELECT pg_typeof({fn}({term})) AS result_type")
    for sep in ["':'", "':'::text"]:
        for args in ["1,2,3", "1.5,2.5", "VARIADIC ARRAY[2,3]", "'a'::text, 'b'"]:
            yield case(54, f"SELECT concat({sep},{args}) AS joined")
    for i in (29, 30):
        for rel, cols in [("pg_statistic", [f"stavalues{n}" for n in range(1, 6)]),
                          ("pg_attribute", ["attmissingval"]),
                          ("pg_stats", ["most_common_vals", "histogram_bounds", "most_common_elems"])]:
            for col in cols:
                yield case(i, f"SELECT public.polyf(t.{col}) AS v FROM pg_catalog.{rel} t")
    for k in COLUMNS:
        for q in [f"SELECT dup({k}) FROM inputs", f"SELECT k, dup({k}) AS v FROM inputs ORDER BY v, 1 DESC",
                  f"SELECT public.dup(t.{k}) AS v, t.k FROM public.inputs t ORDER BY 1 NULLS LAST, 2",
                  f"SELECT k, dup({k}), val FROM inputs ORDER BY 4",
                  f"SELECT dup(k, {k}) FROM inputs"]:
            yield case(6, q)
    for i, options in [
        (27, ["k", "val", "b", "n"]), (28, ["k", "val", "b", "n"]),
        (29, ["nums", "vals", "letters"]), (30, ["nums", "vals", "letters"]),
        (31, ["span"]), (32, ["k,val", "n,n", "word,word", "txt,txt", "b,b"]),
        (33, ["span,k,val"]), (34, ["spans,k,val"]), (35, ["span,nums"]), (36, ["spans,nums"]),
        (50, ["flag,k,val", "k>0,val,k", "b>0,b,b+1", "n>0,n,n+1", "flag,txt,txt",
              "flag,word,word", "flag,k,txt", "flag,word,val", "k,k,val", "flag,nums,nums"]),
    ]:
        name = "sql_if" if i == 50 else "polyf"
        for args in options:
            yield case(i, f"SELECT k, {name}({args}) AS choice FROM inputs ORDER BY 1")
            yield case(i, f"SELECT public.{name}({args}) AS choice, k FROM inputs ORDER BY 0")


def metadata(db, sql, installed):
    ctx = context(sql, [installed])
    rows = db.execute("""
        SELECT t.relname, a.attname, format_type(a.atttypid,a.atttypmod), NOT a.attnotnull,
               c.collname, c.collencoding, c.collisdeterministic
        FROM pg_class t JOIN pg_attribute a ON a.attrelid=t.oid
        LEFT JOIN pg_collation c ON a.attcollation=c.oid
        WHERE t.relnamespace='public'::regnamespace AND t.relkind='r'
            AND a.attnum>0 AND NOT a.attisdropped ORDER BY t.relname,a.attnum""").fetchall()
    env = builtin_snapshot()["collations"]
    tables = {}
    for rel, field, typ, nullable, collation, encoding, deterministic in rows:
        item = tables.setdefault(rel, dict(name=rel, schema="public", exposeUnqualified=True,
                                          columns=[], columnCollations=[]))
        item["columns"].append(dict(name=field, type=typ, nullable=nullable))
        if collation and collation != "default":
            cid = collation
            if collation not in ("C", "POSIX"):
                cid = "custom:" + collation
                env["entries"].append(dict(id=cid, name=collation, schema="pg_catalog", deterministic=deterministic,
                                           encoding=None if encoding == -1 else "UTF8", exposeUnqualified=True))
            item["columnCollations"].append(dict(column=field, collation=cid))
    ctx["tables"] = list(tables.values())
    if len(env["entries"]) > 3:
        ctx["collations"] = env
    return ctx


def collations(db, form, sql):
    with db.transaction(force_rollback=True):
        db.execute(form)
        db.execute("CREATE TEMP VIEW invocation_output AS " + sql)
        return [row[0] for row in db.execute("""
            SELECT c.collname FROM pg_attribute a LEFT JOIN pg_collation c ON c.oid=a.attcollation
            WHERE a.attrelid='invocation_output'::regclass AND a.attnum>0 ORDER BY a.attnum""")]


def compare(args, db, path, case, seen):
    i, line, forms, installed, sql, ddl = case
    with db.transaction(force_rollback=True):
        for q in ddl:
            db.execute(q)
        ctx = metadata(db, sql, installed)
        native, other = [observe(db, form, sql) for form in forms]
        state = native["sqlstate"]
        details = (i, line, sql, native)
        require(native == other, (details, other))
        if i == 54:
            qualified = sql.replace("concat(", "public.concat(")
            builtin = sql.replace("concat(", "pg_catalog.concat(")
            require(observe(db, forms[0], qualified) == native and
                    observe(db, forms[0], builtin).get("rows") != native.get("rows"), details)
        labels = collations(db, forms[0], sql) if state == "00000" else None
    docs = reports(args, forms, path, ctx)
    doc = docs[0]
    if args.baseline:
        pending(docs, details)
        require(all("tableCall" not in d and "stockCall" not in d for d in docs), (details, doc))
    elif i == 54 or "pg_typeof(" in sql:
        require(state == "00000" and [d["status"] for d in docs] == ["valid", "checked"] * 2 and
                all(d["externalConditions"] and d["stockCall"] == doc["stockCall"] for d in docs),
                (details, doc))
        stock = doc["stockCall"]
        require([[stock["column"], stock["columnType"]]] == native["fields"] and
                stock["namedCall"]["stage"] == "bound", (details, doc))
        if i == 54:
            rule = ("explicit-array" if "variadic" in sql.lower() else
                    "exact-text" if "':'::text" in sql else "string-category")
            require(stock["selection"] == rule, (details, doc))
        else:
            require(stock["selection"] == "pg_typeof" and
                    [[format_name(stock["resultType"])]] == native["rows"], (details, doc))
    else:
        expected = ["valid", "checked"] if state == "00000" else ["invalid", "rejected"]
        require([d["status"] for d in docs] == expected * 2 and all(
            "tableCall" in d and d["externalConditions"] and d["tableCall"] == doc["tableCall"] and
            d.get("diagnostic") == doc.get("diagnostic") for d in docs), (details, doc))
        report = doc["tableCall"]
        require(report["arguments"] and report["schema"] == "public" and report["table"] in sql,
                (details, doc))
        if state == "00000":
            require([d["evidence"] for d in docs] == ["declarative-derivation", "checker-acceptance"] * 2
                    and report["stage"] == "body", (details, doc))
            cols = report["columns"]
            require([[c["name"], format_name(c["type"])] for c in cols] == native["fields"] and
                    [c["collation"].removeprefix("custom:") if c["collation"] else None
                     for c in cols] == labels, (details, labels, doc))
            if line:
                require(report["targetPosition"] == 2 and report["sortPositions"] == ([] if i == 50 else [2]),
                        (details, doc))
        else:
            require(doc["diagnostic"]["code"] == "postgresql." + state, (details, doc))
            if not ddl:
                require(report["arguments"][0]["type"] == "anyarray" and
                        report["stage"] == ("element-type" if i == 29 else "inlining"), (details, doc))
    key = (i, state) if line else (state,)
    if key not in seen:
        seen.add(key)
        for form in forms:
            st = typed(args.binary, form, path)["static"]
            body = st.get("bodyAssurance", st)
            require(all(body.get(k) == doc.get(k) for k in ("status", "tableCall", "stockCall", "diagnostic")),
                    (details, doc, body))
        if line:
            pending(reports(args, forms, path, dict(ctx, routineRegistry=dict(searchPath=["public"],
                                                                              definitions=[]))), details)
    return [state, native.get("fields"), native.get("rows"), labels]


def controls(args, db, path, batch):
    for i, bad in [
        (6, ["SELECT dup(missing) FROM inputs", "SELECT dup(k) FROM inputs LIMIT 0",
             "SELECT dup(k) FROM inputs WHERE false", "SELECT dup(k),dup(val) FROM inputs",
             "SELECT dup(k) FROM inputs ORDER BY missing", "SELECT dup(other(k)) FROM inputs",
             "SELECT dup(k) FROM inputs; SELECT 1", "SELECT dup(k) FROM inputs JOIN inputs u ON true"]),
        (54, ["SELECT concat(1)", "SELECT concat(1,2)", "SELECT concat('|',TRUE,2)",
              "SELECT concat('|','a','b')", "SELECT concat('|',VARIADIC NULL)"]),
        (53, ["SELECT pg_typeof(myleast(x))", "SELECT pg_typeof(myleast(1)) FROM t"]),
    ]:
        _, _, forms, installed, sql, ddl = next(c for c in batch if c[0] == i and not c[1])
        with db.transaction(force_rollback=True):
            for q in ddl:
                db.execute(q)
            ctx = metadata(db, sql, installed)
        for invalid in [dict(ctx, unexpected=True), dict(ctx, routineInvocationTypes=["text"]),
                        dict(ctx, routineRegistry=dict(searchPath=["public"], definitions=[installed] * 2)),
                        *(dict(ctx, routineNamedCall=q) for q in bad)]:
            docs = reports(args, forms, path, invalid)
            if not args.baseline and invalid["routineNamedCall"] == "SELECT dup(other(k)) FROM inputs":
                # The complete registry excludes other(integer). Check the
                # first nested lookup before any polymorphic specialization.
                with db.transaction(force_rollback=True):
                    for q in ddl:
                        db.execute(q)
                    for form in forms:
                        native = observe(db, form, invalid["routineNamedCall"])
                        require(native["sqlstate"] == "42883" and "other(integer)" in native["primary"], native)
                require([d["status"] for d in docs] == ["invalid", "rejected"] * 2 and
                        all(d["diagnostic"]["code"] == "postgresql.42883" and
                            d["helperCall"]["stage"] == "helper-lookup" and d["helperCall"]["helper"] == "other"
                            for d in docs), (invalid, docs))
            elif args.baseline and i == 6 and "routineInvocationTypes" in invalid:
                # The earlier table path ignored the SQL caller and checked the independent vector.
                require([d["status"] for d in docs] == ["valid", "checked"] * 2, (invalid, docs[0]))
            else:
                pending(docs, invalid)
            require(all("stockCall" not in d and "tableCall" not in d for d in docs), (invalid, docs[0]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    batch = list(cases(args.binary))
    require(len(batch) == 180 and digest(encoded(batch)) == INPUTS,
            ("table and stock call population changed", len(batch), digest(encoded(batch))))
    seen, results = set(), []
    with TemporaryDirectory() as tmp, cluster(args.local_bin, Path(tmp)) as db, ThreadPoolExecutor(max_workers=4) as pool:
        args.pool = pool
        path = Path(tmp) / "schema.json"
        require(db.execute("""
            SELECT proargtypes::text, provariadic FROM pg_proc
            WHERE pronamespace='pg_catalog'::regnamespace AND proname='concat'
        """).fetchall() == [("2276", 2276)], "unexpected concat signature")
        controls(args, db, path, batch)
        for case in batch:
            results.append(compare(args, db, path, case, seen))
    counts = Counter(row[0] for row in results)
    require(counts == {"00000": 99, "42804": 10, "42883": 18, "42P10": 43, "42P13": 10} and
            digest(encoded(results)) == RESULTS, (counts, digest(encoded(results))))
    print("SQL table calls", len(batch), len({c[2][1] for c in batch}), sum(bool(c[1]) for c in batch),
          dict(sorted(counts.items())), digest(encoded(batch)), digest(encoded(results)))


if __name__ == "__main__":
    main()
