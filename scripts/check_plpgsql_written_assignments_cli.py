#!/usr/bin/env python3
"""Compare SQL and PL/pgSQL UPDATE targets, simultaneous assignments and destinations."""
import argparse
from copy import deepcopy
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_positioned_returning_cli import Case, SCHEMA
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance


# Ordered SQL texts of the 60 examples in the preceding cursor checkpoint.
SOURCES = "8ce2876f58dda4de198def2ee68ee3132a15c04268dde50373a565bd1419d423"
CONTEXTS = ("standalone", "positioned", "sql-function", "plpgsql", "plpgsql-positioned")
TARGETS = ("t", "ONLY t", "ONLY (public.t)", "public.t *")
SETS = ("i = 1", "(i) = ROW(1)", "(i) = (SELECT 1)")


def examples():
    for context, target, assignment in product(CONTEXTS, TARGETS, SETS):
        predicate = "CURRENT OF c" if context.endswith("positioned") else "i = 2"
        sql = f"UPDATE {target} SET {assignment} WHERE {predicate} RETURNING i"
        if context.startswith("plpgsql"):
            sql = Case(sql + " INTO x", 1, post="ASSERT x = 1;").sql()
        elif context == "sql-function":
            sql = f"CREATE FUNCTION f() RETURNS int LANGUAGE SQL AS $$ {sql} $$"
        yield context, target, assignment, sql


def typed(binary, path, sql, error=None):
    schema = ["--schema", path] if path is not None else []
    proc = subprocess.run([binary, "--postgres-typed", *schema], input=sql,
                          capture_output=True, text=True, timeout=30)
    doc = json.loads(proc.stdout)
    if error:
        require(proc.returncode == 3 and doc["status"] == "typed-unavailable" and
                error in doc["diagnostic"], (sql, doc))
        return None
    require(proc.returncode == 0 and not proc.stderr and doc["status"] == "typed", (sql, doc))
    item, = doc["statements"]
    return item


def nodes(data):
    if isinstance(data, dict):
        if data.get("constructor") == "writeTree":
            yield data
        for child in data.values():
            yield from nodes(child)
    elif isinstance(data, list):
        for child in data:
            yield from nodes(child)


def semantic_tree(item):
    tree = deepcopy(item["ast"])
    # A quoted SQL declaration retains the spelling as well as the command tree.
    if "quotedRoutine" in tree:
        clauses = tree["quotedRoutine"]["definition"]["clauses"]
        source, = [c["source"]["value"] for c in clauses if "source" in c]
        require(source["first"] in item["source"] and source["second"] is None, source)
        del source["first"]
    return tree


def check_pair(binary, path, sql, status, diagnostic=None, stored=False):
    original = typed(binary, path, sql)
    canonical = original["canonical"]
    rendered = typed(binary, path, canonical)
    require(rendered["canonical"] == canonical and semantic_tree(rendered) == semantic_tree(original), (sql, canonical))
    descriptor = None
    for text, item in ((sql, original), (canonical, rendered)):
        static = item["static"].copy()
        inline = static.pop("inlineCompilation", None)
        if inline:
            require(inline["stage"] == "plpgsql-inline-compilation", inline)
        for mode, wanted in (("contract", status), ("checked", {"valid": "checked", "invalid": "rejected"}.get(status, status))):
            report = assurance(binary, text, mode, path)
            if stored:
                registration = report.pop("creationAssurance")
                from check_plpgsql_creation_actions_cli import check_registration
                check_registration(binary, path, text, registration)
                require(report["stage"] == "plpgsql-body", report)
                if mode == "contract":
                    require(dict(registration, bodyAssurance=report) == static, (sql, report))
            elif mode == "contract":
                require(report == static, (sql, report, static))
            if status == "valid":
                result = (report.get("outputColumns"), report.get("outputCollations"))
                if descriptor is None:
                    descriptor = result
                else:
                    require(result == descriptor, (text, descriptor, result))
            require(report["status"] == wanted and report.get("diagnostic", {}).get("code") == diagnostic,
                    (text, report, wanted, diagnostic))
    return original, rendered


def matrix_native(db, context, text):
    with db.transaction(force_rollback=True):
        if context == "positioned":
            db.execute("DECLARE c CURSOR FOR SELECT i FROM t FOR UPDATE")
            require(db.execute("FETCH c").fetchall() == [(2,)], text)
        result = db.execute(text)
        if context == "sql-function":
            require(db.execute("SELECT f()").fetchall() == [(1,)], text)
        elif not context.startswith("plpgsql"):
            require(result.fetchall() == [(1,)], text)
        require(db.execute("TABLE t").fetchall() == [(1,)], text)
    require(db.execute("TABLE t").fetchall() == [(2,)], text)


def output(item, returning):
    static = item["static"]
    columns = [{"name": "i", "nullable": True, "type": "int32"}] if returning else []
    require(static["outputColumns"] == columns and static["outputCollations"] == [None] * len(columns), item)


def schema_writes(binary, db, path):
    commands = [
        ("INSERT INTO t VALUES(1) RETURNING i", None),
        ("UPDATE public.t SET i=1 RETURNING i", None),
        ("DELETE FROM t RETURNING i", None),
        ("MERGE INTO t USING s ON t.i=s.i WHEN MATCHED THEN DELETE", None),
        ("INSERT INTO t(no_i) VALUES(1)", "write_targets"),
        ("UPDATE t SET no_i=2", "write_targets"),
        ("DELETE FROM t WHERE no_i=2", "column_binding"),
        ("MERGE INTO t USING s ON t.i=s.i WHEN MATCHED THEN UPDATE SET no_i=1", "write_targets"),
    ]
    for sql, code in commands:
        pair = check_pair(binary, path, sql, "invalid" if code else "valid", code)
        for item in pair:
            if not code:
                output(item, "RETURNING" in sql)
                proc = subprocess.run([binary, "--assurance", "checked", "--schema", path, "--max-depth", "1024"],
                                      input=item["source"], text=True, capture_output=True, check=True, timeout=30)
                report = json.loads(proc.stdout)
                require(report == assurance(binary, item["source"], "checked", path), report)
            try:
                with db.transaction(force_rollback=True):
                    result = db.execute(item["source"])
                    require(not code, item)
                    if "RETURNING" in sql:
                        require(result.fetchall() == [(2 if sql.startswith("DELETE") else 1,)], item)
            except psycopg.Error as exc:
                require(code and exc.sqlstate == "42703", (sql, exc.sqlstate))
    print("Schema-aware mutation controls", len(commands))


def matrix(args, db, path):
    inputs = list(examples())
    texts = [r[-1] for r in inputs]
    require(len(set(texts)) == 60 and sha256(json.dumps(texts, separators=(",", ":")).encode()).hexdigest() == SOURCES,
            "changed assignment examples")
    counts = Counter()
    for context, target, assignment, sql in inputs:
        matrix_native(db, context, sql)
        pl = context.startswith("plpgsql")
        extended = assignment != SETS[0] or target != "t"
        added = pl and (assignment != SETS[0] or (context == "plpgsql" and target != "t"))
        definition = context == "sql-function" and extended
        if args.baseline and added:
            typed(args.binary, path, sql, "in PL/pgSQL body:")
            counts["prior-gap"] += 1
            continue
        if args.baseline:
            item = typed(args.binary, path, sql)
            pending = definition or (not pl and assignment == SETS[2])
            require(item["static"]["status"] == ("unsupported" if pending else "valid") and
                    "definitionBody" not in item, (sql, item))
        else:
            status = "unsupported" if definition else "valid"
            item, rendered = check_pair(args.binary, path, sql, status, "language_routine.catalog" if definition else None)
            if not pl and context != "sql-function":
                for form in (item, rendered):
                    output(form, True)
            if definition:
                for form in (item, rendered):
                    body = form["definitionBody"]
                    require(body["stage"] == "definition-analysis" and body["requiresCheckFunctionBodies"] and
                            body["statementCount"] == 1 and body["deferredUtilityCount"] == 0, body)
                counts["definition-only"] += 1
            if added:
                node, = nodes(item["ast"])
                write = node["command"]["update"]
                mode = "only" if target.startswith("ONLY") else "explicitDescendants" if "*" in target else "descendants"
                require(write["target"]["inheritance"] == mode and write["target"]["path"] ==
                        (["public", "t"] if "public" in target else ["t"]), write)
                require(node["into"] == [False, [["x", None]]] and len(write["returning"]) == 1, node)
                require(write["filter"] == {"currentOf": {"cursor": "c"}} if context.endswith("positioned")
                        else "predicate" in write["filter"], write)
                if assignment != SETS[0]:
                    group = write["assignments"][0]["multiple"]
                    require(group["targets"] == [{"name": "i", "steps": []}] and group["source"]["constructor"] ==
                            ("row" if assignment == SETS[1] else "scalarQuery"), group)
                counts["new-trees"] += 1
        matrix_native(db, context, item["canonical"])
        counts["typed"] += 1
    expected = {"typed": 41, "prior-gap": 19} if args.baseline else {"typed": 60, "new-trees": 19, "definition-only": 11}
    require(counts == expected, counts)
    print("PostgreSQL 16.15 assignment comparison", dict(counts))


def controls():
    yield Case("UPDATE t SET i = DEFAULT WHERE CURRENT OF c RETURNING i INTO x", None)
    yield Case("UPDATE t SET (i) = ROW(DEFAULT) WHERE CURRENT OF c RETURNING i INTO x", None)
    yield Case("UPDATE t SET (i) = (SELECT i + 1) WHERE CURRENT OF c RETURNING i INTO x", 3)
    for rhs in ("ROW(1,2)", "(SELECT 1,2)"):
        yield Case(f"UPDATE t SET (i) = {rhs} WHERE CURRENT OF c RETURNING i INTO x", None,
                   "42601", "invalid", "plpgsql_write_width")
    for rhs, state, value in [("(SELECT '1')", "42804", None), ("(SELECT 1 WHERE FALSE)", "00000", None),
                              ("(SELECT 1 FROM s)", "00000", 1)]:
        yield Case(f"UPDATE t SET (i) = {rhs} WHERE CURRENT OF c RETURNING i INTO x", value,
                   state, "unsupported", "plpgsql_write_projection")
    write = "UPDATE ONLY t SET (i) = ROW(7) WHERE CURRENT OF c RETURNING i"
    yield Case(write + " INTO x", None, "24000", "unsupported", "plpgsql_cursor_target", query="SELECT i FROM s FOR UPDATE")
    yield Case(write + " INTO x", None, "24000", fetch=False)
    yield Case(write + " INTO x", 7, bound=False)
    yield Case(write, None, "42601", "invalid", "postgresql.42601")
    yield Case(write + " INTO absent", None, "42601", "invalid", "plpgsql_query_target")
    yield Case("UPDATE ONLY t SET (i) = ROW(7) INTO x WHERE CURRENT OF c", None, "42601", "invalid", "postgresql.42601")
    yield Case(write + " INTO r.i", 7, declaration="r t%ROWTYPE;", post="ASSERT r.i = 7;")
    yield Case("UPDATE ONLY (public.t) AS z SET (i) = ROW(z.i+s.i) FROM s INTO x WHERE CURRENT OF c RETURNING z.i", 5)
    yield Case("UPDATE t * SET (i) = ROW(7) INTO STRICT x WHERE i = 2 RETURNING i", 7)
    for form in ("procedure", "function"):
        yield Case("UPDATE ONLY t SET (i) = (SELECT 4) WHERE CURRENT OF c RETURNING i INTO x", 4, stored=form)
    yield Case("DELETE FROM ONLY t WHERE i = 2 RETURNING i INTO x", None)
    yield Case("DELETE FROM public.t * INTO STRICT x WHERE i = 2 RETURNING i", None)


def control_native(db, case, text):
    try:
        with db.transaction(force_rollback=True):
            db.execute(text)
            if case.stored:
                db.execute("CALL test_run()" if case.stored == "procedure" else "SELECT test_run()")
            rows = [] if case.command.startswith("DELETE") else [(case.expected,)]
            require(case.state == "00000" and db.execute("TABLE t").fetchall() == rows, text)
    except psycopg.Error as exc:
        require(exc.sqlstate == case.state, (text, exc.sqlstate, case.state))
    require(db.execute("TABLE t").fetchall() == [(2,)], text)


def multiple(binary, db, path):
    columns = [dict(name=n, type=kind) for n, kind in (("a", "int"), ("b", "int"), ("flag", "bool"))]
    path.write_text(json.dumps(dict(tables=[dict(name="m", columns=columns)])))
    db.execute("CREATE TABLE m(a int, b int, flag bool); INSERT INTO m VALUES (2,3,false)")
    cases = [
        ("(a,b) = (b,a)", (3, 2, False)), ("(a,b) = ROW(b,a)", (3, 2, False)),
        ("(a,b) = (SELECT b,a)", (3, 2, False)), ("(a,b,flag) = (SELECT 4,5,true)", (4, 5, True)),
        ("(a,b) = (SELECT b,a),flag = TRUE", (3, 2, True)), ("a = 1, (b,flag) = ROW(a,true)", (1, 2, True)),
        ("(a,b) = ROW(7)", None), ("(a,b) = ROW(7,DEFAULT)", (7, None, False)),
        ("(a,b) = (SELECT b, a + 1)", (3, 3, False)), ("(a,b) = ROW(b,a), (flag) = (SELECT true)", (3, 2, True)),
    ]
    for sets, row in cases:
        sql = ("DO $$ DECLARE x int; y int; c CURSOR FOR SELECT a FROM m FOR UPDATE; BEGIN OPEN c; FETCH c INTO x; "
               f"UPDATE ONLY m SET {sets} WHERE CURRENT OF c RETURNING a,b INTO STRICT x,y; CLOSE c; END $$")
        first, _ = check_pair(binary, path, sql, "valid" if row else "invalid", None if row else "plpgsql_write_width")
        node, = nodes(first["ast"])
        require(node["into"] == [True, [["x", None], ["y", None]]], node)
        for text in (sql, first["canonical"]):
            try:
                with db.transaction(force_rollback=True):
                    db.execute(text)
                    require(row and db.execute("TABLE m").fetchall() == [row], (text, row))
            except psycopg.Error as exc:
                require(row is None and exc.sqlstate == "42601", (text, exc.sqlstate))
            require(db.execute("TABLE m").fetchall() == [(2, 3, False)], text)
    print("Simultaneous assignment cases", len(cases))


# Each pair moves just the procedural INTO, with the same expected integer.
DESTINATIONS = [
    (2, "INSERT INTO t(k) VALUES(2) RETURNING @ k"),
    (3, "INSERT INTO t(k) @ VALUES(3) RETURNING k"),
    (4, "INSERT INTO t(k) SELECT k+3 FROM t WHERE k=1 @ RETURNING k"),
    (5, "INSERT INTO t(k) SELECT @ (SELECT max(k)+4 FROM t) RETURNING k"),
    (6, "INSERT INTO t(k,a) VALUES(6,ARRAY[4,6]) RETURNING @ a[2]"),
    (7, "INSERT INTO t(k) VALUES(1) ON CONFLICT(k) DO UPDATE SET k=7 @ RETURNING k"),
    (11, "UPDATE t SET j=j+1 @ WHERE k=1 RETURNING j"),
    (12, "UPDATE t SET j=j+v.n @ FROM (SELECT 2 AS n) v WHERE t.k=1 RETURNING t.j"),
    (13, "UPDATE t SET j=13 WHERE k=1 RETURNING @ (SELECT j)"),
    (14, "DELETE FROM t @ USING (VALUES(4)) v(n) WHERE k=1 RETURNING j+v.n"),
    (15, "SELECT @ a[1]+5 FROM t WHERE k=1"),
    (16, "SELECT (SELECT j FROM t WHERE k=1)+6 @ WHERE true"),
]

def destination_samples():
    for n, template in DESTINATIONS:
        into = "INTO STRICT x"
        for label, command in (("end", template.replace(" @", "") + " " + into),
                               ("moved", template.replace("@", into))):
            yield label, template.startswith("SELECT "), (
                f"DO $$ DECLARE x int; BEGIN {command}; "
                f"IF x IS DISTINCT FROM {n} THEN RAISE EXCEPTION 'wrong result'; END IF; END $$")


def destinations(args, db):
    counts = Counter()
    db.execute("CREATE TEMP TABLE t(k int PRIMARY KEY, j int, a int[])")
    db.execute("INSERT INTO t VALUES(1,10,ARRAY[10,20])")
    for label, select, text in destination_samples():
        with db.transaction(force_rollback=True):
            db.execute(text)
        if args.baseline and label == "moved" and not select:
            typed(args.binary, None, text, "in PL/pgSQL body:")
            counts["prior-gap"] += 1
            continue
        item = typed(args.binary, None, text)
        canonical = item["canonical"]
        if label == "end":
            reference = item
        else:
            require(item["ast"] == reference["ast"] and canonical == reference["canonical"], (text, canonical))
        rendered = typed(args.binary, None, canonical)
        require(rendered["canonical"] == canonical and rendered["ast"] == item["ast"], (text, canonical))
        with db.transaction(force_rollback=True):
            db.execute(canonical)
        counts["typed"] += 1
    require(counts == ({"typed": 14, "prior-gap": 10} if args.baseline else {"typed": 24}), counts)
    print("PostgreSQL 16.15 procedural INTO positions", dict(counts))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "tables.json"
        path.write_text(json.dumps(SCHEMA))
        db.execute("CREATE TABLE t(i int); CREATE TABLE s(i int); INSERT INTO t VALUES (2); INSERT INTO s VALUES (3)")
        db.execute("SET plpgsql.check_asserts = on")
        matrix(args, db, path)
        if args.baseline:
            destinations(args, db)
            return
        counts = Counter()
        for case in controls():
            text = case.sql()
            item, _ = check_pair(args.binary, path, text, case.status, case.code, bool(case.stored))
            for sql in (text, item["canonical"]):
                control_native(db, case, sql)
            counts[case.status, case.state] += 1
        require(sum(counts.values()) == 21, counts)
        print("PL/pgSQL update and delete controls", counts)
        duplicate = Case("UPDATE ONLY t SET i = 4 INTO x WHERE i = 2 RETURNING i INTO x", None, "42601")
        control_native(db, duplicate, duplicate.sql())
        typed(args.binary, path, duplicate.sql(), "INTO specified more than once")
        schema_writes(args.binary, db, path)
        multiple(args.binary, db, path)
        destinations(args, db)


if __name__ == "__main__":
    main()
