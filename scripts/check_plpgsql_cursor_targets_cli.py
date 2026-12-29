#!/usr/bin/env python3
"""Check positioned UPDATE and DELETE target scope and PL/pgSQL INTO placement."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_positioned_returning_cli import Case, SCHEMA, check_case, run
from check_postgresql_grammar_cli import require


def statements():
    for target in ("t", "ONLY t", "ONLY (public.t)", "public.t *"):
        for start, result in [(f"UPDATE {target} SET i = 1", 1), (f"DELETE FROM {target}", None)]:
            for bound in (True, False):
                into = "INTO x" if bound else "INTO STRICT x"
                # These two forms place the destination before the end of the SQL.
                yield Case(f"{start} {into} WHERE CURRENT OF c RETURNING i", result, bound=bound)
                yield Case(f"{start} WHERE CURRENT OF c {into} RETURNING i", result, bound=bound)
                if target != "t":
                    yield Case(f"{start} WHERE CURRENT OF c RETURNING i {into}", result, bound=bound)
            if target == "t":
                continue
            yield Case(f"{start} WHERE CURRENT OF c", result)
            yield Case(f"{start} WHERE CURRENT OF c RETURNING i", None, "42601", "invalid", "postgresql.42601")
    for form in ("function", "procedure"):
        yield Case("UPDATE ONLY t AS z SET i = z.i + s.i FROM s INTO x WHERE CURRENT OF c RETURNING z.i",
                   5, stored=form, post="ASSERT x = 5;")
        yield Case("DELETE FROM t * AS z USING s INTO STRICT x WHERE CURRENT OF c RETURNING s.i",
                   None, stored=form, post="ASSERT x = 3;")
    yield Case("UPDATE ONLY t SET i = 1 INTO r.i WHERE CURRENT OF c RETURNING i", 1,
               declaration="r t%ROWTYPE;", post="ASSERT r.i = 1;")
    yield Case("DELETE FROM ONLY t INTO x, y WHERE CURRENT OF c RETURNING i, i + 1", None,
               declaration="y int;", post="ASSERT y = 3;")
    yield Case("DELETE FROM ONLY t WHERE CURRENT OF c RETURNING i INTO absent", None,
               "42601", "invalid", "plpgsql_query_target")
    yield Case("UPDATE ONLY t SET i = 1 WHERE CURRENT OF c RETURNING i INTO x", None,
               "24000", "unsupported", "plpgsql_cursor_target", query="SELECT i FROM s FOR UPDATE")


def inheritance(binary, path, db, baseline):
    # A descriptor alone cannot decide which physical table supplied the row.
    # Make the child the sole possible source, so neither order nor a plan
    # choice can change the expectation.
    db.execute("CREATE TABLE child() INHERITS (t); TRUNCATE t; INSERT INTO child VALUES (7)")
    results = []
    for target in ("t", "ONLY t", "t *"):
        for command, returned, child in [(f"UPDATE {target} SET i = 1", 1, [(1,)]),
                                         (f"DELETE FROM {target}", 7, [])]:
            only = target == "ONLY t"
            post = "ASSERT NOT FOUND; ASSERT x IS NULL;" if only else f"ASSERT FOUND; ASSERT x = {returned};"
            case = Case(command + " WHERE CURRENT OF c RETURNING i INTO x", None, post=post)
            texts = [case.sql()]
            if not baseline:
                texts.append(check_case(binary, path, case))
            for text in texts:
                with db.transaction(force_rollback=True):
                    db.execute(text)
                    require(db.execute("SELECT * FROM ONLY t").fetchall() == [], text)
                    actual = db.execute("TABLE child").fetchall()
                    require(actual == ([(7,)] if only else child), (text, actual))
                require(db.execute("TABLE child").fetchall() == [(7,)], text)
            results.append((target, command.split()[0], actual))
    print("PostgreSQL child-only cursor source", results)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    observed = Counter()
    spellings = {}
    seen = set()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        db.execute("CREATE TABLE t(i int); CREATE TABLE s(i int); INSERT INTO t VALUES (2); INSERT INTO s VALUES (3)")
        db.execute("SET plpgsql.check_asserts = on")
        path = Path(tmp) / "schema.json"
        path.write_text(json.dumps(SCHEMA))
        for case in statements():
            sql = case.sql()
            require(sql not in seen, sql)
            seen.add(sql)
            run(db, case, sql)
            if args.baseline:
                proc = subprocess.run([args.binary, "--postgres-typed", "--schema", path],
                                      input=sql, capture_output=True, text=True, timeout=30)
                doc = json.loads(proc.stdout)
                require(proc.returncode == 3 and doc["status"] == "typed-unavailable" and
                        "PL/pgSQL" in doc["diagnostic"], (sql, doc))
            else:
                form = check_case(args.binary, path, case)
                run(db, case, form)
                if " INTO " in case.command and case.command.endswith(("RETURNING i", "RETURNING z.i", "RETURNING s.i")):
                    require(form.rindex(" INTO ") > form.rindex(" RETURNING ") > form.index(" WHERE CURRENT OF "), form)
                if case.query == "SELECT i FROM t FOR UPDATE" and case.bound and case.command.endswith("RETURNING i"):
                    spellings[case.command] = form
            observed[case.status, case.state] += 1
        inheritance(args.binary, path, db, args.baseline)
    if not args.baseline:
        for command in ("UPDATE t SET i = 1", "DELETE FROM t"):
            a = spellings[f"{command} INTO x WHERE CURRENT OF c RETURNING i"]
            b = spellings[f"{command} WHERE CURRENT OF c INTO x RETURNING i"]
            require(a == b, (a, b))
    require(observed == {("valid", "00000"): 56, ("invalid", "42601"): 7, ("unsupported", "24000"): 1},
            observed)
    print("PostgreSQL 16.15 positioned target and INTO cases", sum(observed.values()), observed)


if __name__ == "__main__":
    main()
