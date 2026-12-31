#!/usr/bin/env python3
"""Check PL/pgSQL registration from an application namespace and a routine registry."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code
from check_domain_production_pairs_cli import digest
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_source_bodies import checked_statement
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import corpus

NAMES = dict(creationSchema="public", namespaces=["public", "pg_temp"], searchPath=["public"],
             createSchemas=["public", "pg_temp"], relations=[], types=[])
REGISTRY = dict(searchPath=["public"], definitions=[])
ENV = dict(tables=[], tableNamespace=NAMES, routineRegistry=REGISTRY)
PIN = "5e58f0534f434bcf54395291c9b00021ee46667e3240b5d9e2d47a556df1a327"
LIST_PIN = "9c81800f369e633a2f913b22a8dbf2db8cd062edff55881ccf47072b341ecbc0"
NATIVE = "ad84ed55ff1ee7f903430450052dcebb2af6922a75e1114da148ef787f1f0417"
BODIES = "155a1064f7112d5f87ef663cebd730c836fffec6652840aeaeaa787c9b2c14f8"
UNAFFECTED = "0a046a3d9d80ff4cb76d99da916381a9068af9b17affa44027ce6c1411f792fa"
RECOVERED = {3507, 3709, 26564, 27023}
MISSING = {26361, 26533, 26555, 26632, 26938, 26939, 26971, 26972}
INDICES = """
3320-3322 3328 3333-3334 3338 3344 3351 3357-3360 3364 3371 3376-3377 3382-3384 3393-3397 3401
3404 3407 3418-3419 3423-3424 3426-3428 3472 3483-3484 3486-3488 3494 3504 3506-3510 3517-3519
3522-3523 3526 3533 3535-3536 3545-3547 3549-3550 3560-3561 3574 3578-3579 3581-3584 3588 3592
3594-3598 3603-3604 3608-3609 3613-3617 3661 3665 3669 3675 3678 3684-3698 3700-3701 3709-3710
3723-3727 3729 3733 4193-4200 4202-4207 4209-4211 4213 4215-4218 4220-4221 4231-4233 4236-4247
4251-4252 4425-4426 26278 26301 26303-26308 26315-26323 26326-26332 26335-26339 26356-26359
26361-26376 26380-26398 26400-26401 26410 26412-26413 26415-26418 26432 26436 26439-26440
26443-26444 26452 26455 26457-26459 26462 26465-26473 26476-26478 26484-26485 26488-26492
26495-26497 26518-26519 26521 26524-26528 26532-26534 26536-26541 26545 26547-26549 26554-26558
26564-26565 26568 26571-26573 26575-26578 26580-26582 26593-26626 26628-26635 26640-26641
26897-26900 26902 26905-26920 26925-26954 26957 26960-26962 26965-26997 27007-27047 27051-27056
27059-27061 27083
"""
ROWS = """
SELECT p.proname, p.proargtypes::oid[],
       CASE WHEN n.oid = pg_my_temp_schema() THEN 'pg_temp' ELSE n.nspname END,
       p.prorettype, p.proretset, p.prokind, l.lanname
FROM pg_proc p JOIN pg_namespace n ON n.oid = p.pronamespace
JOIN pg_language l ON p.prolang = l.oid
WHERE p.proowner = current_user::regrole
"""


def indices():
    for token in INDICES.split():
        bounds = token.split("-")
        yield from range(int(bounds[0]), int(bounds[-1]) + 1)


def native(db, sql):
    # No invocation. Only reviewed, pinned definitions reach this ordinary role.
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql, prepare=True)
            row, = db.execute(ROWS).fetchall()
            require(row[-1] == "plpgsql", row)
            return dict(zip(("name", "args", "schema", "result", "set", "kind"), row[:-1], strict=True))
    except psycopg.Error as exc:
        return "postgresql." + exc.sqlstate


def direct(args, path, text, result):
    for level in ("contract", "checked"):
        proc = subprocess.run([args.binary, "--assurance", level, "--schema", path], input=text,
                              text=True, capture_output=True, timeout=60)
        body = json.loads(proc.stdout)
        expected_exit = dict(valid=0, checked=0, invalid=1, rejected=1, unsupported=3)
        require(not proc.stderr and proc.returncode == expected_exit[body["status"]], body)
        creation = body.pop("creationAssurance")
        require(body["stage"] == "plpgsql-body" and creation["stage"] == "plpgsql-creation", body)
        if level == "contract":
            require(dict(creation, bodyAssurance=body) == result, (creation, result))
        else:
            expected = dict(valid="checked", invalid="rejected", unsupported="unsupported")
            require(creation["status"] == expected[result["status"]] and
                    creation.get("routineCompilation") == result.get("routineCompilation") and
                    code(creation) == code(result), creation)


def replay(args, path, db):
    texts = corpus()
    path.write_text(json.dumps(ENV))
    ids = list(indices())
    require(len(ids) == len(set(ids)) == 494, "declaration inventory")

    def parse(text):
        return checked_statement(args.binary, path, text)

    with ThreadPoolExecutor(max_workers=3) as pool:
        original = list(pool.map(parse, (texts[i] for i in ids)))
        pairs = [(i, texts[i], item["canonical"]) for i, item in zip(ids, original, strict=True)]
        require(digest(pairs) == (PIN if args.baseline else LIST_PIN),
                "review new PL/pgSQL sources and canonical forms before execution")
        forms = list(pool.map(parse, (f for _, _, f in pairs)))
    results, bodies = [], []
    for (i, sql, form), left, right in zip(pairs, original, forms, strict=True):
        require(right["canonical"] == form and left["ast"] == right["ast"] and
                left["static"] == right["static"], (i, "typed round trip"))
        row = left["static"]
        require(row["stage"] == "plpgsql-creation" and row["bodyAssurance"]["stage"] == "plpgsql-body", i)
        bodies.append(row["bodyAssurance"])
        a, b = native(db, sql), native(db, form)
        require(a == b, (i, a, b))
        results.append(a)
        if args.baseline:
            require(row["status"] == "unsupported" and code(row) == "plpgsql.creation_catalog", (i, row))
        elif isinstance(a, str):
            require(row["status"] == "invalid" and code(row) == a and
                    row["refutation"] == "plpgsql-registration" and "routineCompilation" not in row,
                    (i, a, row))
        else:
            require(row["status"] == "valid" and row["routineCompilation"] == a and
                    row["externalConditions"] and code(row) is None, (i, a, row))
        if i in {3320, 3322, 4215, 26492, 26634, 26967}:
            for text in (sql, form):
                direct(args, path, text, row)
    require(digest(results) == NATIVE and not db.execute(ROWS).fetchall(), "registration or rollback drift")
    if args.baseline:
        require(digest(bodies) == BODIES, ("invocation reports changed", digest(bodies)))
    else:
        # Exercise the same stored registrations. Only the first missing
        # call and checked recovery cases may change their entry verdict.
        decisions = dict(zip(ids, bodies, strict=True))
        changed = {i for i, body in decisions.items() if "registeredCall" in body}
        require(changed == RECOVERED | MISSING, changed)
        for i in changed:
            b = decisions[i]
            expected = ("valid", None) if i in RECOVERED else ("invalid", "postgresql.42883")
            require((b["status"], code(b)) == expected and b["registeredCall"]["handled"] == (i in RECOVERED),
                    (i, b))
        stable = [b for i, b in decisions.items() if i not in changed]
        require(digest(stable) == UNAFFECTED, ("unrelated invocation reports changed", digest(stable)))
    print("494 PL/pgSQL registrations, source and canonical", dict(Counter(b["status"] for b in bodies)),
          dict(Counter(r if isinstance(r, str) else r["kind"] for r in results)), flush=True)


def controls(args, path, db):
    sql = "CREATE FUNCTION f(a int) RETURNS int LANGUAGE plpgsql AS 'BEGIN RETURN a; END'"

    def check(env, text=sql):
        path.write_text(json.dumps(env))
        return checked_statement(args.binary, path, text)["static"]

    def pending(env, text=sql):
        row = check(env, text)
        require(row["status"] == "unsupported" and code(row) == "plpgsql.creation_catalog" and
                "routineCompilation" not in row, (env, row))

    for env in [
        dict(tables=[], routineRegistry=REGISTRY),
        dict(tables=[], tableNamespace=NAMES), dict(ENV, rawModeVariables=["x"]),
        dict(ENV, tableNamespace=dict(NAMES, types=[["public", "custom"]])),
        dict(ENV, tableNamespace=dict(NAMES, relations=[["public", "t"]])),
        dict(ENV, routineRegistry=dict(REGISTRY, definitions=[
            "CREATE FUNCTION public.f(a int) RETURNS int LANGUAGE sql AS 'SELECT 1'"])),
    ]:
        pending(env)
    plain = dict(NAMES, namespaces=["public"], createSchemas=["public"])
    pending(dict(ENV, tableNamespace=plain), sql.replace("FUNCTION f", "FUNCTION pg_temp.f"))
    row = check(ENV)
    require(row == check(dict(ENV, rawModeVariables=[])) == check(dict(ENV, tableNamespace=plain)), row)
    if args.baseline:
        pending(dict(tables=[]))
        return
    # A compact insertion now gives a conditional action. Supplying one
    # inventory without the other must still leave registration open.
    from check_plpgsql_creation_actions_cli import inspect_creation
    bare = check(dict(tables=[]))
    require(bare == check(dict(tables=[], rawModeVariables=[])) and
            inspect_creation(bare) == row["routineCompilation"], bare)
    require(row["routineCompilation"] == native(db, sql), row)
    db.execute("RESET ROLE")
    db.execute("REVOKE CREATE ON SCHEMA public FROM sqlean_author")
    db.execute("SET ROLE sqlean_author")
    denied = check(dict(ENV, tableNamespace=dict(NAMES, createSchemas=["pg_temp"])))
    require(code(denied) == native(db, sql) == "postgresql.42501" and denied["status"] == "invalid", denied)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--binary", type=Path, default=EXE)
    ap.add_argument("--local-bin", type=Path, required=True)
    ap.add_argument("--baseline", action="store_true")
    args = ap.parse_args()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        db.execute("CREATE ROLE sqlean_author")
        db.execute("GRANT CREATE ON SCHEMA public TO sqlean_author")
        db.execute("SET ROLE sqlean_author")
        require(db.execute("SELECT current_user,current_setting('is_superuser'),"
                           "current_setting('check_function_bodies')").fetchone() ==
                ("sqlean_author", "off", "on"), "ordinary role with validator required")
        path = Path(tmp) / "schema.json"
        replay(args, path, db)
        controls(args, path, db)


if __name__ == "__main__":
    main()

