#!/usr/bin/env python3
"""Check domain initialization, intermediate writes and return values against PostgreSQL."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, EXE, invoke
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import typed
from check_plpgsql_source_bodies import complete_definitions
from check_postgresql_grammar_cli import require

PIN = "cff3517288960047851f00938596283eb680b223ca720001392c927a4bfbb211"
PROGRAMS = {
    ("case.sql", 206): ("volfoo", "foodomain", 25, "text-cast"),
    ("case.sql", 226): ("make_ad", "arrdomain", 1007, "array-local"),
    ("case.sql", 233): ("ad_eq", "arrdomain", 1007, "array-equality"),
    **{("domain.sql", line): ("doubledecrement", "pos_int", 23, op)
       for line, op in [(564, "implicit-null"), (572, "zero-initializer"), (580, "decrement")]},
    **{("domain.sql", line): ("dom_check", "di", 23, "integer-local") for line in (728, 748)},
    ("plpgsql.sql", 4099): ("testoa", "orderedarray", 1007, "overwrite-cell"),
}
TYPES = {23: "integer", 25: "text", 1007: "integer[]"}
PREDICATES = {23: "VALUE > 0", 25: "VALUE <> ''", 1007: "VALUE[1] < VALUE[2]"}
LO, HI = -(2**31), 2**31 - 1


def programs(binary=EXE):
    pairs = []
    for (path, _, line, sql), *_ in complete_definitions([])[2]:
        if (Path(path).name, line) not in PROGRAMS:
            continue
        src = typed(binary, sql)
        rendered = typed(binary, src["canonical"])
        require(src["ast"] == rendered["ast"] and rendered["canonical"] == src["canonical"], (path, line))
        pairs.append([str(path), line, sql, src["canonical"]])
    require(sha256(json.dumps(pairs).encode()).hexdigest() == PIN, "unreviewed domain programs")
    return pairs


def fixtures(op, domain, oid):
    if op == "array-equality":
        return [(False, [])], [domain, domain], [
            [None, None], [[], None], [[], []], [[], [None]], [[None], [None]],
            [[1, None], [1, None]], [[1, None], [1, 2]], [[LO], [HI]], [[1], [1, 2]]]
    if domain == "pos_int":
        return [(True, [PREDICATES[oid]])], [domain], [[i] for i in (1, 2, 3, 4, HI)]
    cases = [(nn, checks) for nn in (True, False) for checks in ([], [PREDICATES[oid]])]
    if oid == 25:
        return cases, ["text"], [[v] for v in (None, "", " ", "abc", "à雪")]
    if oid == 23:
        return cases, ["integer"], [[i] for i in (None, LO, -1, 0, 1, HI)]
    rows = [[1, 2, 3], [1, 1, 3], [1, 2, 1], [1, 3, 2], [3, 2, 1], [None, 1, 1],
            [2, None, 1], [1, 2, None], [None, None, None], [LO, HI, 0]]
    n = 2 if op == "array-local" else 3
    return cases, ["integer"] * n, [list(x) for x in dict.fromkeys(tuple(r[:n]) for r in rows)]


def native(db, fn, types, args):
    import psycopg
    query = "SELECT to_json(" + fn + "(" + ",".join("%s::" + t for t in types) + "))"
    with db.transaction(force_rollback=True):
        try:
            result, = db.execute(query, args).fetchone()
        except psycopg.Error as exc:
            require(exc.sqlstate in ("23502", "23514"), (query, args, exc))
            return dict(sqlstate=exc.sqlstate)
    return dict(sqlstate="00000", result=result)


def check(sql, path, env, op, mode, expected=None):
    path.write_text(json.dumps(env))
    flags = ["--schema", str(path)]
    for tier in ("contract", "checked"):
        run = invoke(["--assurance", tier, *flags], stdin=sql)
        out = json.loads(run.stdout)
        require(EXIT_CODES[out["status"]] == run.returncode, out)
        create = out.pop("creationAssurance")
        from check_plpgsql_creation_actions_cli import check_registration
        check_registration(EXE, env, sql, create)
        require(out["stage"] == "plpgsql-body", out)
        actual = out
        if mode == "open":
            from plpgsql_body_context import symbolic_body
            out = symbolic_body(out)
        if mode == "call":
            require(out["domainInvocation"] == expected and out["externalConditions"], (env, out, expected))
            if expected["sqlstate"] == "00000":
                require(out["status"] == ("valid" if tier == "contract" else "checked"), out)
            else:
                require(out["status"] == ("invalid" if tier == "contract" else "rejected") and
                        out["diagnostic"]["code"] == "postgresql." + expected["sqlstate"], out)
        else:
            require(out["status"] == "unsupported" and "domainInvocation" not in out, (env, out))
            if mode == "open":
                proof = out["staticContract"]
                require(proof["kind"] == "domain-input" and proof["operation"] == op and
                        proof["invocation"] == "unresolved" and proof["obligations"], proof)
            else:
                require("staticContract" not in out, out)
        if tier == "contract":
            body, creation = actual, create
    run = invoke(["--postgres-typed", *flags], stdin=sql)
    item, = json.loads(run.stdout)["statements"]
    require(not run.returncode and item["static"] == {**creation, "bodyAssurance": body}, (body, item))
    return body


def exercise(db, path, pairs, verify=check):
    counts = Counter()
    for src, line, *pair in pairs:
        fn, domain, oid, op = PROGRAMS[Path(src).name, line]
        cases, types, values = fixtures(op, domain, oid)
        observations = []
        for sql in pair:
            results = [verify(sql, path, dict(tables=[]), op, "open")]
            for nn, checks in cases:
                desc = dict(schema="public", layers=[domain], baseOid=oid, typmod=-1,
                            notNull=nn, checks=checks, default=None)
                schema = dict(tables=[], plpgsqlLocalBinding=desc)
                with db.transaction(force_rollback=True):
                    ddl = f"CREATE DOMAIN {domain} AS {TYPES[oid]}" + (" NOT NULL" if nn else "")
                    db.execute(ddl + "".join(f" CHECK ({c})" for c in checks))
                    db.execute(sql)
                    for args in values:
                        obs = native(db, fn, types, args)
                        env = dict(schema, routineInvocationArguments=args,
                                   routineInvocationNulls=[x is None for x in args])
                        expected = dict(domain=domain, baseOid=oid, operation=op, **obs)
                        results.append((obs, verify(sql, path, env, op, "call", expected)))
                        counts[obs["sqlstate"]] += 1
            env = dict(schema, routineInvocationArguments=values[-1])
            for bad in [dict(env, plpgsqlLocalBinding=dict(desc, **change)) for change in
                        (dict(layers=["other"]), dict(checks=["CURRENT_USER IS NOT NULL"]), dict(default="1"),
                         dict(baseOid=21), dict(schema="elsewhere"))] + [
                    dict(env, routineInvocationArguments=[]),
                    dict(env, routineInvocationArguments=[True] * len(types)),
                    dict(env, routineInvocationNulls=[True] * len(types)),
                    dict(env, routineInvocationArguments=[HI+1] * len(types))]:
                results.append(verify(sql, path, bad, op, "guard"))
                counts["guard"] += 1
            observations.append(results)
        require(observations[0] == observations[1], (fn, op))
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    pairs = programs()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        counts = exercise(db, Path(tmp) / "schema.json", pairs)
    require(counts == {"00000": 152, "23502": 134, "23514": 42, "guard": 162}, counts)
    print("PL/pgSQL domain calls", dict(counts))


if __name__ == "__main__":
    main()
