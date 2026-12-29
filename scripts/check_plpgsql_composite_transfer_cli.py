#!/usr/bin/env python3
"""Run the four pinned PL/pgSQL row consumers against both physical field orders."""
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

PIN = "6976691c0d998bf364157b63fda7eaeef964a796d3ae10b27ffed3a86ff373f7"
PROGRAMS = {
    ("aggregates.sql", 1010): ("avg_transfn", "accumulate"),
    ("aggregates.sql", 1032): ("avg_finalfn", "divide"),
    ("aggregates.sql", 1043): ("sum_finalfn", "narrow"),
    ("copy2.sql", 384): ("check_con_function", "compare"),
}
LO, HI = -(2**63), 2**63 - 1
ROWS = [None, [None, None], [None, 0], [0, None], [1, 0], [0, 0], [7, 3], [-7, 3],
        [7, -3], [2**31, 1], [-(2**31), 1], [LO, -1], [HI, HI], [None, HI], [LO, None]]


def programs(binary=EXE):
    pairs = []
    for (path, _, line, sql), *_ in complete_definitions([])[2]:
        if (Path(path).name, line) not in PROGRAMS:
            continue
        src = typed(binary, sql)
        rendered = typed(binary, src["canonical"])
        require(src["ast"] == rendered["ast"] and rendered["canonical"] == src["canonical"], (path, line))
        pairs.append([str(path), line, sql, src["canonical"]])
    require(sha256(json.dumps(pairs).encode()).hexdigest() == PIN, "unreviewed composite input programs")
    return pairs


def calls(op, reverse):
    if op == "compare":
        for value in (None, [None], [0], [1], [-1], [2**31 - 1], [-2**31]):
            yield [value]
        return
    for row in ROWS:
        x = row[::-1] if reverse and row else row
        yield [x, 1] if op == "accumulate" else [x]
    if op == "accumulate":
        for row, n in [([2, 4], None), (None, None), ([HI, 1], 1), ([LO, 4], -1),
                       ([1, 2], -(2**31)), (None, 2**31 - 1)]:
            yield [row[::-1] if reverse and row else row, n]


def native(db, fn, typ, args):
    import psycopg
    value = args[0]
    row = "NULL" if value is None else "row(" + ",".join("%s" for _ in value) + ")"
    qry = f"SELECT to_json({fn}({row}::{typ}" + (",%s::int4" if len(args) == 2 else "") + "))"
    with db.transaction(force_rollback=True):
        try:
            result, = db.execute(qry, (value or []) + args[1:] or None).fetchone()
        except psycopg.Error as exc:
            require(exc.sqlstate in ("22003", "22012"), (qry, args, exc))
            return dict(sqlstate=exc.sqlstate)
    return dict(sqlstate="00000", result=result)


def registration(creation, env, operation, tier):
    """Check the supplied installation separately from the arithmetic result."""
    row, = env["tables"] or env["plpgsqlCompositeTypes"]
    oids = {"smallint": 21, "integer": 23, "bigint": 20, "text": 25, "boolean": 16}
    fields = [dict(name=c["name"], typeOid=oids[c["type"]]) for c in row["columns"]]
    expected = dict(name=row["name"], schema="public", kind="table" if env["tables"] else "composite",
                    attributes=fields, typeOid=17000, arrayOid=17001)
    actual = creation["compositeRegistration"]
    require(creation["stage"] == "plpgsql-creation" and creation["externalConditions"]
            and creation["status"] == ("valid" if tier == "contract" else "checked")
            and creation["priorDiagnostic"]["code"] == "plpgsql.creation_catalog"
            and actual["compiled"] and actual["operation"] == operation and actual["descriptor"] == expected
            and actual["stockSqlstate"] == "42704" and actual["function"]["args"][0] == 17000, creation)


def check(sql, path, env, op, mode, expected=None):
    path.write_text(json.dumps(env))
    flags = ["--schema", str(path)]
    for tier in ("contract", "checked"):
        run = invoke(["--assurance", tier, *flags], stdin=sql)
        out = json.loads(run.stdout)
        require(EXIT_CODES[out["status"]] == run.returncode, out)
        create = out.pop("creationAssurance")
        if mode == "call":
            registration(create, env, op, tier)
        else:
            from check_plpgsql_creation_actions_cli import check_registration
            check_registration(EXE, env, sql, create)
        require(out["stage"] == "plpgsql-body", out)
        actual = out
        if mode == "open":
            from plpgsql_body_context import symbolic_body
            out = symbolic_body(out)
        if mode == "call":
            require(out["compositeInvocation"] == expected and out["externalConditions"], (env, out, expected))
            if expected["sqlstate"] == "00000":
                require(out["status"] == ("valid" if tier == "contract" else "checked"), out)
            else:
                require(out["status"] == ("invalid" if tier == "contract" else "rejected") and
                        out["diagnostic"]["code"] == "postgresql." + expected["sqlstate"], out)
        elif mode == "descriptor":
            require(out["status"] == ("valid" if tier == "contract" else "checked") and
                    "compositeInvocation" not in out, out)
        else:
            require(out["status"] == "unsupported" and "compositeInvocation" not in out, (env, out))
            if mode == "open":
                proof = out["staticContract"]
                require(proof["kind"] == "composite-input" and proof["operation"] == op and
                        proof["invocation"] == "unresolved" and proof["obligations"], proof)
            else:
                require("staticContract" not in out and out["diagnostic"]["code"] == "plpgsql_composite_input", out)
        if tier == "contract":
            body, creation = actual, create
    run = invoke(["--postgres-typed", *flags], stdin=sql)
    item, = json.loads(run.stdout)["statements"]
    require(not run.returncode and item["static"] == {**creation, "bodyAssurance": body}, (body, item))
    return body


def exercise(db, path, pairs, verify=check):
    counts = Counter()
    for src, line, *pair in pairs:
        fn, op = PROGRAMS[Path(src).name, line]
        pred = op == "compare"
        typ = "check_con_tbl" if pred else "avg_state"
        for reverse in ([False] if pred else [False, True]):
            names = ["f1"] if pred else (["count", "total"] if reverse else ["total", "count"])
            data_type = "integer" if pred else "bigint"
            fields = [dict(name=n, type=data_type) for n in names]
            row = dict(schema="public", name=typ, exposeUnqualified=True, columns=fields)
            schema = dict(tables=[], plpgsqlCompositeTypes=[row])
            observations = []
            for sql in pair:
                results = []
                with db.transaction(force_rollback=True):
                    db.execute(f"CREATE TYPE {typ} AS (" + ",".join(n+" "+data_type for n in names) + ")")
                    db.execute(sql)
                    results.append(verify(sql, path, dict(tables=[]), op, "open"))
                    results.append(verify(sql, path, schema, op, "descriptor"))
                    for args in calls(op, reverse):
                        obs = native(db, fn, typ, args)
                        env = dict(schema, routineInvocationArguments=args,
                                   routineInvocationNulls=[x is None for x in args])
                        expected = dict(type=typ, operation=op, columns=names, **obs)
                        results.append((obs, verify(sql, path, env, op, "call", expected)))
                        counts[obs["sqlstate"]] += 1
                    for bad in ([], [[True] if pred else [True, 2]], [[2**31] if pred else [0, 2**63]],
                                [[1, 2, 3]], [None]):
                        args = bad + ([1] if op == "accumulate" else [])
                        env = dict(schema, routineInvocationArguments=args)
                        if bad == [None]:
                            env["routineInvocationNulls"] = [False] * len(args)
                        results.append(verify(sql, path, env, op, "guard"))
                        counts["guard"] += 1
                observations.append(results)
            require(observations[0] == observations[1], (fn, reverse))
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    pairs = programs()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        counts = exercise(db, Path(tmp) / "schema.json", pairs)
    require(counts == {"00000": 170, "22003": 40, "22012": 8, "guard": 70}, counts)
    print("PL/pgSQL composite argument calls", dict(counts))


if __name__ == "__main__":
    main()
