#!/usr/bin/env python3
"""Compare ordered PL/pgSQL transition and final calls with PostgreSQL 16.15."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_composite_transfer_cli import PROGRAMS, programs
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance


LAYOUTS = [
    [("total", "bigint"), ("count", "bigint")],
    [("count", "integer"), ("total", "integer")],
    [("total", "smallint"), ("count", "bigint")],
    [("count", "smallint"), ("total", "bigint")],
    [("flag", "boolean"), ("count", "integer"), ("total", "smallint")],
]
LIMITS = dict(smallint=2**15, integer=2**31, bigint=2**63)
LO, HI = -(2**31), 2**31 - 1


def descriptor(layout):
    return dict(schema="public", name="avg_state", exposeUnqualified=True,
                columns=[dict(name=n, type=t) for n, t in layout])


def groups(layout):
    for xs in [[], [None], [None, None], [0], [-1], [11, None], [3, None, 7], [7, -4],
               [-8, 1], [1, None, 4, 7], [LO, HI], [HI, 1], [LO, -1], [HI, 1, None],
               [32767, 1], [-32768, -1], [None, 32768], [1, 2, None, None, -4, 0, 8]]:
        yield None, xs
    widths = dict(layout)
    a, b = LIMITS[widths["total"]], LIMITS[widths["count"]]
    for x, y, xs in [
            (None, None, []), (None, None, [5]), (None, 0, []), (7, None, [1]),
            (2, 0, []), (3, -1, [7]), (-a, -1, []), (-a, 1, [-1]),
            (a - 1, 1, [1]), (a - 2, 0, [1, 1, None]), (1, b - 1, [1]),
            (1, b - 2, [1, 1]), (a - 1, b - 1, [None, 1]), (7, 0, [None]),
            (7, 3, [-9]), (a - 1, 2, [])]:
        cells = dict(total=x, count=y, flag=True)
        yield [cells[k] for k, _ in layout], xs


def execute(db, notice, fn, values):
    import psycopg
    notice.clear()
    with db.transaction(force_rollback=True):
        try:
            value, = db.execute(
                "SELECT composed(v ORDER BY i) FROM unnest(%s::int4[]) WITH ORDINALITY AS vals(v,i)",
                (values,)).fetchone()
        except psycopg.Error as exc:
            context = exc.diag.context or ""
            require(exc.sqlstate in ("22003", "22012") and ("avg_transfn(" in context or fn + "(" in context),
                    (exc.sqlstate, context, values))
            if "avg_transfn(" in context:
                require(1 <= len(notice) <= len(values), (notice, values))
                return dict(sqlstate=exc.sqlstate, stage="transition", completed=len(notice) - 1)
            outcome = dict(sqlstate=exc.sqlstate)
        else:
            outcome = dict(sqlstate="00000", result=value)
    require(len(notice) == len(values), (notice, values))
    return dict(outcome, stage="final", completed=len(values))


def aggregate(fn, initial=None):
    # Only these hard-coded names and the test's integral, Boolean and NULL
    # cells reach CREATE AGGREGATE. No result or transition is supplied.
    require(fn in ("avg_finalfn", "sum_finalfn"), fn)
    option = ""
    if initial is not None:
        require(all(v is None or type(v) in (bool, int) for v in initial), initial)
        body = ",".join("" if v is None else str(v).lower() for v in initial)
        option = f", INITCOND = '({body})'"
    return ("CREATE AGGREGATE composed(int4) "
            f"(SFUNC = avg_transfn, STYPE = avg_state, FINALFUNC = {fn}{option})")


def declarations(binary, path):
    statements = list(dict.fromkeys(aggregate(fn, initial) for fn in ("avg_finalfn", "sum_finalfn")
                                    for layout in LAYOUTS for initial, _ in groups(layout)))
    left = typed(binary, path, statements, None)
    canonical = [r["canonical"] for r in left]
    right = typed(binary, path, canonical, None)
    for a, b in zip(left, right, strict=True):
        require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"], a["canonical"])
    forms = dict(zip(statements, canonical, strict=True))
    require(len(forms) == 112 and
            digest(encoded(forms)) == "ec7dc9124176b45422f23b7663750833a90db7e61dd16432991807ade969b7ec",
            "changed aggregate declarations")
    return forms


def observe(db, notice, pair, fn, layout, cases, rendered):
    with db.transaction(force_rollback=True):
        db.execute("CREATE TYPE avg_state AS (" + ", ".join(k + " " + t for k, t in layout) + ")")
        for command in pair:
            db.execute(command)
        observations = []
        for initial, inputs in cases:
            # Ordered non-strict transition, including NULLs, then one final call.
            with db.transaction(force_rollback=True):
                command = aggregate(fn, initial)
                db.execute(rendered.get(command, command))
                observations.append(execute(db, notice, fn, inputs))
        return observations


def validate(body, want, tier, where):
    require(body["stage"] == "plpgsql-body", (where, body))
    if want is None:
        require(body["status"] == "unsupported" and "aggregateInvocation" not in body, (where, body))
        return
    good, bad = ("valid", "invalid") if tier == "contract" else ("checked", "rejected")
    require(body.get("aggregateInvocation") == want and body["externalConditions"], (where, body, want))
    if want["sqlstate"] == "00000":
        require(body["status"] == good, (where, body))
    else:
        require(body["status"] == bad and body["diagnostic"]["code"] == "postgresql." + want["sqlstate"],
                (where, body))


def check(args, path, forms, key, info, want, direct, rendered=None):
    bodies = []
    for index, (sql, helper) in enumerate(forms):
        context = dict(info, **{key: helper})
        if index and rendered is not None:
            context["command"] = rendered[info["command"]]
        env = {"tables": [], "plpgsqlAggregateInput": context}
        doc, = typed(args.binary, path, [sql], env)
        where = (key, info)
        report = doc["static"]
        require(report["status"] == "unsupported" and "outputRoutine" not in report, (where, report))
        answer = None if args.baseline else want
        validate(report["bodyAssurance"], answer, "contract", where)
        bodies.append((doc["ast"], doc["canonical"], report))
        if direct:
            for tier in ("contract", "checked"):
                body = assurance(args.binary, sql, tier, path)
                creation = body.pop("creationAssurance")
                require(creation["status"] == "unsupported" and "outputRoutine" not in creation, (where, creation))
                if tier == "contract":
                    require(report == dict(creation, bodyAssurance=body), (where, report, creation, body))
                validate(body, answer, tier, where)
    require(bodies[0] == bodies[1], ("changed on reparse", key, info))


def controls(args, path, source):
    item = descriptor(LAYOUTS[0])
    command = aggregate("avg_finalfn")
    base = dict(command=command, state=item, values=[1, None, 2])
    for patch in [
            dict(state=dict(item, name="wrong")),
            dict(state=dict(item, schema="other")),
            dict(state=dict(item, exposeUnqualified=False)),
            dict(state=descriptor([("total", "integer")])),
            dict(state=descriptor([("count", "boolean"), ("total", "integer")])),
            dict(state=descriptor([("count", "integer"), ("count", "integer")])),
            dict(command=aggregate("avg_finalfn", [1])),
            dict(command=aggregate("avg_finalfn", [2**63, 2])),
            dict(command=aggregate("avg_finalfn", [True, None])),
            dict(command=command.replace("avg_transfn", "another_fn")),
            dict(command=command.replace("avg_state", "another_type")),
            dict(command=command.replace("avg_finalfn", "sum_finalfn")),
            dict(command=command.replace("int4", "bigint")),
            dict(command=command[:-1] + ", FINALFUNC_EXTRA)"),
            dict(command=command[:-1] + ", STYPE = avg_state)"),
            dict(command=command[:-1] + ", INITCOND = '(1,2x)')"),
            dict(command="SELECT 1"),
            dict(values=[LO - 1]), dict(values=[HI + 1]), dict(values=[False]), dict(values=["1"]),
            dict(values=7), dict(result=999), dict(final="avg_finalfn")]:
        check(args, path, zip(source[1032], source[1010], strict=True), "transition",
              dict(base, **patch), None, True)
    for helper in [source[1043], ["SELECT 1", "SELECT 1"],
                   [q.replace("avg_state", "other_state") for q in source[1010]]]:
        check(args, path, zip(source[1032], helper, strict=True), "transition", base, None, True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", default=EXE, type=Path)
    parser.add_argument("--local-bin", required=True, type=Path)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    source = {line: (sql, text) for src, line, sql, text in programs(args.binary)
              if Path(src).name == "aggregates.sql"}
    observations, notices, sampled = [], [], set()
    states = Counter()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "ordered.json"
        rendered = declarations(args.binary, path)
        db.add_notice_handler(lambda msg: notices.append(msg.message_primary)
                              if msg.message_primary.startswith("avg_transfn called with ") else None)
        for line in (1032, 1043):
            fn, operation = PROGRAMS["aggregates.sql", line]
            forms = list(zip(source[1010], source[line], strict=True))
            for layout in LAYOUTS:
                cases = list(groups(layout))
                runs = [observe(db, notices, pair, fn, layout, cases, commands)
                        for pair, commands in zip(forms, ({}, rendered), strict=True)]
                require(runs[0] == runs[1], ("native rendering", layout, fn))
                for (initial, inputs), outcome in zip(cases, runs[0], strict=True):
                    info = dict(state=descriptor(layout), command=aggregate(fn, initial), values=inputs)
                    want = dict(aggregate="composed", type="avg_state", transition="avg_transfn", final=fn, operation=operation,
                                inputCount=len(inputs), **outcome)
                    for key, pairs in [("final", forms), ("transition", [(b, a) for a, b in forms])]:
                        sample = (fn, key, outcome["stage"], outcome["sqlstate"], initial is not None)
                        check(args, path, pairs, key, info, want, sample not in sampled, rendered)
                        sampled.add(sample)
                        states[outcome["sqlstate"]] += 1
                        observations.append([key, info, want])
        controls(args, path, source)
    result = digest(encoded(observations))
    require(len(observations) == 680 and states == {"00000": 466, "22003": 194, "22012": 20}
            and result == "4c9be895124069a3747fc43654e42b445c9f8ad00d3ce933ab3b535cc4d1813d",
            ("aggregate invocation drift", len(observations), states, result))
    print("Ordered PL/pgSQL aggregate calls", len(observations), dict(sorted(states.items())), result)


if __name__ == "__main__":
    main()
