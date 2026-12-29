#!/usr/bin/env python3
"""Ordered aggregate body checks with mixed integer and decimal state in PG16.15."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_aggregate_calls_cli import aggregate, check, descriptor, execute
from check_plpgsql_composite_transfer_cli import PROGRAMS, programs
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require


PIN = "217c381e49125dc7ae293a253d68b6c3443863091bd0f74665a2e367348612f2"
LAYOUTS = [
    [("total", "numeric"), ("count", "numeric")],
    [("count", "smallint"), ("total", "numeric(4,2)")],
    [("total", "integer"), ("count", "numeric(2,1)")],
    [("total", "numeric(2,4)"), ("count", "integer")],
    [("total", "smallint"), ("count", "smallint"), ("flag", "numeric")],
    [("flag", "boolean"), ("count", "numeric"), ("total", "numeric(12)")],
]
EXTRA = [
    # Two-stage quotient rounding, NULL arithmetic, trailing zero scale and int4 limits.
    [(f"{10**24 - 1},{2 * 10**24}", []), (f"{10**18 - 1},{2 * 10**18}", []),
     ("-7.0,2.0000", []), ("-2147483648.5,1", []), ("2147483647.5,1", []),
     ("2147483646.5,1", [1]), (",0", []), ("12.5,", [2]), ("7.500,-1", [0]),
     ("+.5,1.", []), ("-.5,0.1e+1", []), (" -001.2240e+2 ,+1_0", [2]),
     ("1_000.1_23,10_0e+1_0", [9]), ("1.0e+9,0.5e-3", []), ("1e9,1.250e2", [1]),
     ("0.e+2,-.5", [2])],
    # Precision checks apply after the textual state is rounded to its storage scale.
    [("1,0.495", []), ("1,-0.495", []), ("2,0.494", []), ("0,1.50", []),
     ("1,98.995", [1, None]), ("32766,0", [1, 1, None]), ("32767,99.99", [None, 1]),
     ("0,98.99", [1, 1]), ("1,-98.99", [-1, -1]), (",", [7])],
    [("7,-0.04", []), ("7,-0.05", []), ("1,8.9", [1, 1, None]),
     ("1,-1", [1]), ("1,9.9", [None, 0]), ("2147483647,1", [1, None]),
     ("-2147483648,-1", []), (",7.5", [1])],
    [("0.00994,1", [0]), ("0.00994,1", [1, None]), ("-0.00005,0", []),
     ("0.00001,0", []), ("0.0010,", [0]), ("0,2147483647", [0])],
    [(",,1.5", [9]), (",,", [9]), ("-32768,-1,0", []), ("7,2,1.25", []),
     ("32767,1,", [1, None]), ("7,0,", []), ("7,32767,1", [1])],
    [("false,,", [9]), ("true,0,7.50", []), ("false,2,-7.50", []), ("true,,-3.49", [1]),
     ("true,-1,0.49", [1]), ("true,2,999999999999", [1, None]), ("false,1,5.5", [None, -4])],
]


def cases():
    common = [[], [None], [0], [1], [3, None, 7], [-8, 1], [7, -4], [0, None],
              [2**31 - 1, 1], [-(2**31), -1], [2, None, None, 4, 1, -2]]
    for layout, extra in zip(LAYOUTS, EXTRA, strict=True):
        yield layout, [(None, values) for values in common] + extra


def command(fn, initial):
    base = aggregate(fn)
    return base if initial is None else base[:-1] + f", INITCOND = '({initial})')"


def render(binary, path):
    raw = list(dict.fromkeys(command(fn, initial) for fn in ("avg_finalfn", "sum_finalfn")
                             for _, groups in cases() for initial, _ in groups))
    left = typed(binary, path, raw, None)
    canonical = [r["canonical"] for r in left]
    right = typed(binary, path, canonical, None)
    for a, b in zip(left, right, strict=True):
        require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"], a["canonical"])
    return dict(zip(raw, canonical, strict=True))


def native(db, notices, pair, fn, layout, groups, rendered):
    observations = []
    with db.transaction(force_rollback=True):
        db.execute("CREATE TYPE avg_state AS (" + ", ".join(k + " " + t for k, t in layout) + ")")
        for sql in pair:
            db.execute(sql)
        for initial, inputs in groups:
            with db.transaction(force_rollback=True):
                ddl = command(fn, initial)
                db.execute(rendered.get(ddl, ddl))
                observations.append(execute(db, notices, fn, inputs))
    return observations


def controls(args, path, source):
    fn = "avg_finalfn"
    base = dict(state=descriptor(LAYOUTS[1]), command=command(fn, None), values=[7, None, 4])
    bad = ["1,NaN", "1,Infinity", "1,1e99999", "1,100", "1,99.995", "1,-99.995", "1,0.1.2",
           "1,-", "1,+", "1,0_.", "1,._4", "1,1,1", "0.0,1", "32768,1", "1,1." + "0"*39]
    patches = [dict(command=command(fn, init)) for init in bad]
    patches.extend([dict(values=[2**31]), dict(values=[None, True]), dict(values=[3.5]),
                    dict(state=descriptor([("total", "numeric(39,2)"), ("count", "integer")])),
                    dict(state=descriptor([("total", "numeric"), ("count", "boolean")])),
                    dict(command=command(fn, None).replace("avg_state", "other_type")),
                    dict(command=command("sum_finalfn", None)), dict(transition="avg_transfn")])
    for patch in patches:
        check(args, path, zip(source[1010], source[1032], strict=True), "final",
              dict(base, **patch), None, True)
    return len(patches)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", default=EXE, type=Path)
    parser.add_argument("--local-bin", required=True, type=Path)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    source = {n: (sql, canon) for src, n, sql, canon in programs(args.binary)
              if Path(src).name == "aggregates.sql"}
    observations, notices, counts = [], [], Counter()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        path = Path(tmp) / "schema.json"
        rendered = render(args.binary, path)
        db.add_notice_handler(lambda msg: notices.append(msg.message_primary)
                              if msg.message_primary.startswith("avg_transfn called with ") else None)
        for line in (1032, 1043):
            fn, op = PROGRAMS["aggregates.sql", line]
            forms = list(zip(source[1010], source[line], strict=True))
            for layout, groups in cases():
                runs = [native(db, notices, pair, fn, layout, groups, spellings)
                        for pair, spellings in zip(forms, ({}, rendered), strict=True)]
                require(runs[0] == runs[1], ("native rendering", layout, fn))
                for (initial, inputs), outcome in zip(groups, runs[0], strict=True):
                    info = dict(state=descriptor(layout), command=command(fn, initial), values=inputs)
                    want = dict(aggregate="composed", type="avg_state", transition="avg_transfn", final=fn,
                                operation=op, inputCount=len(inputs), **outcome)
                    for key, pair in [("final", forms), ("transition", [(b, a) for a, b in forms])]:
                        check(args, path, pair, key, info, want, True, rendered)
                        counts[op, outcome["stage"], outcome["sqlstate"]] += 1
                        observations.append([key, info, want])
        guards = controls(args, path, source)
    result = digest(encoded([rendered, observations]))
    require(result == PIN and guards == 23 and len(observations) == 480 and len(rendered) == 108,
            (counts, guards, len(rendered), result))
    print("PL/pgSQL aggregate numeric", len(observations), dict(sorted(counts.items())),
          "guards", guards, "aggregates", len(rendered), result)


if __name__ == "__main__":
    main()
