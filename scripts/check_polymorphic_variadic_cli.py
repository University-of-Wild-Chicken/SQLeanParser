#!/usr/bin/env python3
"""Compare PostgreSQL 16.15 polymorphic array expansion and explicit VARIADIC."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_obligations_cli import BASE, typed
from check_polymorphic_source_calls import digest, encoded, population
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import REVIEWED, assurance, definition, observe


def declarations():
    rows = population(json.loads(BASE.read_bytes()), "sql")
    require(digest(encoded([[r["sqlSha256"], r["canonicalSha256"]] for r in rows])) == REVIEWED,
            "upstream declarations changed")
    for i in (8, 9, 53, 54, 55, 67):
        yield definition(rows[i]), False
    for elem, arr in [("anyelement", "anyarray"), ("anycompatible", "anycompatiblearray")]:
        yield (f"CREATE FUNCTION z(a {elem}, VARIADIC b {arr}) RETURNS {elem} "
               "LANGUAGE sql STRICT AS 'SELECT $1'"), True


def cases(name):
    first = {"myleast": "", "anyctest": "", "concat": "','::text"}.get(name, "1")
    for tail in ["", "1", "1,2", "NULL::integer", "NULL", "NULL, NULL", "NULL, 2",
                 "2::bigint", "1,2::bigint", "ARRAY[1]", "NULL::integer[]", "'x'::text",
                 "VARIADIC ARRAY[1]", "VARIADIC ARRAY[1::smallint]", "VARIADIC ARRAY[1,2::bigint]",
                 "VARIADIC ARRAY[NULL::integer]", "VARIADIC ARRAY[]::integer[]",
                 "VARIADIC 1", "VARIADIC NULL", "VARIADIC NULL::integer[]",
                 "VARIADIC NULL::text[]", "VARIADIC ARRAY['x']", "1, VARIADIC ARRAY[2]"]:
        yield ", ".join(x for x in (first, tail) if x)
    if name == "z":
        yield from ["a=>1, VARIADIC b=>ARRAY[1]", "1, VARIADIC b:=ARRAY[1]",
                    "b=>ARRAY[1], VARIADIC a=>1", "a=>1, VARIADIC ARRAY[1]",
                    "1, VARIADIC a=>ARRAY[1]", "a=>1, VARIADIC a=>1",
                    "a=>1, VARIADIC b=>1", "VARIADIC b=>ARRAY[1]", "a=>1, VARIADIC b=>NULL",
                    "NULL, VARIADIC ARRAY[1]", "NULL, VARIADIC NULL", "NULL, VARIADIC NULL::int[]",
                    "NULL::integer, NULL::integer", "VARIADIC 1", "VARIADIC ARRAY[1]"]


def compare(args, db, path, forms, proc, actual):
    call = "SELECT public." + proc["name"] + "(" + actual + ")"
    path.write_text(json.dumps(dict(tables=[], routineNamedCall=call)))
    observations = [observe(db, s, call) for s in forms]
    result = observations[0]
    require(result == observations[1], (call, observations))
    state = result["sqlstate"]
    detail = None
    for text in forms:
        for tier in ("contract", "checked"):
            doc = assurance(args.binary, text, tier, path)
            if args.baseline:
                require(doc["status"] == "unsupported" and "namedCall" not in doc, (call, doc))
                continue
            report = doc.get("namedCall")
            if detail is None:
                detail = report
            require(report and report == detail and doc["externalConditions"], (text, call, result, doc))
            if state == "00000":
                require(doc["status"] == ("valid" if tier == "contract" else "checked") and
                        doc["evidence"] == ("declarative-derivation" if tier == "contract" else "checker-acceptance"),
                        (text, call, result, doc))
                ts, flags = report["inputTypes"], report["nullInputs"]
                require(report["stage"] == "bound" and ts[-1].endswith("[]") and
                        len(ts) == len(flags) == len(proc["args"]), (call, result, report))
                if "VARIADIC" in call:
                    require(report["variadic"] == "explicit", report)
                else:
                    require(not flags[-1] and report["variadic"] == "expanded" and
                            report["variadicElements"] == report["supplied"] - len(ts) + 1 and
                            ts[-1] == report["elementType"] + "[]", report)
                skip = proc["strict"] and any(flags)
                require(doc.get("routineBodySkipped", False) == skip and
                        (not skip or result["rows"] == [[None]]), (text, call, result, doc))
                projected = {"concat": "text", "formarray": ts[-1], "anyctest": ts[-1]}.get(
                    proc["name"], ts[-1][:-2])
                require(result["fields"][0][1] == projected, (call, result, report))
            else:
                require(doc["status"] == ("invalid" if tier == "contract" else "rejected") and
                        doc["diagnostic"]["code"] == "postgresql." + state and
                        report.get("sqlstate") == state, (text, call, result, doc))
    return state


def boundaries(args, path, forms):
    calls = ["SELECT public.z(1, 'bad')", "SELECT public.z(1,VARIADIC '{1}')",
             "SELECT public.z(1,VARIADIC ARRAY[column_ref])", "SELECT public.z(1,2) FROM t",
             "SELECT public.z(1,2); SELECT 1", "SELECT other.z(1,2)", "SELECT z(1,2)",
             "SELECT public.z(1,2 ORDER BY 1)", "SELECT public.z(1,VARIADIC ARRAY[1] ORDER BY 1)"]
    contexts = [dict(tables=[], routineNamedCall=call) for call in calls]
    contexts.append(dict(tables=[], routineNamedCall="SELECT public.z(1,2)", routineInvocationTypes=[]))
    for ctx in contexts:
        path.write_text(json.dumps(ctx))
        for text in forms:
            for tier in ("contract", "checked"):
                doc = assurance(args.binary, text, tier, path)
                require(doc["status"] == "unsupported" and "namedCall" not in doc, (ctx, doc))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    counts = [Counter(), Counter()]
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        path = Path(tmp) / "input.json"
        for text, synthetic in declarations():
            item = typed(args.binary, text)
            other = typed(args.binary, item["canonical"])
            require(item["ast"] == other["ast"] and other["canonical"] == item["canonical"], text)
            proc = item["static"]["outputRoutine"]
            forms = (text, item["canonical"])
            for actual in cases(proc["name"]):
                counts[synthetic][compare(args, db, path, forms, proc, actual)] += 1
        boundaries(args, path, forms)
    require(counts == [{"00000": 83, "42704": 6, "42804": 6, "42883": 43},
                       {"00000": 39, "42601": 4, "42804": 1, "42883": 32}], counts)
    print("SQL variadic pairs", [dict(sorted(x.items())) for x in counts])


if __name__ == "__main__":
    main()
