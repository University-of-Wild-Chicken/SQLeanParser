#!/usr/bin/env python3
"""Locate deferred array and JSON calls across queries and routine bodies.

All programs are constants. Only the private PostgreSQL cluster executes
them. Report a body separately from registration, and require a successful
PostgreSQL result for every stage, including those still open in SQLean.
"""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_array_dimensions_cli as arrays
import check_range_literal_bodies_cli as bodies
from check_domain_production_pairs_cli import typed
from check_guarded_utility_syntax_cli import describe
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest


def expressions():
    for values, target, first, second in (
        ("ARRAY[1,2]", "integer[]", "1", "2"),
        ("ARRAY['a','b']", "text[]", "'a'::text", "'b'::text"),
        ("ARRAY[true,false]", "bool[]", "true", "false"),
        ("ARRAY[date '2024-01-01',date '2024-01-02']", "date[]", "date '2024-01-01'", "date '2024-01-02'"),
        ("ARRAY[1::bigint,2::bigint]", "bigint[]", "1::bigint", "2::bigint"),
    ):
        yield target, f"array_append({values},{first})"
        yield target, f"array_prepend({second},{values})"
        yield target, f"array_cat({values},{values})"
        yield target, f"array_replace({values},{first},{second})"
        yield target, f"array_remove({values},{first})"
        yield "integer", f"array_position({values},{first})"
        yield "integer[]", f"array_positions({values},{first})"
        yield "json", f"to_json({values})"
        yield "jsonb", f"to_jsonb({values})"
        yield "json", f"array_to_json({values})"
    yield "jsonb", "jsonb_set_lax('{}'::jsonb,ARRAY['a'],NULL::jsonb)"
    yield "jsonb", "jsonb_set('{}'::jsonb,ARRAY['a'],'1'::jsonb)"
    yield "jsonb", "jsonb_insert('{}'::jsonb,ARRAY['a'],'1'::jsonb)"


def cases():
    for target, expr in expressions():
        for kind, sql in arrays.programs(target, expr):
            yield expr.partition("(")[0], target, kind, sql


def native(db, kind, sql, oid):
    if kind == "select":
        state, fields = describe(db, sql)
        require(state == "00000" and fields == [("v", oid)], (sql, state, fields))
        return state, None
    observation = bodies.native(db, kind, sql)
    require(observation == ("00000", None if kind == "do" else "00000"), (sql, observation))
    return observation


def decision(row, target, kind, mode, obs):
    doc = row["static"]
    result = doc
    if kind.startswith("plpgsql"):
        bodies.decision(doc, obs[0], row["source"])
        result = doc["bodyAssurance"]
        require(result["stage"] == "plpgsql-body", row["source"])
    elif kind == "do":
        require(doc["inlineCompilation"]["status"] == "valid", row["source"])
    if result["status"] == "unsupported":
        return result["diagnostic"]["code"]
    if kind == "select":
        bodies.decision(doc, obs[0], row["source"])
        expected = {"integer": "int32", "bool[]": "boolean[]"}.get(target, target)
        col, = doc["outputColumns"]
        require(doc["typePrecision"] == "exact" and col["name"] == "v" and col["type"] == expected,
                (row["source"], col, expected))
    else:
        bodies.check(kind, row, obs, mode)
    return None


def audit(binary, bins, path):
    before = digest(binary)
    items = list(cases())
    sources = [x[-1] for x in items]
    require(len(items) == len(set(sources)) == 424, "duplicate or missing program")
    profiles = {}
    for mode, schema in (("fresh", None), ("explicit", dict(tables=[]))):
        rows = typed(binary, path, sources, schema)
        rendered = [row["canonical"] for row in rows]
        if mode == "fresh":
            with local_cluster(bins) as db:
                require(db.info.server_version == 160015 and db.execute("SHOW check_function_bodies").fetchone()
                        == ("on",), "unexpected PostgreSQL settings")
                targets = sorted({x[1] for x in items})
                oids = {t: db.execute("SELECT %s::regtype::oid", (t,)).fetchone()[0] for t in targets}
                observations = [native(db, kind, sql, oids[target]) for _, target, kind, sql in items]
                for (_, target, kind, _), sql, obs in zip(items, rendered, observations, strict=True):
                    require(native(db, kind, sql, oids[target]) == obs, sql)
            syntax = fingerprint([(row["ast"], row["canonical"]) for row in rows])
        alternate = typed(binary, path, rendered, schema)
        require(fingerprint([(row["ast"], row["canonical"]) for row in rows]) == syntax, mode)
        pending, stages, ids = Counter(), Counter(), []
        for (name, target, kind, sql), a, b, obs in zip(items, rows, alternate, observations, strict=True):
            require(a["source"] == sql and a["canonical"] == b["canonical"] and a["ast"] == b["ast"], sql)
            gap = decision(a, target, kind, mode, obs)
            require(gap == decision(b, target, kind, mode, obs), sql)
            stages[kind + "/" + (gap or "valid")] += 1
            if gap:
                pending[name] += 1
                ids.append(sql)
        profiles[mode] = dict(valid=len(items) - len(ids), pending=len(ids), byFunction=pending, stages=stages,
                              pendingSha256=fingerprint(ids), sourceReportsSha256=fingerprint([r["static"] for r in rows]),
                              canonicalReportsSha256=fingerprint([r["static"] for r in alternate]))
    require(before == digest(binary), "parser changed during replay")
    return dict(binarySha256=before, driverSha256=digest(Path(__file__)), serverVersion=160015,
                helpers={Path(m.__file__).name: digest(Path(m.__file__)) for m in (arrays, bodies)},
                postgresSha256=digest(bins / "postgres"), programs=len(items), syntaxSha256=syntax,
                sourcesSha256=fingerprint(sources), observationsSha256=fingerprint(observations),
                nativeTypeOids=oids, callsPerSpelling=sum(call is not None for _, call in observations),
                profiles=profiles)


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as folder:
        report = audit(opts.binary.resolve(), opts.local_bin.resolve(), Path(folder) / "schema.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    for key, data in report["profiles"].items():
        print(key, data["valid"], "valid,", data["pending"], "open", data["byFunction"])
