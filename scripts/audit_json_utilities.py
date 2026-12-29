#!/usr/bin/env python3
"""Check stock JSON field access, deletion and array formatting across eight contexts."""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import audit_array_json_bodies as base
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest


OBJECT = """'{"a":{"b":[1]},"c":null}'::jsonb"""
# pg_proc 3343 declares VARIADIC text[]. Passing an ordinary array is a different call.
BAD_ARRAY = f"jsonb_delete({OBJECT},ARRAY['a','c'])"


def expressions():
    for target, x in (("integer", "2"), ("text", "'a'::text"), ("date", "date '2024-01-01'"),
                      ("bigint", "1::bigint"), ("bool", "true")):
        for extra in ("", ",ARRAY[0]"):
            yield target + "[]", f"array_fill({x},ARRAY[2]{extra})"
        for extra in ("", ",'none'"):
            yield "text", f"array_to_string(ARRAY[{x},NULL],','{extra})"
        yield "json", f"array_to_json(ARRAY[{x}],true)"
    for extra in ("", ",'none'"):
        yield "text[]", f"string_to_array('a,b,none',','{extra})"
    obj = """'{"a":{"b":[1]},"c":null}'::"""
    for prefix in ("json", "jsonb"):
        value = obj + prefix
        yield prefix, f"{prefix}_strip_nulls({value})"
        yield "text", f"{prefix}_typeof({value})"
        yield "integer", f"{prefix}_array_length('[1,2]'::{prefix})"
        yield prefix, f"{prefix}_object(ARRAY['a','1'])"
        yield prefix, f"{prefix}_object(ARRAY['a'],ARRAY['1'])"
        for extension, target in (("", prefix), ("_text", "text")):
            for location in ("'a'", "'a','b'", "'a','b','0'"):
                yield target, f"{prefix}_extract_path{extension}({value},{location})"
        for suffix, args in (("array", ""), ("object", ""), ("array", "1,'a',NULL,true"),
                             ("object", "'a',1,'b',true")):
            yield prefix, f"{prefix}_build_{suffix}({args})"
    value = OBJECT
    yield "text", f"jsonb_pretty({value})"
    yield "jsonb", f"jsonb_delete_path({value},ARRAY['a','b'])"
    yield "jsonb", f"jsonb_concat({value},'{{}}'::jsonb)"
    yield "jsonb", f"jsonb_delete({value},'a'::text)"
    yield "jsonb", BAD_ARRAY
    yield "jsonb", f"jsonb_delete({value},VARIADIC ARRAY['a','c'])"
    yield "jsonb", f"jsonb_delete({value},'a','c')"
    yield "jsonb", "jsonb_delete('[1,2]'::jsonb,0)"
    for name, arg in (("exists", "'a'::text"), ("exists_all", "ARRAY['a']"), ("exists_any", "ARRAY['a','c']")):
        yield "bool", f"jsonb_{name}({value},{arg})"
    yield "jsonb", f"jsonb_set({value},ARRAY['a'],'[]'::jsonb,false)"


def cases():
    for target, expr in expressions():
        for kind, sql in base.arrays.programs(target, expr):
            yield expr, target, kind, sql


def observe(db, expr, kind, sql, oid):
    if expr != BAD_ARRAY:
        return base.native(db, kind, sql, oid)
    if kind == "select":
        require(base.describe(db, sql) == ("42883", []), sql)
        return "42883", None
    obs = base.bodies.native(db, kind, sql)
    require(obs == (("00000", "42883") if kind.startswith("plpgsql") else ("42883", None)), (sql, obs))
    return obs


def audit(binary, bins, path):
    before = digest(binary)
    items = list(cases())
    texts = [sql for _, _, _, sql in items]
    require(len(items) == len(set(texts)) == 552, "incomplete utility corpus")
    reference = typed(binary, path, texts, None)
    syntax = [(r["ast"], r["canonical"]) for r in reference]
    with local_cluster(bins) as db:
        require(db.info.server_version == 160015 and db.execute("SHOW check_function_bodies").fetchone() == ("on",),
                "unexpected PostgreSQL settings")
        oids = {t: db.execute("SELECT %s::regtype::oid", (t,)).fetchone()[0] for t in sorted({i[1] for i in items})}
        observations = []
        for (expr, target, kind, sql), (_, canonical) in zip(items, syntax, strict=True):
            obs = observe(db, expr, kind, sql, oids[target])
            require(observe(db, expr, kind, canonical, oids[target]) == obs, sql)
            observations.append(obs)
    profiles = {}
    for mode, schema in (("fresh", None), ("explicit", dict(tables=[]))):
        source = reference if schema is None else typed(binary, path, texts, schema)
        rendered = typed(binary, path, [c for _, c in syntax], schema)
        pending, stages = [], Counter()
        decided = Counter()
        for item, a, b, obs, expected in zip(items, source, rendered, observations, syntax, strict=True):
            expr, target, kind, sql = item
            require(a["source"] == sql and (a["ast"], a["canonical"]) == (b["ast"], b["canonical"]) == expected, sql)
            def decide(row):
                if expr == BAD_ARRAY and kind == "select" and row["static"]["status"] != "unsupported":
                    base.bodies.decision(row["static"], "42883", sql)
                    return None
                return base.decision(row, target, kind, mode, obs)

            reason = decide(a)
            require(decide(b) == reason, sql)
            status = reason or ("invalid" if expr == BAD_ARRAY else "valid")
            decided[status] += 1
            stages[kind + "/" + status] += 1
            if reason:
                pending.append(dict(expression=expr, context=kind, reason=reason, sqlstate=obs[1] or obs[0]))
        profiles[mode] = dict(valid=decided["valid"], invalid=decided["invalid"], pending=pending, stages=stages,
                              sourceReportsSha256=fingerprint([r["static"] for r in source]),
                              canonicalReportsSha256=fingerprint([r["static"] for r in rendered]))
    require(before == digest(binary), "parser changed")
    return dict(binarySha256=before, driverSha256=digest(Path(__file__)), serverVersion=160015,
                helpers={Path(m.__file__).name: digest(Path(m.__file__)) for m in (base, base.arrays, base.bodies)},
                postgresSha256=digest(bins / "postgres"), programs=len(items), syntaxSha256=fingerprint(syntax),
                sourcesSha256=fingerprint(texts), nativeTypeOids=oids, observationsSha256=fingerprint(observations),
                callsPerSpelling=sum(call is not None for _, call in observations), profiles=profiles)


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as folder:
        report = audit(opts.binary.resolve(), opts.local_bin.resolve(), Path(folder) / "schema.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    for key, data in report["profiles"].items():
        print(key, data["valid"], "valid,", len(data["pending"]), "open")
