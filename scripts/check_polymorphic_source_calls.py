#!/usr/bin/env python3
"""Supply one concrete signature for the deferred polymorphic body population."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from plpgsql_body_context import symbolic_body
from sql_family_context import unbound
from check_assurance_cli import EXE, EXIT_CODES, ROOT, invoke
from check_create_schema_cli import canonical, native
from check_plpgsql_source_bodies import SOURCES
from check_plpgsql_polymorphic_entry_cli import UNIVERSAL, check_return
from check_postgresql_cli import connection, sql_identifier
from check_postgresql_grammar_cli import COMMIT, require
from check_prepared_materialization_cli import canon


# Pin the ordered original SQL texts before executing any calls. The bodies are
# confined to a disposable backend and each definition has its own transaction.
COHORT = {
    "sql": (90, "c5a54e4692540407f5f7c583b2dad2e60201bfe2db94824364875c53699351b0"),
    "plpgsql": (18, "641dd4d74c049df522f47d3e9042b21aac4c4e1e166d327ff41450738a6ab4e1"),
}
PRIOR = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-15-static/polymorphic-source-calls.json"
PRIOR_SHA256 = "30daa01747a3af2ecebbc6ff5b72891127c24e360083cdb681aebe41851cc982"
PRIOR_CERTIFIED = "31d5fd0863fec24f8319e9b9b95144d0040a41a6cd12e9e111cf9a91cc29d728"
CERTIFIED = "4ae28a15d4438fe906cf4595db6ff35a7ece6f133b6150785faf951a5acbfcd2"
RECEIPTS_SHA256 = "acb4efe467bbbd694dc052ce9c6a64897a1b1785a60f4307b9d22856cc62b23b"
# Ordered source identities, formal OIDs, actual types, fields and rows from
# independently invoking the 38 unresolved definitions on PostgreSQL 16.15.
CONTROL_SHA256 = "8f57303c8a0750fc93c376d58fb7bddc52f3a4abed42158027ff5e093245b619"
# Use a single integer element in both polymorphic families. Keep ordinary
# parameters concrete and use typed, non-null arguments, including for STRICT.
ENUM = "public.polymorphic_test_enum"
TYPES = {16: "boolean", 23: "integer", 25: "text", 1007: "integer[]",
         2277: "integer[]", 2283: "integer", 3500: ENUM, 3831: "int4range",
         4537: "int4multirange", 4538: "int4multirange",
         5077: "integer", 5078: "integer[]", 5079: "integer", 5080: "int4range"}
VALUES = {"integer": "3", "integer[]": "ARRAY[4,5]", "int4range": "int4range(2,7)",
          "int4multirange": "int4multirange(int4range(2,4),int4range(5,7))",
          "boolean": "TRUE", "text": "'a'", ENUM: "'green'"}
RECORD = [{"name": key, "type": "integer", "nullable": True} for key in ("index", "value")]


def column(name, typ, *values):
    return {"fields": [[name, typ]], "rows": [{name: v} for v in values]}


def pair(typ, value):
    return {"fields": [["r", typ], ["t", "text"]], "rows": [{"r": value, "t": "foo"}]}


# Native expectations for all 38 previously unresolved invocations. Using
# two disjoint ranges distinguishes range_merge from preserving a multirange.
MULTI = "{[2,4),[5,7)}"
INDEXED = {"fields": [["index", "integer"], ["value", "integer"]],
           "rows": [{"index": 1, "value": 4}, {"index": 2, "value": 5}]}
MULTIRANGES = {
    ("multirangetypes.sql", 723): column("anyarray_anymultirange_func", "integer", 6),
    ("multirangetypes.sql", 741): column("range_add_bounds", "integer", 9),
    ("multirangetypes.sql", 747): column("c", "integer", 11),
    ("multirangetypes.sql", 754): column("anycompatiblearray_anycompatiblemultirange_func", "integer", 6),
    ("multirangetypes.sql", 766): column("anycompatiblerange_anycompatiblemultirange_func", "integer", 4),
    ("multirangetypes.sql", 833): pair("int4multirange", MULTI),
    ("multirangetypes.sql", 839): pair("integer[]", [7]),
    ("multirangetypes.sql", 845): pair("int4range", "[2,7)"),
    ("multirangetypes.sql", 850): pair("int4multirange", "{[2,7)}"),
    ("multirangetypes.sql", 856): {"fields": [["i", "integer"], ["r", "int4multirange"]],
                                    "rows": [{"i": 7, "r": MULTI}]},
    ("multirangetypes.sql", 862): {"fields": [["i", "integer"], ["r", "int4multirange"]],
                                    "rows": [{"i": 3, "r": MULTI}]},
    ("multirangetypes.sql", 868): column("mr_polymorphic", "int4multirange", "{[2,7)}"),
    ("polymorphism.sql", 74): column("polyf", "integer[]", [2, 7, 3, 3]),
    ("polymorphism.sql", 102): column("polyf", "int4multirange", MULTI),
    ("polymorphism.sql", 129): column("polyf", "int4multirange", "{[2,7)}"),
    ("polymorphism.sql", 137): column("polyf", "integer", 2),
    ("polymorphism.sql", 145): column("polyf", "int4multirange", "{[2,7)}"),
    ("polymorphism.sql", 153): column("polyf", "int4range", "[2,7)"),
    ("polymorphism.sql", 161): column("polyf", "int4range", "[2,7)"),
    ("polymorphism.sql", 169): column("polyf", "integer", 2),
    ("polymorphism.sql", 1071): column("anyctest", "int4multirange", MULTI),
    ("polymorphism.sql", 1084): column("anyctest", "integer", 9),
}
CONTROLS = {
    **MULTIRANGES,
    ("postgres_fdw.sql", 926): column("least_accum", "integer", 3),
    ("create_aggregate.sql", 100): column("least_accum", "integer", 3),
    ("create_aggregate.sql", 108): column("cleast_accum", "integer", 3),
    ("arrays.sql", 549): column("unnest1", "integer", 4, 5),
    ("arrays.sql", 554): column("unnest2", "integer", 4, 5, 6, 7),
    ("polymorphism.sql", 661): column("myleast", "integer", 4),
    ("polymorphism.sql", 678): column("concat", "text", "4a5"),
    ("polymorphism.sql", 690): column("formarray", "integer[]", [3, 4, 5]),
    ("polymorphism.sql", 791): column("dfunc", "text", "Hello, 3"),
    ("polymorphism.sql", 934): column("dfunc", "integer", 3),
    ("polymorphism.sql", 1125): column("anyctest", "integer[]", [4, 5]),
    ("rangefuncs.sql", 532): INDEXED,
    ("rangefuncs.sql", 550): INDEXED,
    ("enum.sql", 229): column("echo_me", "text", "greenomg"),
    ("updatable_views.sql", 1192): column("snoop", "boolean", True),
    ("updatable_views.sql", 1202): column("leakproof", "boolean", True),
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def certified_digest(rows):
    return digest("".join(r["sqlSha256"] for r in rows if r["status"] == "valid").encode())


def encoded(value):
    # JSON boolean true and integer 1 must remain distinguishable.
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def complete_prior(before, location):
    # In these two cases json_agg(t) in the old driver selected only the
    # column named t. Preserve that projection and check r independently.
    if location in {("rangetypes.sql", 605), ("rangetypes.sql", 617)}:
        full = pair("int4range", "[2,7)") if location[1] == 605 else pair("integer[]", [7])
        projected = {**full, "rows": [r["t"] for r in full["rows"]]}
        require(before["native"] == before["canonicalNative"] == projected, "prior t projection changed")
        return {**before, "native": full, "canonicalNative": full}
    return before


def expected_outputs(location):
    # The two SETOF record descriptors come from their caller. The remaining
    # descriptors are OUT, INOUT or RETURNS TABLE columns.
    declared = location[0] == "multirangetypes.sql" and location[1] in {747, 833, 839, 845, 850, 856, 862}
    if not declared and location not in {("rangefuncs.sql", 532), ("rangefuncs.sql", 550)}:
        return []
    return [{"name": name, "type": "int32" if typ == "integer" else typ, "nullable": True}
            for name, typ in CONTROLS[location]["fields"]]


def comparison(rows):
    """Join by source location as well as text, retaining duplicate SQL from different files."""
    raw = PRIOR.read_bytes()
    require(digest(raw) == PRIOR_SHA256, "prior concrete invocation report changed")
    previous = json.loads(raw)
    old = previous["calls"]
    require(previous["postgresCommit"] == COMMIT and certified_digest(old) == PRIOR_CERTIFIED,
            "prior certified invocation set changed")
    require(len(rows) == len(old), "missing concrete invocation")
    transitions = Counter()
    preserved, controls = 0, []
    for before, after in zip(old, rows, strict=True):
        key = ("language", "source", "line", "sqlSha256", "formalOids")
        location = (Path(before["source"]).name, before["line"])
        types = [TYPES[t] for t in before["formalOids"]]
        require(all(before[k] == after.get(k) for k in key) and
                before.get("invocationTypes", types) == after.get("invocationTypes") == types,
                ("changed concrete invocation", before["source"], before["line"]))
        require(after.get("status") == "valid", ("lost concrete invocation support", location))
        transitions["/".join((before["language"], before["status"], after["status"]))] += 1
        if before["status"] == "valid":
            require(encoded(complete_prior(before, location)) == encoded(after),
                    ("lost or changed concrete result", location))
            preserved += 1
            continue
        require(location in CONTROLS, ("missing native expectation", location))
        expected = CONTROLS[location]
        require(encoded(after.get("native")) == encoded(after.get("canonicalNative")) == encoded(expected)
                and encoded(after.get("outputs")) == encoded(expected_outputs(location)),
                ("unexpected concrete invocation result", location, after))
        controls.append({**{k: after[k] for k in key}, "types": types, "observed": after["native"]})
    require(len(controls) == len(CONTROLS) and digest(encoded(controls)) == CONTROL_SHA256,
            "changed concrete invocation controls")
    require(certified_digest(rows) == CERTIFIED and digest(encoded(rows)) == RECEIPTS_SHA256,
            "changed certified invocation receipts")
    return {"priorReportSha256": PRIOR_SHA256, "priorParserSha256": previous["parserSha256"],
            "priorCertifiedSha256": PRIOR_CERTIFIED, "certifiedSha256": CERTIFIED, "receiptsSha256": RECEIPTS_SHA256,
            "nativeControls": len(controls), "nativeControlsSha256": CONTROL_SHA256,
            "transitions": transitions, "preserved": preserved, "newlyCertified": len(controls)}


def cohort_member(row, lang):
    """Keep all 108 original declarations, independent of new body proofs."""
    if lang == "sql":
        return unbound(row).get("diagnostic") == "routine_polymorphic_invocation"
    body = symbolic_body(row["emptyCatalogContract"])
    if "polymorphicReturn" in body:
        require(row["sqlSha256"] in UNIVERSAL, ("unreviewed body proof", row["sqlSha256"]))
        check_return(row["sqlSha256"], body, compact=True)
        return True
    return (body.get("diagnostic") or {}).get("code") == "routine_polymorphic_invocation"


def population(report, lang):
    rows = [r for r in report["definitions"] if cohort_member(r, lang)]
    require((len(rows), digest("".join(r["sqlSha256"] for r in rows).encode())) == COHORT[lang],
            f"{lang} polymorphic population changed")
    return rows


def contract(sql, schema):
    proc = invoke(["--assurance", "contract", "--schema", str(schema)], stdin=sql)
    result = json.loads(proc.stdout)
    require(proc.returncode == EXIT_CODES["valid"] and result["status"] == "valid", (sql, result))
    run = invoke(["--assurance", "checked", "--schema", str(schema)], stdin=sql)
    checked = json.loads(run.stdout)
    require(run.returncode == EXIT_CODES["checked"] and checked["status"] == "checked" and
            checked["profile"] == result["profile"] == "sqlean-pg16-routine-body-v0.1" and
            checked.get("routineOutputColumns") == result.get("routineOutputColumns"),
            ("mismatched routine assurance tiers", sql, result, checked))
    require(result["evidence"] == "declarative-derivation" and checked["evidence"] == "checker-acceptance",
            (result, checked))
    return {"status": result["status"], "outputs": result.get("routineOutputColumns", [])}


def invocation_context(name, types):
    context = {"tables": [], "routineInvocationTypes": types}
    if name == "array_to_set":
        context["plpgsqlExpectedRecord"] = RECORD
    if ENUM in types:
        schema, label = ENUM.split(".")
        context["typeCatalog"] = {
            "searchPath": ["pg_catalog", schema],
            "enums": [{"schema": schema, "name": label, "labels": ["green", "blue"]}],
            "relations": [],
        }
    return context


def observe(pg, sql, proc, types, outputs):
    actuals = [f"{VALUES[t]}::{t}" for t in types]
    if proc["name"] == "unnest2":
        actuals = ["ARRAY[[4,5],[6,7]]::integer[]"]
    layout = proc.get("parameterLayout", {})
    if layout.get("variadic"):
        require(layout["modes"][-1] == "v" and types[-1] == "integer[]", proc)
        actuals[-1] = "VARIADIC " + actuals[-1]
    target = ".".join(sql_identifier(proc[k]) for k in ("schema", "name"))
    prefix = f"CREATE TYPE {ENUM} AS ENUM ('green','blue');" if ENUM in types else ""
    if proc["kind"] == "p":
        # CALL uses a placeholder for each OUT-only argument.
        modes = layout.get("modes", ["i"] * len(types))
        inputs = iter(actuals)
        args = ["NULL" if mode == "o" else next(inputs) for mode in modes]
        require(next(inputs, None) is None, proc)
        command = f"CALL {target}({', '.join(args)})"
    else:
        descriptor = ' AS a("index" integer, "value" integer)' if proc["name"] == "array_to_set" else ""
        command = f"""CREATE TEMP VIEW invoked AS SELECT * FROM {target}({', '.join(actuals)}){descriptor};
          SELECT json_agg(json_build_array(attname, format_type(atttypid, atttypmod)) ORDER BY attnum)
            FROM pg_attribute WHERE attrelid='pg_temp.invoked'::regclass AND attnum > 0;
          SELECT coalesce(json_agg(t.*), '[]'::json) FROM pg_temp.invoked AS t"""
    observation = native(pg, f"BEGIN; SET LOCAL statement_timeout='5s'; {prefix} {sql.rstrip().rstrip(';')}; "
                             f"{command}; ROLLBACK")
    if proc["kind"] == "f":
        head, values = observation.split("\n", 1)
        fields = json.loads(head)
        if outputs:
            names = {"int32": "integer", "bool": "boolean"}
            require(fields == [[c["name"], names.get(c["type"], c["type"])] for c in outputs],
                    (sql, fields, outputs))
        else:
            require(len(fields) == 1 and fields[0][1] == TYPES.get(proc["result"]), (sql, fields))
        return {"fields": fields, "rows": json.loads(values)}
    return {"callOutput": observation}


def replay(pg, lang, row, schema):
    proc = row["creationContracts"]["source"]["matchedProcRow"]
    canonical_proc = row["creationContracts"]["canonical"]["matchedProcRow"]
    require({**proc, "source": canonical_proc["source"]} == canonical_proc, "changed canonical pg_proc signature")
    source = (SOURCES / row["source"]).read_text()[row["startChar"]:row["endChar"]]
    require(digest(source.encode()) == row["sqlSha256"], "changed source")
    rendered = canonical(source) if lang == "sql" else canon(EXE, source)
    require(digest(rendered.encode()) == row.get("nativeDefinition", row)["canonicalSha256"], "changed rendering")
    result = {k: row[k] for k in ("source", "line", "sqlSha256")}
    result.update(language=lang, formalOids=proc["args"])
    types = [TYPES[t] for t in proc["args"]]
    schema.write_text(json.dumps(invocation_context(proc["name"], types)))
    outcome = contract(source, schema)
    require(outcome == contract(rendered, schema), (source, outcome))
    result.update(outcome, invocationTypes=types)
    original, canonical_call = [observe(pg, sql, proc, types, result["outputs"]) for sql in (source, rendered)]
    require(encoded(original) == encoded(canonical_call), (source, original, canonical_call))
    result.update(native=original, canonicalNative=canonical_call)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True, type=Path)
    parser.add_argument("--reports", default=Path(".lake"), type=Path)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    require(args.report_json is None or not args.report_json.exists() or not args.report_json.samefile(PRIOR),
            "refusing to overwrite the immutable invocation baseline")
    binary = digest(EXE.read_bytes())
    server = digest((args.local_bin / "postgres").read_bytes())
    rows, hashes = [], {}
    with connection(args) as pg, TemporaryDirectory() as directory:
        require(native(pg, "SHOW server_version_num") == "160015", "PostgreSQL version changed")
        for lang in COHORT:
            name = f"{lang}-source-bodies.json"
            raw = (args.reports / name).read_bytes()
            hashes[name] = digest(raw)
            report = json.loads(raw)
            definition = report["definitionReplay" if lang == "sql" else "nativeDefinitionReplay"]
            require(report["binarySha256"] == binary and definition["postgresSha256"] == server
                    and report["postgresCommit"] == COMMIT, "mixed replay inputs")
            rows.extend(replay(pg, lang, row, Path(directory) / "schema.json")
                        for row in population(report, lang))
    totals = Counter(r["language"] + "/" + r["status"] for r in rows)
    compared = comparison(rows)
    require(digest(EXE.read_bytes()) == binary and digest((args.local_bin / "postgres").read_bytes()) == server
            and all(digest((args.reports / name).read_bytes()) == sha for name, sha in hashes.items()),
            "invocation replay inputs changed")
    report = {"parserSha256": binary, "postgresSha256": server, "postgresCommit": COMMIT,
              "inputsSha256": hashes, "counts": totals, "comparison": compared, "calls": rows}
    if args.report_json:
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(dict(totals), "preserved", compared["preserved"], "newly certified", compared["newlyCertified"])


if __name__ == "__main__":
    main()
