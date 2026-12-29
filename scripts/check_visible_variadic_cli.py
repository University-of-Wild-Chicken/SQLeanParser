#!/usr/bin/env python3
"""Replay exact variadic, fixed and defaulted matches in three namespaces."""
from collections import Counter
from itertools import permutations
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct
from fixed_scalar_overloads import VISIBLE

PG = "pg_catalog"
ORDERS = [*permutations(("public", "alt", PG)), ("alt", "public"), ("public", "alt")]
TYPES = {16: "boolean", 20: "bigint", 21: "smallint", 23: "integer", 25: "text", 701: "double precision",
         1005: "smallint[]", 1007: "integer[]", 1009: "text[]", 1186: "interval", 3802: "jsonb"}


def declarations():
    # Same effective vector, different declared vectors. Deliberately vary
    # result OIDs so that a wrong binding can also change the output type.
    for header, result in (
        ("public.abs(VARIADIC integer[])", "boolean"),
        ("alt.abs(integer)", "text"),
        ("alt.abs(VARIADIC integer[])", "bigint"),
        ("public.to_hex(VARIADIC smallint[])", "integer"),
        ("public.to_hex(smallint, VARIADIC smallint[])", "boolean"),
        ("alt.to_hex(smallint, smallint)", "bigint"),
        ("alt.to_hex(smallint)", "text"),
        ("public.gcd(integer, integer)", "boolean"),
        ("public.gcd(integer, integer, integer DEFAULT 42)", "text"),
        ("alt.gcd(integer, integer DEFAULT 1)", "bigint"),
        ("public.length(integer, VARIADIC integer[] DEFAULT '{}')", "boolean"),
        ("alt.length(VARIADIC integer[])", "bigint"),
        ("public.jsonb_extract_path_text(jsonb, text)", "integer"),
        ("alt.jsonb_extract_path_text(jsonb, VARIADIC text[])", "bigint"),
        ("public.jsonb_set(jsonb, text[], jsonb)", "boolean"),
        ("alt.jsonb_set(jsonb, text[], jsonb, boolean DEFAULT true)", "bigint"),
        ("public.make_interval()", "boolean"),
        ("alt.make_interval(integer, integer DEFAULT 0)", "text"),
        ("public.jsonb_delete(jsonb, VARIADIC text[])", "integer"),
        ("public.jsonb_delete(jsonb, text)", "boolean"),
    ):
        yield f"CREATE FUNCTION {header} RETURNS {result} LANGUAGE SQL AS $$SELECT NULL::{result}$$"


def samples():
    i = "1::smallint"
    doc = "'{}'::jsonb"
    key = "'k'::text"
    keys = "ARRAY['k'::text]"
    for name, arguments in (
        ("abs", [("1",), ("VARIADIC 1",), ("1", "2"), ("VARIADIC ARRAY[1,2]",), ("1",) * 100]),
        ("to_hex", [(i,), (i, i), (i, i, i), ("VARIADIC ARRAY[1::smallint]",),
                    (i, "VARIADIC ARRAY[1::smallint]"), ("VARIADIC " + i,)]),
        ("gcd", [("1",), ("1", "2"), ("1", "VARIADIC 2"), ("1", "2", "3")]),
        ("length", [("1",), ("1", "2"), ("1", "VARIADIC ARRAY[2]")]),
        ("jsonb_extract_path_text", [(doc, key), (doc, key, key), (doc, "VARIADIC " + keys)]),
        ("jsonb_set", [(doc, keys, doc), (doc, keys, doc, "true")]),
        ("make_interval", [(), ("1",), ("1", "2")]),
        ("jsonb_delete", [(doc, key), (doc, key, key), (doc, "VARIADIC " + keys)]),
    ):
        for args in arguments:
            yield name, len(args), any("VARIADIC " in arg for arg in args), f"SELECT {name}({', '.join(args)}) AS v"


def observe(db, path, case):
    name, arity, marked, query = case
    try:
        with db.transaction(force_rollback=True):
            db.execute("CREATE TEMP VIEW chosen AS " + query)
            # Read the selected declaration from the analyzed call. Visibility
            # of a declared vector alone misses expansion and omitted slots.
            db.execute("SET LOCAL search_path TO pg_catalog")
            row, = db.execute("""
                SELECT n.nspname, p.proname, p.oid, p.proargtypes::oid[], p.provariadic,
                       p.pronargdefaults, p.prorettype, a.atttypid, a.atttypmod, c.collname
                  FROM pg_rewrite r JOIN pg_attribute a ON a.attrelid=r.ev_class
                  JOIN pg_proc p ON p.oid=substring(r.ev_action::text FROM ':funcid ([0-9]+)')::oid
                  JOIN pg_namespace n ON n.oid=p.pronamespace
                  LEFT JOIN pg_collation c ON c.oid=a.attcollation
                 WHERE r.ev_class='pg_temp.chosen'::regclass AND r.rulename='_RETURN'
                   AND a.attnum=1 AND a.attname='v'""").fetchall()
    except psycopg.Error as err:
        require(err.sqlstate == "42725", (path, query, err.sqlstate))
        if name == "to_hex":
            require(arity in (2, 3) and not marked, (path, query))
            inputs = ["smallint"] * arity
        else:
            require(name == "gcd" and arity == 2, (path, query))
            inputs = ["integer", "integer"]
        return "42725", dict(schema="public", name=name, inputs=inputs, searchPath=path,
                             variadicNotation=marked, candidates=2), None
    ns, function, oid, declared, element, defaults, result, typ, mod, collation = row
    require(name == function and result == typ and mod == -1 and len(declared)-arity <= defaults,
            (path, case, row))
    winner = dict(schema=ns, name=name, kind="function", inputs=[TYPES[t] for t in declared],
                  result=TYPES[result], searchPath=path, stockOid=oid if ns == PG else None, variadicNotation=marked)
    if element:
        count = 0 if marked or arity < len(declared) else arity + 1 - len(declared)
        winner["variadic"] = dict(element=TYPES[element], expanded=count)
    if arity < len(declared):
        winner["omittedDefaults"] = len(declared) - arity
    return "00000", winner, collation


def check_static(report, observed, query):
    state, binding, collation = observed
    require(report["profile"] == VISIBLE and report["assurance"] == "declarative"
            and report["externalConditions"], (query, report))
    if state == "42725":
        require(report["status"] == "invalid" and report["evidence"] == "none"
                and report["diagnostic"]["code"] == "postgresql.42725" and "outputColumns" not in report
                and "visibleRoutine" not in report and report["visibleAmbiguity"] == binding, (query, report, binding))
        return dict(report, assurance="executable", status="rejected")
    label = {"boolean": "bool", "integer": "int32"}.get(binding["result"], binding["result"])
    nullable = not (binding["name"] == "make_interval" and binding["schema"] == PG)
    require(report["status"] == "valid" and report["evidence"] == "declarative-derivation"
            and report["visibleRoutine"] == binding and report["catalogUnchanged"]
            and report["outputColumns"] == [dict(name="v", type=label, nullable=nullable)]
            and report["outputCollations"] == [collation] and report["typePrecision"] == "exact",
            (query, observed, report))
    return dict(report, assurance="executable", evidence="checker-acceptance", status="checked", typePrecision="family")


def previous(name):
    base = dict(profile="sqlean-basic-select-v0.37", assurance="declarative")
    if name == "make_interval":
        return dict(base, status="valid", evidence="declarative-derivation", catalogUnchanged=True,
                    typePrecision="exact", outputColumns=[dict(name="v", type="interval", nullable=False)],
                    outputCollations=[None])
    subject = "An array or JSON function" if name.startswith("jsonb_") else "A scalar function"
    return dict(base, status="unsupported", evidence="none", diagnostic=dict(code="function_signature",
                message=subject + " has a competing signature on the supplied search path"))


def run(binary, bins, snapshot):
    items, commands = list(samples()), list(declarations())
    inputs, history, observations, reports = [], [], [], []
    transitions, states, chosen, packing = Counter(), Counter(), Counter(), Counter()
    assurance_checks = 0
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015, db.info.server_version)
        db.execute("CREATE SCHEMA alt")
        for ddl in commands:
            db.execute(ddl)
        for order in ORDERS:
            db.execute("SET LOCAL search_path TO " + ", ".join(order))
            path = list(order) if PG in order else [PG, *order]
            require(db.execute("SELECT current_schemas(true)").fetchone() == (path,), path)
            schema = dict(tables=[], routineRegistry=dict(searchPath=order, definitions=commands))
            rows = typed(binary, snapshot, [s[3] for s in items], schema)
            canonical = typed(binary, snapshot, [a["canonical"] for a in rows], schema)
            reverse = dict(tables=[], routineRegistry=dict(searchPath=order, definitions=commands[::-1]))
            other = typed(binary, snapshot.with_name("reversed.json"), [s[3] for s in items], reverse)
            for sample, a, b, c in zip(items, rows, canonical, other, strict=True):
                query = sample[-1]
                require(a["source"] == query and a["canonical"] == b["canonical"] and a["ast"] == b["ast"]
                        and a["static"] == b["static"] == c["static"], (order, query, a["static"], c["static"]))
                inputs.append([order, query, a["canonical"], a["ast"]])
                result = observe(db, path, sample)
                require(observe(db, path, (*sample[:3], a["canonical"])) == result, (order, query, result))
                observations.append(result)
                report = a["static"]
                checked = check_static(report, result, query)
                state, binding, _ = result
                states[state] += 1
                if state == "00000":
                    chosen[binding["schema"]] += 1
                    if "omittedDefaults" in binding:
                        packing["defaulted"] += 1
                    elif "variadic" in binding:
                        packing["markedArray" if binding["variadicNotation"] else "expanded"] += 1
                    else:
                        packing["fixed"] += 1
                old = previous(sample[0])
                history.append(old)
                if old["status"] == "unsupported":
                    transitions["resolved/" + state] += 1
                elif old["outputColumns"][0]["type"] != report["outputColumns"][0]["type"]:
                    transitions["correctedType"] += 1
                else:
                    require(old["outputColumns"] == report["outputColumns"] and
                            old["outputCollations"] == report["outputCollations"], (query, report, old))
                    transitions["retainedDescriptor"] += 1
                if order in (ORDERS[0], ORDERS[-1]) or state != "00000":
                    for text in (query, a["canonical"]):
                        require(direct(binary, snapshot, text, "contract") == report, (text, report))
                        require(direct(binary, snapshot, text, "checked") == checked, (text, checked))
                        assurance_checks += 2
                reports.append(report)
    require(fingerprint(history) == "4e9ab431f789ac98acfe77241228723f08320fb19275df74a469a7b6b50ca166",
            "previous visible overload reports changed")
    require(fingerprint(observations) == "72e0ac2862d5cf69245c471bc20a6cf31888b6230681a36b6112a41514562de5",
            "native function choices changed")
    require(transitions == {"resolved/00000": 192, "resolved/42725": 16, "correctedType": 9,
                            "retainedDescriptor": 15}, transitions)
    require(chosen == {PG: 70, "alt": 72, "public": 74} and states == {"00000": 216, "42725": 16}, states)
    return dict(definitions=len(commands), programs=len(items), paths=len(ORDERS), contexts=len(inputs),
                priorBinarySha256="3c687bba3005a627e3476e05c0b2b8924c17d0db5ffaad38248db2faa5755f29",
                priorReportsSha256=fingerprint(history), transitions=transitions, winners=chosen, states=states,
                binding=packing, inputsSha256=fingerprint([commands, inputs]), reportsSha256=fingerprint(reports),
                nativeSha256=fingerprint(observations), nativeChecks=2*len(inputs), typedChecks=3*len(inputs),
                assuranceChecks=assurance_checks)


if __name__ == "__main__":
    args = arguments()
    start = digest(args.binary)
    with TemporaryDirectory() as temp:
        result = run(args.binary, args.local_bin, Path(temp) / "registry.json")
    result.update(binarySha256=start, driverSha256=digest(Path(__file__)),
                  postgresSha256=digest(args.local_bin / "postgres"), serverVersion=160015)
    require(digest(args.binary) == start, "binary changed during replay")
    if args.report_json:
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print(result["contexts"], "visible variadic contexts", result["transitions"])
