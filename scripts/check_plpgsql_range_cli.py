#!/usr/bin/env python3
"""Exercise the visible and returned rows of polymorphic PL/pgSQL FROM calls."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_polymorphic_entry_cli import programs
from check_polymorphic_from_cli import filter_control, order_control, pagination_control, plan
from check_polymorphic_named_cli import trials
from check_polymorphic_obligations_cli import typed
from check_postgresql_cli import sql_identifier
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance, command, observe, vectors


PAIRS = "9ac87462babc004295a2c35afd0193e15a8488fb88dec0bbbb61227e56acd7bd"
NAMED = {"00000": 51, "42601": 30, "42704": 8, "42804": 23, "42883": 30}
RANGE = {"00000": 70, "22000": 3, "22003": 6, "42601": 19, "42704": 3, "42804": 1,
         "42883": 6, "42P10": 19}


def declarations(binary):
    for line, forms in programs().items():
        a, b = (typed(binary, sql) for sql in forms)
        require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"] == forms[1] + ";", line)
        proc, other = (item["static"]["outputRoutine"] for item in [a, b])
        require({**proc, "source": other["source"]} == other and proc["schema"] == "public", line)
        yield line, forms, proc


def queries(line, proc):
    name = "public." + sql_identifier(proc["name"])
    for text, _ in trials(proc):
        yield "named", "SELECT * FROM " + name + "(" + text + ")"
    if line == 229:
        # The native enum label and its OID are absent.
        return
    cases = vectors(proc, arithmetic=True)
    first = command(proc, cases[0])
    last = command(proc, cases[1])
    width = 2 if line in (1656, 1746, 1758) else 1
    aliases = ", ".join("a" + str(i) for i in range(width + 1))
    yield "range", first
    yield "range", first + " AS t(" + aliases + ")"
    yield "range", first + " AS t(x integer)"
    yield "range", "SELECT * FROM LATERAL ROWS FROM (" + last.removeprefix("SELECT * FROM ") + \
                   ") WITH ORDINALITY AS t(" + aliases + ")"
    yield "range", "SELECT * FROM " + name + "(" + ", ".join("NULL::" + t for t in cases[0]["types"]) + ")"
    if line == 1656:
        for call in [
            "(b=>ARRAY[2],a=>1,c=>3,d=>4)",
            "(b=>ARRAY[2],a=>1,c=>3,d=>4) AS t(x int)",
            "(d=>4,c=>3,b=>ARRAY[2],a=>1)",
            "(1,ARRAY[2],d=>4::bigint,c=>3)",
            "(1,ARRAY[ARRAY[2],ARRAY[3]],3,4)",
            "(b=>ARRAY[ARRAY[2]],a=>1,c=>3,d=>4)",
            "(b=>ARRAY[ARRAY[2]],a=>1,c=>3,d=>4) AS t(j integer)",
        ]:
            yield "range", "SELECT * FROM " + name + call
    if line in (1565, 1575):
        for text in ["2147483645", "2147483646", "2147483647", "2147483647::bigint",
                     "9223372036854775805", "9223372036854775806", "9223372036854775807"]:
            yield "range", "SELECT * FROM " + name + "(x => " + text + ")"
        yield "range", "SELECT * FROM " + name + "(2147483647) AS t(a,b)"
        for text in ["TRUE", "'z'::varchar", "ARRAY[1,2]", "ARRAY[ARRAY[1],ARRAY[2]]"]:
            yield "range", "SELECT * FROM " + name + "(" + text + ")"
    if line in (1565, 1575):
        for text in ["x=>1.25", "x=>-5.5::numeric", "1e512"]:
            yield "range", "SELECT * FROM " + name + "(" + text + ")"
    if line == 1612:
        yield "range", "SELECT * FROM " + name + "(numrange(1.25,3.75))"
    if line == 1656:
        yield "range", "SELECT * FROM " + name + "(1,ARRAY[2],3.25,4.6)"
    if line == 587:
        for text in ["4", "1", "NULL::integer"]:
            yield "range", "SELECT * FROM " + name + "(size=>" + text + ",ad=>2,grp=>ARRAY[ARRAY[1]])"


def visible_fields(db, info):
    # Compare the visible type identity even if the contract uses a SQL
    # alias such as varchar[] for character varying[].
    return [[column["name"], db.execute("SELECT format_type(%s::regtype,NULL)",
                                        (column["type"],)).fetchone()[0]]
            for column in info["visibleColumns"]]


def compare(args, db, path, forms, proc, query):
    path.write_text(json.dumps(dict(tables=[], routineNamedCall=query)))
    first, second = [observe(db, sql, query) for sql in forms]
    require(first == second, (forms, query, first, second))
    state = first["sqlstate"]
    docs = [assurance(args.binary, sql, tier, path) for sql in forms for tier in ("contract", "checked")]
    context = (query, forms[1], first, docs[0])
    if args.baseline:
        require(all(d["status"] == "unsupported" and "declaredRange" not in d for d in docs), context)
        return state
    doc = docs[0]
    named, info = doc.get("namedCall"), doc.get("declaredRange")
    expect = ["valid", "checked"] if state == "00000" else ["invalid", "rejected"]
    require([d["status"] for d in docs] == expect * 2, context)
    require(named and all(d.get("namedCall") == named and d.get("declaredRange") == info and
                          d["externalConditions"] for d in docs), context)
    if state != "00000":
        require(doc["diagnostic"]["code"] == "postgresql." + state and
                all(d["diagnostic"] == doc["diagnostic"] for d in docs), context)
    if named["stage"] != "bound":
        require(named["sqlstate"] == state and info is None, context)
        return state
    if state == "42883":
        require(doc["controlStage"] == "body-operator" and info["stage"] == "bound", context)
        return state
    stage = {"00000": "bound", "42704": "output-resolution", "42804": "row-transfer",
             "22003": "body-execution", "22000": "body-execution"}.get(state, "range-binding")
    require(info and info["stage"] == stage and info.get("sqlstate", "00000") == state, context)
    if state in ("42704", "42804", "22003", "22000") or "ORDINALITY" in query:
        for form in forms:
            tree = typed(args.binary, form, path)["static"]
            body = tree.get("bodyAssurance", tree)
            require(body.get("declaredRange") == info and body.get("namedCall") == named and
                    body["status"] == doc["status"], context)
    if state in ("42704", "42804", "22003", "22000"):
        fields, other = [plan(db, sql, query) for sql in forms]
        require(fields == other, context)
        if state == "42704":
            require(fields == state and "visibleColumns" not in info, context)
        else:
            visible = visible_fields(db, info)
            require(visible == fields, context)
            if state == "42804":
                require([c["type"] for c in info["visibleColumns"]] !=
                        [c["type"] for c in info["columns"]], context)
    elif state == "00000":
        require([d["evidence"] for d in docs] == ["declarative-derivation", "checker-acceptance"] * 2, context)
        visible = visible_fields(db, info)
        require(visible == first["fields"] and len(first["rows"]) == 1, context)
        require(info["withOrdinality"] == ("WITH ORDINALITY" in query) and
                info["rowsFrom"] == ("ROWS FROM" in query), context)
        skipped = proc["strict"] and any(named["nullInputs"])
        require(all(d.get("routineBodySkipped", False) == skipped for d in docs), context)
        if skipped:
            require(first["rows"][0][0] is None, context)
        if info["withOrdinality"]:
            require(first["rows"][0][-1] == "1" and not info["visibleColumns"][-1]["nullable"], context)
    return state


def controls(args, db, path, forms):
    call = "SELECT * FROM public.f1(x=>1)"
    filter_control(args, db, path, forms, call + " WHERE false", "empty")
    order_control(args, db, path, forms, call + " ORDER BY 1")
    for tail in (" WHERE false LIMIT 1", " ORDER BY 1 LIMIT 1"):
        pagination_control(args, db, path, forms, call + tail)
    inputs = [dict(routineNamedCall=q) for q in [
        call + "; SELECT 1", call + " LIMIT 1 FOR UPDATE",
        call.replace("public.", "other."), call.replace("public.", ""),
        call.replace("x=>1", "x=>v"), call.replace("x=>1", "x=>NULL::user_type"),
        "SELECT * FROM ROWS FROM (public.f1(1), public.f1(2))",
    ]]
    inputs.append(dict(routineNamedCall=call, routineInvocationTypes=["integer"]))
    for env in inputs:
        path.write_text(json.dumps(dict(tables=[], **env)))
        for sql in forms:
            for tier in ("contract", "checked"):
                doc = assurance(args.binary, sql, tier, path)
                require(doc["status"] == "unsupported" and "declaredRange" not in doc, (env, doc))


def target_phase(args, db, path, forms, actual, code):
    """The existing SELECT target contract covers static body checking only."""
    sql = "SELECT public.f1(" + actual + ")"
    path.write_text(json.dumps(dict(tables=[], routineNamedCall=sql)))
    for form in forms:
        require(observe(db, form, sql)["sqlstate"] == code, (form, sql))
        for tier, status in (("contract", "valid"), ("checked", "checked")):
            doc = assurance(args.binary, form, tier, path)
            require(doc["stage"] == "plpgsql-body" and doc["status"] == status and
                    "declaredRange" not in doc and
                    any("execution are external" in c for c in doc["externalConditions"]), (sql, doc))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    totals, pairs = Counter(), []
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        path = Path(tmp) / "schema.json"
        for line, forms, proc in declarations(args.binary):
            if line == 1565:
                controls(args, db, path, forms)
                target_phase(args, db, path, forms, "x=>2147483647", "22003")
            if line == 1656:
                target_phase(args, db, path, forms, "b=>ARRAY[ARRAY[2]],a=>1,c=>3,d=>4", "22000")
            seen = set()
            for kind, query in queries(line, proc):
                if query in seen:
                    continue
                seen.add(query)
                pairs.append((line, query))
                state = compare(args, db, path, forms, proc, query)
                totals[kind, state] += 1
    require(hashlib.sha256(json.dumps(pairs).encode()).hexdigest() == PAIRS, "PL/pgSQL range inputs changed")
    expected = {(kind, state): n for kind, group in [("named", NAMED), ("range", RANGE)]
                for state, n in group.items()}
    require(totals == expected and len(pairs) == len(set(pairs)) == 269, totals)
    results = Counter()
    for (_, state), count in totals.items():
        results[state] += count
    print("PL/pgSQL FROM pairs", len(pairs), dict(sorted(results.items())))


if __name__ == "__main__":
    main()
