#!/usr/bin/env python3
"""Compare ordinary positional SELECT targets with PostgreSQL 16.15."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_from_cli import functions
from check_polymorphic_obligations_cli import typed
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance, command, observe, vectors


LEGACY_PAIRS = "24aab519cfa5aadfe7109309d094ae14b91aebee7448254db6bad3c1147cd542"
PAIRS = "9decb091d91176d2684fc8afc2b56fc1d1edf388ca56d3f9933e5c229076b282"
EXPECTED = {"00000": 778, "42704": 4, "42804": 43, "42883": 349, "54023": 1}


def calls(proc):
    # Keep every numeric vector, including the independent cross product
    # of the simple and compatible families. Never supply a FROM descriptor.
    for vector in vectors(proc, arithmetic=True):
        query = command(proc, vector)
        require(query.startswith("SELECT * FROM ") and vector["expectedRecord"] is None, query)
        yield "SELECT " + query.removeprefix("SELECT * FROM ")
    head = "SELECT public." + proc["name"] + "("
    for vector in vectors(proc, arithmetic=False):
        args = ", ".join("NULL::" + t for t in vector["types"])
        yield head + args + ") AS projected"
    for args in ["", "NULL", "1", "1, 2, TRUE", "ARRAY[1], NULL"]:
        yield head + args + ")"
    if proc["name"] == "dfunc" and proc.get("argumentNames"):
        yield head + "1, NULL::text)"
        yield head + ", ".join(["1"] * 101) + ")"
    if proc["name"] == "first_el":
        yield head + "ARRAY[2,3])"
        yield head + "ARRAY[1.7e-4,3.25])"
        yield head + "ARRAY[numrange(-0.10001,1e-5),numrange(0.1,1)])"


def format_name(label):
    # format_type renders these aliases differently than the input contract.
    base = label.removesuffix("[]")
    return {"timestamp": "timestamp without time zone", "timestamptz": "timestamp with time zone",
            "varchar": "character varying"}.get(base, base) + label[len(base):]


def compare(args, db, path, forms, proc, call):
    path.write_text(json.dumps(dict(tables=[], routineNamedCall=call)))
    obs, other = [observe(db, form, call) for form in forms]
    context = (forms[0], call, obs)
    require(obs == other, (context, other))
    state = obs["sqlstate"]
    docs = [assurance(args.binary, form, tier, path) for form in forms for tier in ("contract", "checked")]
    if args.baseline:
        require(all(d["status"] == "unsupported" and "namedCall" not in d for d in docs), (context, docs))
        return state
    ok = state == "00000"
    expected = ["valid", "checked"] if ok else ["invalid", "rejected"]
    require([d["status"] for d in docs] == expected * 2, (context, docs[0]))
    doc = docs[0]
    detail, col = doc.get("namedCall"), doc.get("selectedCall")
    require(detail and all(d.get("namedCall") == detail and d.get("selectedCall") == col and
                           "declaredRange" not in d and "recordCall" not in d and d["externalConditions"]
                           for d in docs), (context, docs))
    if proc["name"] in ("dfunc", "dup", "first_el"):
        for form in forms:
            st = typed(args.binary, form, path)["static"]
            body = st.get("bodyAssurance", st)
            require(body.get("namedCall") == detail and body.get("selectedCall") == col and
                    body["status"] == doc["status"], (context, doc, body))
    if not ok:
        require(doc["diagnostic"]["code"] == "postgresql." + state and
                all(d["diagnostic"] == doc["diagnostic"] for d in docs), (context, doc))
        if detail["stage"] != "bound":
            require(detail["sqlstate"] == state and col is None, (context, doc))
        return state
    require([d["evidence"] for d in docs] == ["declarative-derivation", "checker-acceptance"] * 2,
            (context, doc))
    n = len(proc["args"])
    k = detail["supplied"]
    require(detail["stage"] == "bound" and detail["positions"] == list(range(k)) and
            detail["defaults"] == list(range(k, n)) and
            len(detail["inputTypes"]) == len(detail["nullInputs"]) == n, (context, detail))
    require(col and [[col["name"], format_name(col["type"])]] == obs["fields"] and
            col["setReturning"] == proc["setResult"], (context, col, proc))
    if col["type"] == "record":
        # The same call in FROM exposes the attributes individually.
        row = observe(db, forms[0], call.replace("SELECT ", "SELECT * FROM ", 1))
        expected_fields = [[c["name"], format_name(c["type"])] for c in col["fields"]]
        require(row.get("fields") == expected_fields, (context, col, row))
    else:
        require([c["type"] for c in col["fields"]] == [col["type"]], (context, col))
    skip = proc["strict"] and any(detail["nullInputs"])
    require(all(d.get("routineBodySkipped", False) == skip for d in docs), (context, doc))
    if skip:
        require(obs["rows"] == ([] if proc["setResult"] else [[None]]), (context, doc))
    return state


def boundaries(args, path):
    source = "CREATE FUNCTION f(a anyelement) RETURNS anyelement LANGUAGE SQL AS 'SELECT $1'"
    contexts = [dict(tables=[], routineNamedCall=call) for call in [
        "SELECT f(1)", "SELECT other.f(1)", "SELECT public.g(1)", "SELECT public.f(x)",
        "SELECT public.f(NULL::custom)", "SELECT public.f(1) FROM t", "SELECT public.f(1), 1",
        "SELECT public.f(1) ORDER BY 1", "SELECT public.f(1) WHERE false", "SELECT public.f(1); SELECT 2",
        "SELECT public.f(ARRAY[1,'bad'])", "SELECT public.f(numrange(1.001, 1.00001))",
        "SELECT public.f(numrange(1.2,1.1))", "SELECT public.f(1e100000)",
        "SELECT public.f(numrange(2.1, 3.2, '[]'))", "SELECT public.f(other.numrange(1.0, 2.0))"]]
    call = "SELECT public.f(1)"
    contexts.extend([dict(tables=[], routineNamedCall=call, routineInvocationTypes=["integer"]),
                     dict(tables=[], routineNamedCall=call, unrelated=True)])
    for context in contexts:
        path.write_text(json.dumps(context))
        for tier in ("contract", "checked"):
            doc = assurance(args.binary, source, tier, path)
            require(doc["status"] == "unsupported" and "namedCall" not in doc and "selectedCall" not in doc,
                    (context, doc))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    input_pin = LEGACY_PAIRS if args.baseline else PAIRS
    inputs, totals = [], Counter()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        path = Path(tmp) / "schema.json"
        for forms, proc in functions(args.binary, baseline=args.baseline):
            if proc.get("parameterLayout", {}).get("variadic"):
                continue
            for call in calls(proc):
                inputs.append((forms[1], call))
                totals[compare(args, db, path, forms, proc, call)] += 1
        boundaries(args, path)
    print("SQL targets", len(inputs), dict(sorted(totals.items())), digest(encoded(inputs)))
    require(len(inputs) == len(set(inputs)) and digest(encoded(inputs)) == input_pin, "changed SELECT targets")
    require(len({f for f, _ in inputs}) == 74 and totals == EXPECTED, totals)


if __name__ == "__main__":
    main()
