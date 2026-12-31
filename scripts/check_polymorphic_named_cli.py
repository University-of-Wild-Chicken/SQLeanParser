#!/usr/bin/env python3
"""Replay named and mixed calls on pinned PostgreSQL 16.15 declarations."""
import argparse
from collections import Counter
from itertools import permutations
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_nulls_cli import declarations
from check_polymorphic_obligations_cli import typed
from check_postgresql_cli import sql_identifier
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance, observe, vectors


def target(proc):
    keyword = "CALL" if proc["kind"] == "p" else "SELECT"
    return keyword + " public." + sql_identifier(proc["name"])


def slots(proc):
    layout = proc.get("parameterLayout", {})
    names = proc.get("argumentNames", [None] * len(proc["args"]))
    modes = layout.get("modes", ["i"] * len(names))
    return [(name, mode) for name, mode in zip(names, modes, strict=True)
            if proc["kind"] == "p" or mode not in ("o", "t")]


def render(args):
    return ", ".join(text if name is None else sql_identifier(name) +
                     (" => " if i % 2 == 0 else " := ") + text
                     for i, (name, text) in enumerate(args))


def trials(proc):
    params = slots(proc)
    n = len(params)
    yield "missing => 1", None
    if not all(name for name, _ in params):
        return
    names = [name for name, _ in params]
    first = names[0]
    yield render([(first, "NULL"), (first, "NULL")]), None
    yield render([(first, "NULL"), (None, "NULL")]), None
    if n > 1:
        yield render([(None, "NULL"), (first, "NULL")]), None
        yield render([(name, "NULL") for name in names[1:]]), None
    seed = vectors(proc, False)[0]
    values = iter(seed["types"])
    typed_args = ["NULL" if mode == "o" else "NULL::" + next(values) for _, mode in params]
    require(next(values, None) is None, proc)
    for order in permutations(range(n)):
        for prefix in range(n):
            if order[:prefix] != tuple(range(prefix)):
                break
            args = [(None if j < prefix else names[k], typed_args[k]) for j, k in enumerate(order)]
            yield render(args), list(order)
    if n == 1 or proc["kind"] == "p":
        yield render([(name, "NULL") for name in names]), list(range(n))
    if proc["name"] == "dfunc":
        for t in ["integer", "bigint", "uuid", "bytea", "int4range", "text", "integer[]"]:
            value = "NULL::" + t
            for pairs, positions in [
                    ([("a", value)], [0]),
                    ([("flag", "false"), ("a", value)], [2, 0]),
                    ([(None, value), ("flag", "true")], [0, 2]),
                    ([("b", value), ("a", "NULL")], [1, 0]),
                    ([("a", value), ("b", "true")], [0, 1])]:
                yield render(pairs), positions
        yield "a => 1, flag := true", [0, 2]
        yield "a => 1, flag := false", [0, 2]
        yield "a => NULL", [0]
        yield "a => NULL, flag := true", [0, 2]
        yield "a => 1, flag := 1", [0, 2]
        yield '"A" => 1', None
        yield ", ".join(["NULL"] * 100 + ["a => NULL"]), None
    if proc["args"] == [5077, 5077]:
        for a, b in [("text", "varchar"), ("varchar", "text"), ("integer", "bigint"), ("bigint", "integer")]:
            yield render([(names[1], "NULL::" + a), (names[0], "NULL::" + b)]), [1, 0]
    if proc["name"] == "ptest6a":
        yield "b => NULL::text, a => 1", [1, 0]
        yield "b => NULL::bigint, a => NULL", [1, 0]
    if proc["name"] == "ptest6b":
        yield "c => NULL, b => NULL, a => NULL::integer[]", [2, 1, 0]
        yield "c => NULL::integer[], a => NULL, b => NULL", [2, 0, 1]
        yield "c => NULL::integer, a => NULL, b => NULL", [2, 0, 1]


def compare(args, path, db, proc, forms, call, positions):
    path.write_text(json.dumps(dict(tables=[], routineNamedCall=call)))
    docs = [assurance(args.binary, sql, "contract", path) for sql in forms]
    if args.baseline:
        require(all(d["status"] == "unsupported" and "namedCall" not in d for d in docs), (call, docs))
        return "deferred"
    a, b = [observe(db, sql, call) for sql in forms]
    require(a == b, (call, a, b))
    code = a["sqlstate"]
    detail = docs[0].get("namedCall")
    for sql, doc in zip(forms, docs, strict=True):
        exe = assurance(args.binary, sql, "checked", path)
        require(detail is not None and doc.get("namedCall") == exe.get("namedCall") == detail,
                (call, sql, doc, exe, a))
        if code == "00000":
            require(doc["status"] == "valid" and exe["status"] == "checked" and
                    doc["evidence"] == "declarative-derivation" and exe["evidence"] == "checker-acceptance",
                    (call, sql, doc, exe, a))
        else:
            require(doc["status"] == "invalid" and exe["status"] == "rejected" and
                    doc["diagnostic"] == exe["diagnostic"] and doc["diagnostic"]["code"] == "postgresql." + code,
                    (call, sql, doc, exe, a))
        if proc["name"] in ("dfunc", "rwagg_finalfunc"):
            script = typed(args.binary, sql, path)["static"]
            body = script.get("bodyAssurance", script)
            require(body.get("namedCall") == detail and body["status"] == doc["status"], (call, doc, script))
    if positions is not None:
        missing = sorted(set(range(len(slots(proc)))) - set(positions))
        require(detail["positions"] == positions and detail["defaults"] == missing, (call, detail, positions))
    if detail["stage"] == "bound":
        ts = detail["inputTypes"]
        require(len(ts) == len(detail["nullInputs"]) == len(proc["args"]), detail)
        if proc["args"] == [5077, 5077] and code == "00000":
            expected = {"integer": "integer[]", "bigint": "bigint[]", "text": "text[]",
                        "varchar": "character varying[]"}[ts[0]]
            require(ts[0] == ts[1] and a["fields"][0][1] == expected, (call, ts, a))
        if proc["name"] == "dfunc" and "a => 1, flag" in call and code == "00000":
            require(detail["nullInputs"] == [False, True, False] and
                    a["rows"] == [["1" if call.endswith("true)") else None]], (call, detail, a))
        if proc["strict"]:
            require(docs[0].get("routineBodySkipped") and a["rows"] == [[None]], (call, docs, a))
    else:
        require(detail["sqlstate"] == code and "inputTypes" not in detail, (call, detail))
    return code


def boundaries(args, path, forms):
    call = "SELECT public.dfunc(a=>1)"
    # Omitting all names is now an ordinary positional target. Its two
    # omitted inputs bind in declaration order to the stored defaults.
    path.write_text(json.dumps(dict(tables=[], routineNamedCall="SELECT public.dfunc(1)")))
    for form in forms:
        for tier, status in [("contract", "valid"), ("checked", "checked")]:
            doc = assurance(args.binary, form, tier, path)
            require(doc["status"] == status and doc["namedCall"]["defaults"] == [1, 2] and
                    doc["namedCall"]["nullInputs"] == [False, True, False] and
                    doc["selectedCall"]["type"] == "integer", (form, doc))
    bad = [
        dict(routineNamedCall=expr) for expr in
        (None, ["integer"], "SELECT public.other(a=>1)", "SELECT other.dfunc(a=>1)",
         "SELECT public.dfunc(a=>x)", "SELECT public.dfunc(a=>'opaque')",
         "SELECT public.dfunc(a=>NULL::custom)", "SELECT public.dfunc(a=>NULL::numeric(12,4))",
         "SELECT public.dfunc(a=>1) FROM t", call + "; SELECT 1", "CALL public.dfunc(a=>1)")
    ]
    bad.extend([dict(routineNamedCall=call, routineInvocationTypes=["integer"]),
                dict(routineNamedCall=call, routinePositionalTypes=["integer"]),
                dict(routineNamedCall=call, unrelated=True)])
    for fields in bad:
        path.write_text(json.dumps(dict(tables=[], **fields)))
        for sql in forms:
            for tier in ("contract", "checked"):
                result = assurance(args.binary, sql, tier, path)
                require(result["status"] == "unsupported" and "namedCall" not in result, (fields, result))


def additional(args, path, db):
    # A missing stored argument participates in generic consistency only
    # after candidate selection. An explicit conflicting argument instead
    # excludes the candidate. Exercise an OUT before a default as well.
    totals = Counter()
    for signature, calls in [
        ("(a anyelement, b anyelement='q'::text) RETURNS anyelement",
         [("a=>1", [0], "42804"), ("a=>NULL", [0], "00000"),
          ("a=>1,b=>NULL::text", [0, 1], "42883")]),
        ("(a anyelement, OUT b anyelement, c anyelement default NULL)",
         [("a=>1", [0], "00000"), ("c=>1,a=>NULL", [1, 0], "00000"),
          ("a=>1,b=>NULL", None, "42883")]),
        ("(a anyelement, VARIADIC b anyarray) RETURNS anyelement",
         [("a=>1,b=>NULL::integer[]", None, "42883"), ("1,b=>NULL::integer[]", None, "42883")]),
    ]:
        source = "CREATE FUNCTION g" + signature + " LANGUAGE sql AS 'SELECT $1'"
        item = typed(args.binary, source)
        proc = item["static"]["outputRoutine"]
        forms = (source, item["canonical"])
        for text, slots, expected in calls:
            state = compare(args, path, db, proc, forms, "SELECT public.g(" + text + ")", slots)
            require(state == expected, (source, text, state))
            totals[state] += 1
    require(totals == {"42804": 1, "42883": 4, "00000": 3}, totals)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    totals = Counter()
    rows = {"sql": [], "plpgsql": []}
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        path = Path(tmp) / "schema.json"
        for lang, proc, forms in declarations(args.binary, baseline=args.baseline):
            if proc["name"] == "dfunc" and proc.get("argumentNames") and not args.baseline:
                boundaries(args, path, forms)
            seen = set()
            for inputs, positions in trials(proc):
                call = target(proc) + "(" + inputs + ")"
                if call not in seen:
                    seen.add(call)
                    rows[lang].append((forms[0], call))
                    state = compare(args, path, db, proc, forms, call, positions)
                    totals[lang, state] += 1
        if not args.baseline:
            additional(args, path, db)
    for lang, expected in [("sql", "0a0048ffe7a741a7180796d1421484f4f24ad61b503ab610df87069619bab076"),
                           ("plpgsql", "77efb235475bf557f9fded78b0d2a201a34b364b575f54de3f6a5a066da10732")]:
        require(hashlib.sha256(json.dumps(rows[lang]).encode()).hexdigest() == expected, lang)
    if args.baseline:
        require(totals == {("sql", "deferred"): 452, ("plpgsql", "deferred"): 142}, totals)
    else:
        require(totals == {("sql", "00000"): 202, ("sql", "42883"): 143, ("sql", "42601"): 80,
                           ("sql", "42804"): 25, ("sql", "42704"): 1, ("sql", "54023"): 1,
                           ("plpgsql", "00000"): 73, ("plpgsql", "42883"): 30,
                           ("plpgsql", "42601"): 30, ("plpgsql", "42804"): 9}, totals)
    print("Named calls", totals)


if __name__ == "__main__":
    main()
