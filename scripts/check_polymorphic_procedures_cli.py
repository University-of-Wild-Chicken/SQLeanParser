#!/usr/bin/env python3
"""Replay ordinary positional SQL procedure calls on PostgreSQL 16.15."""
import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_obligations_cli import BASE, typed
from check_polymorphic_source_calls import digest, encoded, population
from check_polymorphic_targets_cli import format_name
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import REVIEWED, assurance, definition, observe

SYNTHETIC = [
    ("p_common(a anycompatible, INOUT b anycompatible, OUT c anycompatiblearray)", "SELECT $1,ARRAY[$2]"),
    ("p_interleaved(OUT first anyelement, value integer, INOUT second anyelement)", "SELECT $2,$2"),
    ("p_defaults(a anyelement, OUT b anyelement,c anyelement DEFAULT NULL)", "SELECT $1"),
    ("p_text(a anyelement, OUT b anyelement,c anyelement DEFAULT 'q'::text)", "SELECT $1"),
    ("p_both(INOUT a anyelement, INOUT b anycompatible)", "SELECT $1,$2"),
    ("p_array(a anyarray, OUT b anyelement)", "SELECT $1[1]"),
    ("p_range(INOUT a anyrange, OUT b anyelement)", "SELECT $1,lower($1)"),
    ("p_nonarray(INOUT a anynonarray)", "SELECT $1"),
    ("p_packed(VARIADIC a anyarray)", "SELECT $1"),
    ("p_mixed(INOUT a anyelement, VARIADIC b anyarray)", "SELECT $1"),
    ("p_compatible(a anycompatible, VARIADIC b anycompatiblearray)", "SELECT $2"),
    ("p_bool(INOUT a anyelement, flag boolean DEFAULT TRUE)", "SELECT $1")
]

TYPES = ["smallint", "integer", "bigint", "numeric", "boolean", "text", "varchar",
         "json", "jsonb", "uuid", "bytea", "date", "timestamp", "timestamptz",
         "int4range", "int8range", "numrange", "daterange", "tsrange", "tstzrange",
         "int4multirange", "int8multirange", "nummultirange", "datemultirange",
         "tsmultirange", "tstzmultirange"]
VALUES = ["NULL", "1", "3000000000", "2.125", "true", "'abc'::text",
          "ARRAY[1,NULL]", "ARRAY[ARRAY[1],ARRAY[2]]", "int4range(2,4)",
          "numrange(2.05,3.12)", "int8multirange(int8range(2,4))"]
SLIM = ["NULL", "1", "2::bigint", "'t'::text", "TRUE", "ARRAY[2]"]


def declarations(binary):
    rows = population(json.loads(BASE.read_bytes()), "sql")
    require(digest(encoded([[r["sqlSha256"], r["canonicalSha256"]] for r in rows])) == REVIEWED,
            "upstream declaration population changed")
    for row in rows:
        source = definition(row)
        if not source.startswith("CREATE PROCEDURE"):
            continue
        item = typed(binary, source)
        form = item["canonical"]
        require(digest(form.encode()) == row["canonicalSha256"], source)
        require(typed(binary, form)["ast"] == item["ast"], source)
        yield (source, form), item["static"]["outputRoutine"]
    for signature, body in SYNTHETIC:
        source = f"CREATE PROCEDURE {signature} LANGUAGE SQL AS $${body}$$"
        item = typed(binary, source)
        form = item["canonical"]
        require(typed(binary, form)["ast"] == item["ast"], source)
        yield (source, form), item["static"]["outputRoutine"]


def trials(proc):
    n = proc["name"]
    size = len(proc["argumentNames"])
    for k in range(size + 2):
        yield ["NULL"] * k
    if n == "ptest6":
        yield ["1"] * 101
        for t in TYPES:
            yield ["1", "NULL::" + t]
        yield from product(["NULL", "3::smallint", "1", "3::bigint", "true"], VALUES)
    if n in ("ptest6a", "ptest6c"):
        for t in TYPES + [t + "[]" for t in TYPES]:
            for mask in [1, 2, 3]:
                yield ["NULL::" + t if mask & (1 << i) else "NULL" for i in range(2)]
        yield from product(VALUES, SLIM)
        yield ["'actual'", "'ignored'::text"]
        yield ["'actual'::text", "'ignored'"]
    if n == "ptest6b":
        for t in TYPES:
            for mask in range(1, 8):
                yield ["NULL::" + t + ("[]" if i == 2 else "") if mask & (1 << i) else "NULL"
                       for i in range(3)]
        yield from product(VALUES, SLIM, ["NULL", "ARRAY[1]", "1"])
    if n == "p_common":
        yield from product(SLIM, SLIM, ["NULL", "ARRAY[1]", "ARRAY[2::bigint]"])
        yield ["'a'", "'b'", "NULL"]
    if n == "p_interleaved":
        yield from product(SLIM, ["2", "false"], SLIM)
        yield ["'ignored'", "2", "'actual'::text"]
    if n in ("p_defaults", "p_text"):
        yield from product(SLIM, ["NULL", "1", "'c'::text"])
        yield from product(SLIM, ["NULL"], SLIM)
        yield ["'actual'", "'ignored'::text"]
    if n in ("p_both", "p_array", "p_range"):
        yield from product(VALUES, SLIM)
    if n == "p_nonarray":
        for v in VALUES:
            yield [v]
    if n in ("p_packed", "p_mixed", "p_compatible"):
        for seq in product(SLIM, SLIM):
            yield seq
        for value in VALUES:
            yield [value]
            yield ["VARIADIC " + value]
            yield [value, "VARIADIC NULL"]
            yield ["NULL", "VARIADIC " + value]
        yield ["1", "VARIADIC ARRAY[2,3]"]
        yield ["1", "VARIADIC ARRAY[2::bigint]"]
        yield ["NULL", "VARIADIC NULL::text[]"]
        yield ["TRUE", "TRUE", "TRUE"]
        yield ["1", "2::bigint", "3.1"]
        yield ["'a'::text", "'b'", "'c'"]
    if n == "p_bool":
        for v in VALUES:
            yield [v]
        yield from product(SLIM, ["true", "1", "NULL"])


def calls(proc):
    n = proc["name"]
    return {f"CALL public.{n}(" + ", ".join(args) + ")": args for args in trials(proc)}


PAIRS = "5da1b2dd5c2df76843d7372c45d92f7af0562467621c6e1622b35f30808bbdb4"
OBSERVATIONS = "594a09332aabd5c5f312606a32598e92a3b5da14638d6a0106617ccece8a5e39"
EXPECTED = {"00000": 744, "42704": 24, "42804": 40, "42883": 783, "42P13": 149, "54023": 1}


def validate(proc, call, actuals, obs, doc):
    detail = doc["namedCall"]
    row = doc.get("procedureCall")
    state = obs["sqlstate"]
    require(detail["supplied"] == len(actuals), (call, detail))
    if detail["stage"] != "bound":
        require(detail["sqlstate"] == state and row is None and "inputTypes" not in detail, (call, doc))
        return
    # pg_proc stores separate arrays of input OIDs and all argument modes.
    # Check the two projections independently, preserving declaration indices.
    names = proc["argumentNames"]
    modes = proc.get("parameterLayout", {}).get("modes", ["i"] * len(names))
    inputs = [i for i, m in enumerate(modes) if m != "o"]
    outputs = [i for i, m in enumerate(modes) if m in ("b", "o")]
    nulls = [arg.removeprefix("VARIADIC ").startswith("NULL") for arg in actuals]
    if modes[-1] == "v" and not actuals[-1].startswith("VARIADIC "):
        fixed = len(names) - 1
        require(detail["variadic"] == "expanded" and detail["variadicElements"] == len(actuals) - fixed,
                (call, detail))
        nulls = nulls[:fixed] + [False]
    else:
        require(detail["positions"] == list(range(len(actuals))) and
                detail["defaults"] == list(range(len(actuals), len(names))), (call, detail))
        if modes[-1] == "v":
            require(detail["variadic"] == "explicit", (call, detail))
        if len(nulls) < len(names):
            require(proc["name"] in ("p_defaults", "p_text", "p_bool"), call)
            nulls.append(proc["name"] == "p_defaults")
    ts = row["slotTypes"]
    require(len(ts) == len(names) and row["slotNulls"] == nulls and row["bodyPositions"] == inputs and
            row["resultPositions"] == outputs and detail["inputTypes"] == [ts[i] for i in inputs] and
            detail["nullInputs"] == [nulls[i] for i in inputs] and
            row["fields"] == [dict(name=names[i], type=ts[i]) for i in outputs], (call, doc))
    if state == "00000":
        require(obs["fields"] == [[names[i], format_name(ts[i])] for i in outputs], (call, row, obs))
        if proc["name"] == "ptest6a" and nulls[0]:
            require(obs["rows"] == [[None, None]], (call, obs))
        if proc["name"] == "ptest6b" and nulls[0]:
            require(obs["rows"] == [[None, "{NULL}"]], (call, obs))
    else:
        require(state == "42P13" and proc["name"] == "ptest6c", (call, doc, obs))


def compare(args, db, path, forms, proc, call, actuals):
    obs, second = [observe(db, form, call) for form in forms]
    require(obs == second, (forms, call, obs, second))
    path.write_text(json.dumps(dict(tables=[], routineNamedCall=call)))
    docs = [assurance(args.binary, form, tier, path) for form in forms for tier in ("contract", "checked")]
    summary = [obs["sqlstate"], obs.get("fields"), obs.get("rows")]
    if args.baseline:
        require(all(d["status"] == "unsupported" and "namedCall" not in d and
                    "procedureCall" not in d for d in docs), (call, docs))
        return summary
    doc = docs[0]
    ok = obs["sqlstate"] == "00000"
    expected = ["valid", "checked"] if ok else ["invalid", "rejected"]
    require([d["status"] for d in docs] == expected * 2 and all(
        d["namedCall"] == doc["namedCall"] and d.get("procedureCall") == doc.get("procedureCall") and
        d["externalConditions"] and "selectedCall" not in d and "declaredRange" not in d and
        "routineBodySkipped" not in d for d in docs), (forms, call, obs, docs))
    if ok:
        require([d["evidence"] for d in docs] == ["declarative-derivation", "checker-acceptance"] * 2,
                (call, docs))
    else:
        require(doc["diagnostic"]["code"] == "postgresql." + obs["sqlstate"] and
                all(d["diagnostic"] == doc["diagnostic"] for d in docs), (call, obs, docs))
    validate(proc, call, actuals, obs, doc)
    return summary


def guards(args, path):
    source = "CREATE PROCEDURE p(INOUT a anyelement, OUT b anyelement) LANGUAGE SQL AS 'SELECT $1,$1'"
    bad = [dict(routineNamedCall=sql) for sql in (
        "CALL p(1,NULL)", "CALL other.p(1,NULL)", "CALL public.q(1,NULL)", "CALL public.p(a,NULL)",
        "SELECT public.p(1,NULL)", "CALL public.p(1,NULL); SELECT 1", "CALL public.p(1,VARIADIC NULL)",
        "CALL public.p('bad',1)", "CALL public.p(1,'bad')", "CALL public.p(1,NULL::custom)",
        "CALL public.p(1, NULL::numeric(12,4))", "CALL public.p(1,ARRAY[1,'bad'])")]
    call = "CALL public.p(1,NULL)"
    bad.extend([dict(routineNamedCall=call, routineInvocationTypes=["integer"]),
                dict(routineNamedCall=call, unrelated=True)])
    for context in bad:
        path.write_text(json.dumps(dict(tables=[], **context)))
        for tier in ("contract", "checked"):
            d = assurance(args.binary, source, tier, path)
            require(d["status"] == "unsupported" and "namedCall" not in d and "procedureCall" not in d,
                    (context, d))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    pairs, results = [], []
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        path = Path(tmp) / "schema.json"
        for forms, proc in declarations(args.binary):
            require(proc["kind"] == "p" and proc["schema"] == "public", proc)
            seen = set()
            for call, actuals in calls(proc).items():
                pairs.append([*forms, call])
                obs = compare(args, db, path, forms, proc, call, actuals)
                results.append(obs)
                if obs[0] in seen:
                    continue
                seen.add(obs[0])
                # Ensure the typed script path exposes the same invocation
                # evidence. Round-trip each distinct outcome per declaration.
                item = typed(args.binary, call)
                require(typed(args.binary, item["canonical"])["ast"] == item["ast"], call)
                for form in forms:
                    st = typed(args.binary, form, path)["static"]
                    body = st.get("bodyAssurance", st)
                    doc = assurance(args.binary, form, "contract", path)
                    for key in ("status", "namedCall", "procedureCall"):
                        require(body.get(key) == doc.get(key), (form, call, key, body, doc))
        guards(args, path)
    totals = Counter(s for s, _, _ in results)
    require(digest(encoded(pairs)) == PAIRS and len(pairs) == len(set(map(tuple, pairs))), "changed CALL inputs")
    require(digest(encoded(results)) == OBSERVATIONS and totals == EXPECTED, (totals, digest(encoded(results))))
    print("SQL procedure calls", len(pairs), dict(sorted(totals.items())), PAIRS)


if __name__ == "__main__":
    main()
