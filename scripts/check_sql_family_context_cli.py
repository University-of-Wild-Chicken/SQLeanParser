#!/usr/bin/env python3
"""Check initial SQL family bodies, retaining registration and concrete caller boundaries."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import (
    COMMIT, REVIEWED, SCOPE, assurance, canonical_pin, check_body, command, definition, digest, encoded,
    first_failure, observe, population, supplied, vectors,
)
from check_sql_polymorphic_projection_cli import SUPPORTED_BODIES
from check_sql_source_bodies import typed_script
from sql_family_context import invocation

PIN = ROOT / "docs/corpus/typed-coverage-v0.37/sql-source-bodies.json"
# Both spellings, in source order, before lifting the initial body judgment.
# Covers the entire CREATE result, raw body check, family and conditional contract.
PRESERVED = "707797b4c95ca9fab43cb0f8ea7f0409c585abde8fe4d382c33bacf6b928c404"
# Only the printed unnest2 declaration's outputRoutine.source changed.
COMMA_PRESERVED = "a690f85916fbd178c7cef5f321662cc551a3e27fe62d2508e9923d9bf420d926"

NATIVE = "fb27b40720f167d0fa23966efdce53574690174f4eee364d50787f4f738eda74"


def partition(proc, family):
    """Rebuild both axes from argument OIDs and check the exhaustive, ordered split."""
    broad = vectors(proc, False)
    decisions = family["broadDecisions"]
    refused = decisions["refutations"]
    failures = [r["call"] for r in refused]
    accepted = [v for v in broad if v not in failures]
    members = vectors(proc, bool(refused))
    require(family["scope"] == SCOPE and family["domain"] == ("arithmetic" if refused else "broad")
            and family["broadVectors"] == broad and family["vectors"] == members
            and decisions["count"] == len(broad) and decisions["validCount"] == len(accepted)
            and decisions["accepted"] == accepted and failures == [v for v in broad if v in failures]
            and len({tuple(v["types"]) for v in broad}) == len(broad)
            and members and all(v in accepted for v in members), (proc["name"], decisions))
    return dict(schema="public", policy="partitioned" if refused else "uniform", domain="broad",
                count=len(broad), admitted=len(accepted), refused=len(refused))


def inspect_form(args, path, sql, item, index):
    """Compare the typed CREATE envelope, direct tiers and explicit empty schema."""
    creation = dict(item["static"])
    script = creation.pop("bodyAssurance")
    require(creation["status"] == "valid" and creation["stage"] == "sql-creation"
            and item["definitionBody"]["stage"] == "polymorphic-raw-body", sql)
    pending = script if args.baseline else script["invocationAssurance"]
    family = pending["polymorphicFamily"]
    context = partition(creation["outputRoutine"], family)
    require(pending["status"] == "unsupported" and pending["stage"] == "sql-body"
            and pending["diagnostic"]["code"] == "routine_polymorphic_invocation", sql)
    for tier in ("contract", "checked"):
        direct = assurance(args.binary, sql, tier)
        expected = creation if tier == "contract" else dict(
            creation, assurance="executable", evidence="checker-acceptance", status="checked", typePrecision="family")
        require(encoded(direct.pop("creationAssurance")) == encoded(expected), ("CREATE", sql, tier))
        compact = assurance(args.binary, sql, tier, path)
        if index is not None:
            check_body(compact, tier, SUPPORTED_BODIES[index])
        require(compact["status"] == expected["status"] and "familyContext" not in compact
                and "creationAssurance" not in compact, ("compact", sql, tier))
        invocation = dict(compact.pop("invocationAssurance"), stage="sql-body", polymorphicFamily=family)
        require(encoded(invocation) == encoded(dict(pending, assurance=expected["assurance"])),
                ("deferred caller changed", sql, tier))
        if args.baseline:
            # The old direct reply omitted the typed script's staticContract.
            invocation.pop("staticContract")
            require(encoded(direct) == encoded(invocation), ("baseline", sql, tier))
        else:
            if tier == "contract":
                require(encoded(direct) == encoded(script), ("script", sql))
            require(encoded(direct.pop("familyContext")) == encoded(context) and
                    encoded(direct.pop("invocationAssurance")) == encoded(invocation), ("initial", sql, tier))
            conditions = direct.pop("externalConditions")
            require(any("broadDecisions.accepted" in condition for condition in conditions)
                    and all(condition in conditions for condition in compact.pop("externalConditions")),
                    ("missing domain or entry conditions", sql))
            require(encoded(direct) == encoded(compact), ("symbolic body", sql, tier))
    return [creation, item["definitionBody"], family, pending["staticContract"]]


def spellings(binary, source, reference=None, *, baseline=False):
    first, = typed_script(binary, source)["statements"]
    canonical = first["canonical"]
    if reference:
        require(digest(canonical.encode()) == canonical_pin(reference, baseline=baseline),
                ("changed spelling", source))
    second, = typed_script(binary, canonical)["statements"]
    require(all(first[k] == second[k] for k in ("ast", "definitionBody", "canonical")), source)
    return (source, canonical), (first, second)


def probe(db, forms, proc, family):
    """Exercise a member per source and every broader outcome outside the smaller certificate."""
    decisions = family["broadDecisions"]
    calls = []
    for vector in family["broadVectors"]:
        if vector in family["vectors"][1:]:
            continue
        sql = command(proc, vector)
        native, printed = [observe(db, text, sql) for text in forms]
        require(native == printed, ("changed native result", sql, native, printed))
        if vector in decisions["accepted"]:
            kind = "member" if vector in family["vectors"] else "wider"
            require(native["sqlstate"] == "00000", (sql, native))
        else:
            reason, = [f for f in decisions["refutations"] if f["call"] == vector]
            kind = reason["cause"]
            require(native["sqlstate"] == reason["sqlstate"] and first_failure(native) == kind,
                    (sql, native, reason))
        calls.append(dict(sql=sql, kind=kind, native=native))
    return calls


def overrides(args, db, path):
    source = ("CREATE FUNCTION sqlean_context(anyarray) RETURNS SETOF record LANGUAGE sql "
              "AS 'SELECT i,$1[i] FROM generate_subscripts($1,1) g(i)';")
    forms, items = spellings(args.binary, source)
    path.write_text('{"tables":[]}')
    for sql, item in zip(forms, items, strict=True):
        inspect_form(args, path, sql, item, None)
    record = [dict(name=n, type="integer", nullable=True) for n in ("index", "value")]
    args_only = dict(tables=[], routineInvocationTypes=["integer[]"])
    cases = [
        (dict(tables=[dict(name="t", columns=[dict(name="a", type="int")])]),
         "unsupported", "routine_polymorphic_invocation", None, None),
        (dict(tables=[], routineRegistry=dict(searchPath=["public"], definitions=[])),
         "unsupported", "routine_polymorphic_invocation", None, None),
        (args_only, "unsupported", "routine_signature", "", "42601"),
        (dict(args_only, plpgsqlExpectedRecord=record[:1]), "invalid", "postgresql.42P13",
         " AS r(index int)", "42P13"),
        (dict(args_only, plpgsqlExpectedRecord=record), "valid", None, " AS r(index int,value int)", "00000"),
    ]
    for ctx, status, code, suffix, state in cases:
        path.write_text(json.dumps(ctx))
        for sql in forms:
            for tier in ("contract", "checked"):
                reply = assurance(args.binary, sql, tier, path)
                expected = status if tier == "contract" else {"valid": "checked", "invalid": "rejected"}.get(status, status)
                require(reply["status"] == expected and reply.get("diagnostic", {}).get("code") == code
                        and not {"familyContext", "invocationAssurance", "polymorphicFamily", "creationAssurance"} & reply.keys(),
                        ("explicit override", sql, ctx, reply))
            if suffix is not None:
                native = observe(db, sql, "SELECT * FROM public.sqlean_context(ARRAY[21,28])" + suffix)
                require(native["sqlstate"] == state and (state != "00000" or native["rows"] == [["1", "21"], ["2", "28"]]),
                        (ctx, native))
    return len(cases)


def stock_binding_control(args, db, sql, item, body):
    """These two bodies have finite stock bindings, with no symbolic program."""
    cases = [("integer", "4", "4"), ("bigint", "7", "7"), ("numeric", "11.25", "11.25"),
             ("boolean", "true", "t"), ("text", "'alpha'", "alpha"), ("json", "'{}'", "{}"),
             ("date", "'2024-02-29'", "2024-02-29")]
    calls = [dict(types=[ty], expectedRecord=None) for ty, _, _ in cases]
    analysis = dict(broadVectors=calls, broadDecisions=dict(count=len(calls), validCount=len(calls),
                                                           accepted=calls, refutations=[]))
    for reply, status, evidence in [
            (item["static"]["bodyAssurance"], "valid", "declarative-derivation"),
            (assurance(args.binary, sql, "contract"), "valid", "declarative-derivation"),
            (assurance(args.binary, sql, "checked"), "checked", "checker-acceptance")]:
        family = reply["polymorphicFamily"]
        require(reply["status"] == status and reply["evidence"] == evidence and reply["stage"] == "sql-body"
                and reply["controlBody"] == dict(rule="stock-bindings", analysis=analysis)
                and reply["priorDiagnostic"]["code"] == "routine_polymorphic_invocation"
                and "familyContext" not in reply and family["symbolicBody"] is None
                and family["domain"] == "broad" and family["scope"] == SCOPE
                and all(family[k] == v for k, v in analysis.items()), (sql, reply))
    for ty, literal, value in cases:
        actual = observe(db, sql, f"SELECT * FROM public.sqlean_context({literal}::{ty})")
        expected = None if body == "x WHERE false" else value
        require(actual == dict(sqlstate="00000", fields=[["sqlean_context", ty]], rows=[[expected]]),
                (sql, ty, actual))


def controls(args, db, path):
    # Different names and bodies prevent selecting the pinned statements by source.
    positives = [
        ("x anyelement", "anyelement", "x", ["uuid"], "NULL::uuid", "00000", None),
        ("x anycompatible,y anycompatible", "anycompatible", "y", ["integer", "bigint"],
         "4::int,42::bigint", "00000", "42"),
        ("x anyelement", "anyarray", "ARRAY[x]", ["text"], "'s'::text", "00000", "{s}"),
        ("anyarray,anyelement", "anyarray", "$1 || $2", ["integer[]", "integer"],
         "ARRAY[2],7", "00000", "{2,7}"),
        ("x anyelement", "anyelement", "x+x", ["interval"], "INTERVAL '2 days'", "00000", "4 days"),
        ("x anyelement", "anyelement", "x+x", ["time"], "TIME '01:00'", "42725", None),
        ("x anyelement", "anyelement", "x+x", ["boolean"], "true", "42883", None),
    ]
    for inputs, result, body, types, actual, state, value in positives:
        source = f"CREATE FUNCTION sqlean_context({inputs}) RETURNS {result} LANGUAGE sql AS 'SELECT {body}';"
        forms, items = spellings(args.binary, source)
        path.write_text('{"tables":[]}')
        for sql, item in zip(forms, items, strict=True):
            inspect_form(args, path, sql, item, None)
            native = observe(db, sql, f"SELECT * FROM public.sqlean_context({actual})")
            require(native["sqlstate"] == state and (state != "00000" or native["rows"] == [[value]]),
                    (source, native, state, value))
        bound = supplied(args.binary, forms, dict(types=types, expectedRecord=None), path)
        expected = ("valid", None) if state == "00000" else ("invalid", "postgresql." + state)
        require((bound["status"], bound["code"]) == expected, (source, types, bound))

    # Even an exhaustive positive type product alone supplies no symbolic body proof.
    boundaries = [
        ("anyelement", "x WHERE false", "00000"), ("anyelement", "coalesce(x,x)", "00000"),
        ("anyelement", "abs(x)", "00000"), ("anyelement", "x; SELECT x", "00000"),
        ("anyelement", "x FROM sqlean_missing", "42P01"), ("anyelement", "$2", "42P02"),
        ("anyarray", "x", "42P13"),
    ]
    for result, body, state in boundaries:
        source = f"CREATE FUNCTION sqlean_context(x anyelement) RETURNS {result} LANGUAGE sql AS 'SELECT {body}';"
        forms, items = spellings(args.binary, source)
        for sql, item in zip(forms, items, strict=True):
            require(item["static"]["status"] == "valid", sql)
            if not args.baseline and body in ("x WHERE false", "coalesce(x,x)"):
                stock_binding_control(args, db, sql, item, body)
                continue
            for reply in [item["static"]["bodyAssurance"], assurance(args.binary, sql, "contract"),
                          assurance(args.binary, sql, "checked")]:
                if state == "42P01" and not args.baseline:
                    require(reply["status"] in ("invalid", "rejected") and
                            reply["polymorphicEntry"]["relation"] == "sqlean_missing", (sql, reply))
                    reply = invocation(reply)
                require(reply["status"] == "unsupported" and "familyContext" not in reply and
                        reply["diagnostic"]["code"] == "routine_polymorphic_invocation", (sql, reply))
            native = observe(db, sql, "SELECT * FROM public.sqlean_context(4)")
            require(native["sqlstate"] == state, (source, native))
    return len(positives) + len(boundaries) + overrides(args, db, path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    inputs = (args.binary, args.local_bin / "postgres", PIN)
    hashes = [digest(p.read_bytes()) for p in inputs]
    pin = json.loads(PIN.read_text())
    selected = population(pin, "sql")
    require(pin["postgresCommit"] == COMMIT and
            digest(encoded([[r["sqlSha256"], r["canonicalSha256"]] for r in selected])) == REVIEWED,
            "changed source cohort")
    preserved, records = [], []
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        path = Path(tmp) / "schema.json"
        path.write_text('{"tables":[]}')
        for row in selected:
            index = pin["definitions"].index(row)
            forms, items = spellings(args.binary, definition(row), row, baseline=args.baseline)
            pair = [inspect_form(args, path, sql, item, index) for sql, item in zip(forms, items, strict=True)]
            require(pair[0][2:] == pair[1][2:], ("changed family", index))
            preserved.append(pair)
            proc, family = pair[0][0]["outputRoutine"], pair[0][2]
            records.append(dict(index=index, source=row["source"], line=row["line"],
                                context=partition(proc, family), calls=probe(db, forms, proc, family)))
        receipt = digest(encoded(preserved))
        require(receipt == (PRESERVED if args.baseline else COMMA_PRESERVED),
                ("changed CREATE, raw body, family or caller contract", receipt))
        extra = controls(args, db, path)
    totals = Counter(r["context"]["policy"] for r in records)
    totals.update(c["kind"] for r in records for c in r["calls"])
    require(totals == {"uniform": 68, "partitioned": 22, "member": 90, "wider": 20, "min": 8, "ordering": 2,
                       "equality": 1, "operator+": 43, "result-assignment": 3}, totals)
    require(digest(encoded(records)) == NATIVE, "changed native results or coverage")
    require([digest(p.read_bytes()) for p in inputs] == hashes, "changed replay inputs")
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in inputs}, "refusing to overwrite inputs")
        report = dict(parserSha256=hashes[0], postgresSha256=hashes[1], sourceReportSha256=hashes[2],
                      serverVersion=160015, postgresCommit=COMMIT, baseline=args.baseline, controls=extra,
                      preservedSha256=receipt, observationsSha256=NATIVE, counts=totals, occurrences=records)
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("Initial SQL families", "baseline unsupported" if args.baseline else "conditional bodies",
          dict(totals), f"{extra} separate controls")


if __name__ == "__main__":
    main()
