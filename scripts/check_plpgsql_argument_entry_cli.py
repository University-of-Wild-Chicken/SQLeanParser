#!/usr/bin/env python3
"""Check PL/pgSQL calls with a separately installed domain, composite or scalar type."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_plpgsql_argument_invocation_cli as calls
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_signature_entry_cli import missing, stock, stored_body
from check_polymorphic_obligations_cli import typed
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance


# Ordered pairs and original typed reports for sixteen upstream declarations
# and three variants. The three myinteq definitions have a separate signature gate.
PAIRS = "8fca0fff8d160035dbc335670c6d74111c489a8e9a385e56ec8c85894383ed7a"
CALLERS = "6fab46e564ccf5818b078b8a370f19bc2341c10303d04aea1de132999baf6c26"
CREATION = "9913a8850845adf28c614ac0cd7cf0e2cf3ce69b10ad73546d72b0890f9516d5"
EXPLICIT = "370fe6eb682cc6cc7c5d2013dc8f3523569ce0ff79adc036f1cd9aaea9c0be47"


def kind(facts):
    return "domain" if "domain" in facts else "composite" if "fields" in facts else "scalar"


def descriptor(db, facts, fields=None):
    name = facts.get("domain") or facts["type"]
    expected = {"domain": "d", "composite": "c", "scalar": "e" if facts.get("rule") == "enum" else "b"}
    typ, = db.execute("""
        SELECT t.oid, a.oid, t.typrelid, t.typtype, t.typbasetype, t.typisdefined, t.typnotnull,
               t.typdefault, t.typtypmod, EXISTS (SELECT FROM pg_constraint WHERE contypid=t.oid),
               a.typname, a.typelem, a.typcategory, a.typisdefined,
               to_regtype(%s)::oid, to_regtype(%s)::oid, current_schemas(true)
          FROM pg_type t JOIN pg_type a ON a.oid=t.typarray AND a.typnamespace=t.typnamespace
         WHERE t.typnamespace='public'::regnamespace AND t.typname=%s
        """, (name, name + "[]", name)).fetchall()
    oid, array, relation, category = typ[:4]
    base = facts.get("binding", {}).get("baseOid", 0)
    require(oid != array and min(oid, array) > 0 and (relation != 0) == bool(fields)
            and typ[3:] == (expected[kind(facts)], base, True, False, None, -1, False,
                            "_" + name, oid, "A", True, oid, array, ["pg_catalog", "public"]), (name, typ))
    result = dict(schema="public", name=name, typeOid=oid, arrayOid=array, category=category,
                  baseTypeOid=base, searchPath=typ[-1])
    if fields:
        attrs = db.execute("""
            SELECT a.attnum, a.attname, a.atttypid, a.atttypmod, a.attnotnull, a.attisdropped
              FROM pg_attribute a JOIN pg_class c ON c.oid=a.attrelid
             WHERE c.oid=%s AND c.reltype=%s AND c.relkind='c' AND c.relname=%s
               AND c.relnamespace='public'::regnamespace AND a.attnum>0 ORDER BY a.attnum
            """, (relation, oid, name)).fetchall()
        require(sorted(fields) == sorted(facts["fields"]) and attrs ==
                [(i, n, 23, -1, False, False) for i, n in enumerate(fields, 1)], (facts, attrs))
        result.update(relationOid=relation, attributes=[dict(number=i, name=n, typeOid=t)
                                                       for i, n, t, *_ in attrs])
    elif category == "e":
        labels = [x for x, in db.execute(
            "SELECT enumlabel FROM pg_enum WHERE enumtypid=%s ORDER BY enumsortorder", (oid,))]
        require(labels == ["x", "雪"], labels)
        result.update(labels=labels)
    elif category == "b":
        layout, = db.execute("""
            SELECT t.typlen, t.typbyval, t.typalign, t.typstorage, i.prosrc, o.prosrc
              FROM pg_type t JOIN pg_proc i ON i.oid=t.typinput JOIN pg_proc o ON o.oid=t.typoutput
             WHERE t.oid=%s AND i.proisstrict AND o.proisstrict
               AND i.prolang=o.prolang AND i.prolang=(SELECT oid FROM pg_language WHERE lanname='internal')
            """, (oid,)).fetchall()
        casts = db.execute("""
            SELECT castsource, casttarget, castcontext, castmethod FROM pg_cast
             WHERE (castsource=%s AND casttarget=23) OR (castsource=23 AND casttarget=%s)
             ORDER BY castsource
            """, (oid, oid)).fetchall()
        want = [(23, oid, "e", "b"), (oid, 23, "e", "b")] if facts["rule"] == "negate" else []
        require(layout == (4, True, "i", "p", "int4in", "int4out") and casts == want, (name, layout, casts))
        result.update(layout=layout, casts=casts)
    return result


def function(db, text, name, inputs, result, immutable=False):
    src = stored_body(text)
    proc, = db.execute("""
        SELECT p.oid, l.oid, l.lanvalidator, p.proargtypes::oid[], p.prorettype, p.proretset, p.proisstrict,
               p.prokind, p.provolatile, p.prosecdef, p.proconfig, p.prosrc
          FROM pg_proc p JOIN pg_language l ON p.prolang=l.oid
         WHERE p.pronamespace='public'::regnamespace AND p.proname=%s AND p.proowner=current_user::regrole
           AND l.lanname='plpgsql' AND l.lanvalidator='pg_catalog.plpgsql_validator(oid)'::regprocedure
        """, (name,)).fetchall()
    require(proc[3:] == (inputs, result, False, False, "f", "i" if immutable else "v", False, None, src),
            (text, proc))
    db.execute("SELECT pg_catalog.plpgsql_validator(%s::oid)", (proc[0],))
    return dict(function=name, functionOid=proc[0], languageOid=proc[1], validatorOid=proc[2],
                argumentOids=inputs, resultOid=result, storedBodySha256=digest(src.encode()),
                checkFunctionBodies=True, compiled=True)


def installation(db, text, fn, facts, fields=None):
    typ = descriptor(db, facts, fields)
    oid = typ["typeOid"]
    rule = facts.get("operation") or facts["rule"]
    inputs = {"array-equality": [oid, oid], "integer-local": [23], "array-local": [23, 23],
              "text-cast": [25], "overwrite-cell": [23, 23, 23], "accumulate": [oid, 23],
              "negate": [oid, oid]}.get(rule, [oid])
    result = {"array-equality": 16, "compare": 16, "negate": 16,
              "divide": 23, "narrow": 23, "enum": 25}.get(rule, oid)
    return dict(type=typ, **function(db, text, fn, inputs, result, rule in ("integer-local", "compare", "negate")))


# These are the only base-type declarations used. Never install the other
# objects from the broader supplied-catalog setup in these transactions.
BASE = {
    "identity": """
        CREATE TYPE int_custom;
        CREATE FUNCTION int_custom_in(cstring) RETURNS int_custom STRICT IMMUTABLE LANGUAGE internal AS 'int4in';
        CREATE FUNCTION int_custom_out(int_custom) RETURNS cstring STRICT IMMUTABLE LANGUAGE internal AS 'int4out';
        CREATE TYPE int_custom (input=int_custom_in, output=int_custom_out, like=int4);""",
    "negate": """
        CREATE TYPE myint;
        CREATE FUNCTION myintin(cstring) RETURNS myint STRICT IMMUTABLE LANGUAGE internal AS 'int4in';
        CREATE FUNCTION myintout(myint) RETURNS cstring STRICT IMMUTABLE LANGUAGE internal AS 'int4out';
        CREATE TYPE myint (input=myintin, output=myintout, like=int4);
        CREATE CAST (int4 AS myint) WITHOUT FUNCTION;
        CREATE CAST (myint AS int4) WITHOUT FUNCTION;""",
}


def scalar(db, text, fn, facts, helpers):
    rule = facts["rule"]
    db.execute(BASE[rule])
    if rule == "negate":
        # Without a helper, CREATE succeeds but the first invocation fails.
        with db.transaction(force_rollback=True):
            db.execute(text)
            absent = calls.observe(db, "SELECT myintne(%s::myint,%s::myint)", [None, None],
                                   dict(sqlstate="42883"))
        db.execute(helpers[155])
    db.execute(text)
    registered = installation(db, text, fn, facts)
    controls = []
    if rule == "negate":
        oid = registered["type"]["typeOid"]
        registered["helper"] = function(db, helpers[155], "myinteq", [oid, oid], 16, True)
        controls.append(dict(helperLine=None, **absent))
    trials = []
    for _, values, value in calls.scalars.observations(db, fn, rule):
        if rule == "identity":
            want, = values
        else:
            x, y = values
            want = False if x is y is None else None if None in values else x != y
        require(encoded(value) == encoded(want), (fn, values, value, want))
        trials.append(dict(arguments=values, sqlstate="00000", result=value))
    if rule == "negate":
        for line, values, expected in [(228, [None, None], True), (265, [None, 0], False)]:
            with db.transaction(force_rollback=True):
                db.execute(helpers[line])
                changed = calls.observe(db, "SELECT myintne(%s::int4::myint,%s::int4::myint)", values,
                                        dict(sqlstate="00000", result=expected))
                require(any(t["arguments"] == values and t["result"] is not expected for t in trials),
                        ("alternate helper did not change the call", line, values))
                controls.append(dict(helperLine=line, **changed))
    return [registered], trials, controls


def observe(db, text, fn, facts, helpers):
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL statement_timeout='2000ms'")
        initial = missing(db, text, facts.get("domain") or facts["type"])
        if facts.get("rule") in BASE:
            installed, trials, controls = scalar(db, text, fn, facts, helpers)
        else:
            if "domain" in facts:
                stream = calls.domain_calls(db, text, fn, facts)
            elif "fields" in facts:
                stream = calls.row_calls(db, text, fn, facts)
            else:
                stream = calls.scalar_calls(db, text, fn, facts, None, {})
            installed, trials, controls = [], [], []
            # The generators hold each installation open until the last call
            # on that field order. Inspect its catalog before the rollback.
            for trial in stream:
                columns = trial.get("columns")
                if not trials or columns != trials[-1].get("columns"):
                    installed.append(installation(db, text, fn, facts, columns))
                trials.append(trial)
    trials.extend(calls.constrained(db, text, fn, facts))
    for trial in trials:
        trial["admitted"] = calls.admitted(facts, trial)
        require(trial["admitted"] == (trial["sqlstate"] == "00000"), (text, facts, trial))
    require(len(installed) == (2 if len(facts.get("fields", [])) == 2 else 1)
            and any(x["admitted"] for x in trials), (fn, trials))
    stock(db)
    return dict(stockCreate=initial, installations=installed, calls=trials, controls=controls)


def compare(args, path, text, meta, facts):
    # The baseline is the previous default catalog. Both binaries must
    # continue to supply the full table-only argument judgment.
    explicit = argparse.Namespace(binary=args.binary, baseline=False)
    ast, supplied = calls.inspect(explicit, path, text, meta, facts)
    item = typed(args.binary, text)
    creation = dict(item["static"])
    body = creation.pop("bodyAssurance")
    require(ast == item["ast"] and creation["stage"] == "plpgsql-creation"
            and creation["status"] == "invalid" and creation["diagnostic"]["code"] == "postgresql.42704"
            and "argumentEntry" not in creation and "argumentEntry" not in supplied["bodyAssurance"],
            (text, creation))
    if args.baseline:
        caller = body
    else:
        from plpgsql_argument_context import argument_caller
        caller = argument_caller(body)
        require(encoded(caller) == encoded(body["invocationAssurance"]), (text, caller))
    require(caller["status"] == "unsupported" and caller["stage"] == "plpgsql-body"
            and caller["staticContract"]["kind"] in ("domain-entry", "input-binding")
            and caller["independentBody"] and "creationAssurance" not in caller, (text, caller))
    for tier, level, ok, bad, evidence in (
        ("contract", "declarative", "valid", "invalid", "declarative-derivation"),
        ("checked", "executable", "checked", "rejected", "checker-acceptance"),
    ):
        direct = assurance(args.binary, text, tier)
        fresh = direct.pop("creationAssurance")
        require(fresh == dict(creation, assurance=level, status=bad), (text, fresh))
        if args.baseline:
            require("argumentEntry" not in direct and "staticContract" not in direct, direct)
            previous = dict(direct, staticContract=caller["staticContract"])
        else:
            require(direct["status"] == ok and direct["stage"] == "plpgsql-body"
                    and direct["assurance"] == level and direct["evidence"] == evidence
                    and direct["externalConditions"] and "diagnostic" not in direct
                    and encoded(direct["argumentEntry"]) == encoded(facts)
                    and encoded(direct["independentBody"]) == encoded(caller["independentBody"])
                    and (tier != "contract" or encoded(direct) == encoded(body)), (text, facts, direct))
            previous = argument_caller(direct)
            require(encoded(previous) == encoded(direct["invocationAssurance"]), (text, previous))
        require(encoded(previous) == encoded(dict(caller, assurance=level)), ("changed stock obligation", text))
    return item["canonical"], body, caller, creation, supplied


def controls(binary, helpers):
    # These three original definitions remain on the integer-domain signature path.
    for pair in helpers.values():
        for text in pair:
            current = typed(binary, text)["static"]["bodyAssurance"]
            for body in (current, *(assurance(binary, text, tier) for tier in ("contract", "checked"))):
                require("signatureEntry" in body and "argumentEntry" not in body, (text, body))
    excluded = []
    for name in ("_reserved", "x" * 63):
        for template, target in zip(calls.ALT, ("weight", "hue", "measurement"), strict=True):
            text = template.replace(target, name)
            pair = [text, typed(binary, text)["canonical"]]
            for form in pair:
                initial = typed(binary, form)["static"]
                require(initial["diagnostic"]["code"] == "postgresql.42704", (form, initial))
                for doc in (initial["bodyAssurance"], *(assurance(binary, form, tier)
                                                       for tier in ("contract", "checked"))):
                    require(doc["status"] == "unsupported" and "argumentEntry" not in doc, (form, doc))
            excluded.append(pair)
    return excluded


def replay(args, db, path, pairs, helpers):
    records, callers, creations, explicit = [], [], [], []
    stock(db)
    for source, line, pair, fn, meta in pairs:
        facts = calls.expected(meta, fn, line)
        reports, observations = [], []
        for i, text in enumerate(pair):
            observed = observe(db, text, fn, facts, {k: h[i] for k, h in helpers.items()})
            for trial in observed["calls"]:
                if not trial["admitted"]:
                    calls.refutation(args, path, text, facts, trial)
            observations.append(observed)
            reports.append(compare(args, path, text, meta, facts))
        canonical, body, caller, creation, supplied = reports[0]
        require(encoded(reports[0]) == encoded(reports[1]) and canonical == pair[1], (source, line, "rendering"))
        for key in ("stockCreate", "calls", "controls"):
            require(encoded(observations[0][key]) == encoded(observations[1][key]), (source, line, key))
        records.append(dict(source=source, line=line, sqlSha256=digest(pair[0].encode()),
                            canonicalSha256=digest(pair[1].encode()), facts=facts,
                            sourceObservation=observations[0], canonicalObservation=observations[1],
                            bodyAssurance=body))
        callers.append(caller)
        creations.append(creation)
        explicit.append(supplied)
    require(digest(encoded(callers)) == CALLERS and digest(encoded(creations)) == CREATION,
            "changed prior invocation or registration")
    require(digest(encoded(explicit)) == EXPLICIT, "changed explicit argument judgments")
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    files = [args.binary, args.local_bin / "postgres"]
    hashes = [digest(p.read_bytes()) for p in files]
    programs = list(calls.programs(args.binary))
    helpers = {line: pair for src, line, pair, _, meta in programs if meta.get("rule") == "integer-equality"}
    pairs = [p for p in programs if p[-1].get("rule") != "integer-equality"]
    require(len(pairs) == 19 and helpers.keys() == {155, 228, 265}
            and digest(encoded(pairs)) == PAIRS, "changed argument entry declarations")
    with TemporaryDirectory() as folder, local_cluster(args.local_bin) as db:
        records = replay(args, db, Path(folder) / "schema.json", pairs, helpers)
    excluded = controls(args.binary, helpers)
    counts = Counter(kind(r["facts"]) for r in records[:16])
    outcomes = Counter(c["sqlstate"] for r in records for key in ("sourceObservation", "canonicalObservation")
                       for c in r[key]["calls"])
    require(counts == {"domain": 9, "composite": 4, "scalar": 3}, counts)
    require(outcomes == {"00000": 272, "22003": 24, "22012": 8, "23502": 2, "23514": 10}, outcomes)
    require([digest(p.read_bytes()) for p in files] == hashes, "changed server or parser binary")
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in files}, "report overwrites inputs")
        report = dict(binarySha256=hashes[0], postgresSha256=hashes[1], serverVersion=160015,
                      baseline=args.baseline, pairsSha256=PAIRS, priorCallersSha256=CALLERS,
                      creationSha256=CREATION, explicitSha256=EXPLICIT, counts=counts,
                      outcomes=outcomes, rows=records[:16], renamed=records[16:],
                      exclusions=helpers, excludedNames=excluded)
        args.report_json.write_bytes(encoded(report) + b"\n")
    print("PL/pgSQL argument entry", "baseline" if args.baseline else "candidate",
          "16 upstream pairs", dict(counts), "3 renamed pairs, calls on both spellings", dict(outcomes))


if __name__ == "__main__":
    main()
