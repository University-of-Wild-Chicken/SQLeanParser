#!/usr/bin/env python3
"""Replay exact PL/pgSQL declarations on stock and supplied integer-domain catalogs."""
import argparse
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_initial_signature_obligations_cli import COMPARE, PAIRS, controls
from check_polymorphic_obligations_cli import typed
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance


# Ordered script invocation judgments from the prior binary. This binds
# the full staticContract, independentBody and the original diagnostic.
CALLERS = "534ad671d242f625b5d2c82e92466ba84c72c6f60b23a1a6fe71e8eaf62922b5"


def expected(case):
    _, _, domain, both, fallback = case
    array = both is None
    values = [None] if array else ([None, False, True] if fallback is None else [False, True])
    return dict(schema="public", domain=domain, baseTypeOid=23,
                searchPath=["public", "pg_catalog"] if array else ["pg_catalog", "public"],
                installation="supplied-domain", compiled=True, sqlstate="00000", values=values,
                rule="return-null" if array else "integer-equality",
                result="domain[]" if array else "boolean")


def name_controls(binary):
    """The projection must be able to name its array without truncation or ambiguity."""
    excluded = []
    for name in ("_reserved", "pg_probe", "x" * 63):
        source = COMPARE.replace("myint, myint", f"{name}, {name}")
        pair = [source, typed(binary, source)["canonical"]]
        for sql in pair:
            initial = typed(binary, sql)["static"]
            body = initial["bodyAssurance"]
            require(initial["diagnostic"]["code"] == "postgresql.42704"
                    and body["staticContract"]["missingType"]["name"] == name, (name, initial))
            for doc in (body, *(assurance(binary, sql, tier) for tier in ("contract", "checked"))):
                require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "routine_signature"
                        and "signatureEntry" not in doc, ("unexpected domain projection", sql, doc))
        excluded.append(pair)
    return excluded


def check_form(args, text, script, case, empty):
    _, name, domain, both, fallback = case
    creation = dict(script)
    body = creation.pop("bodyAssurance")
    entry = expected(case)
    for tier, ok, bad, evidence in (("contract", "valid", "invalid", "declarative-derivation"),
                                    ("checked", "checked", "rejected", "checker-acceptance")):
        answer = assurance(args.binary, text, tier)
        registration = answer.pop("creationAssurance")
        require(registration["status"] == bad and registration["stage"] == "plpgsql-creation"
                and registration["diagnostic"]["code"] == "postgresql.42704"
                and "outputRoutine" not in registration and "signatureEntry" not in registration,
                (text, tier, registration))
        if tier == "contract":
            require(registration == creation, (name, creation, registration))
        if args.baseline:
            require("signatureEntry" not in body and "signatureEntry" not in answer
                    and "staticContract" not in answer, (name, answer))
            pending = dict(answer, staticContract=body["staticContract"])
            if tier == "contract":
                require(pending == body, (name, body, pending))
        else:
            require(answer["stage"] == "plpgsql-body" and answer["status"] == ok
                    and answer["evidence"] == evidence and answer["externalConditions"]
                    and "diagnostic" not in answer and "outputRoutine" not in answer
                    and encoded(answer["signatureEntry"]) == encoded(entry), (text, entry, answer))
            if tier == "contract":
                require(answer == body, (name, body, answer))
            pending = answer["invocationAssurance"]
            require(pending["independentBody"] == answer["independentBody"]
                    and pending["staticContract"] == body["invocationAssurance"]["staticContract"],
                    (name, pending))
        proof = pending["staticContract"]
        require(pending["status"] == "unsupported" and pending["stage"] == "plpgsql-body"
                and pending["evidence"] == "none" and pending["diagnostic"]["code"] == "routine_signature"
                and "creationAssurance" not in pending and "signatureEntry" not in pending
                and proof["registration"] == dict(status="invalid", sqlstate="42704")
                and proof["missingType"]["name"] == domain and proof["invocation"] == "unresolved"
                and proof["conditionalResult"]["rule"] == entry["rule"], (name, pending))
        if both is not None:
            result = proof["conditionalResult"]
            require(result["bothNull"] is both and result["singleNullReplacement"] == fallback, result)
        explicit = assurance(args.binary, text, tier, empty)
        require("signatureEntry" not in explicit and "signatureEntry" not in explicit["creationAssurance"],
                ("supplied tables inherited the domain", text, explicit))
    require("signatureEntry" not in typed(args.binary, text, empty)["static"]["bodyAssurance"], text)
    return body


def stock(db):
    require(db.execute("""
        SELECT current_schemas(true)='{pg_catalog,public}'::name[]
          AND current_setting('check_function_bodies')='on'
          AND NOT EXISTS(TABLE pg_event_trigger)
          AND NOT EXISTS(SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace)
          AND NOT EXISTS(SELECT FROM pg_type WHERE typnamespace='public'::regnamespace)
          AND (SELECT typarray=0 AND typname='void' FROM pg_type WHERE oid=2278)
          AND (SELECT lanpltrusted AND lanvalidator='pg_catalog.plpgsql_validator(oid)'::regprocedure
               FROM pg_language WHERE lanname='plpgsql')
        """).fetchone() == (True,), "unexpected initial catalog or leaked DDL")


def missing(db, text, domain):
    import psycopg
    try:
        with db.transaction():
            db.execute(text)
    except psycopg.Error as exc:
        require(exc.sqlstate == "42704" and domain in exc.diag.message_primary,
                (text, exc.sqlstate, exc.diag.message_primary))
        return dict(sqlstate=exc.sqlstate, message=exc.diag.message_primary)
    raise AssertionError(("expected a missing type at registration", text))


def stored_body(text):
    # Only the two string spellings in the digest-bound declaration pairs.
    match = re.search(r"\bAS\s+(?:\$\$(.*?)\$\$|'((?:[^']|'')*)')", text, re.I | re.S)
    require(match, text)
    return match[1] if match[1] is not None else match[2].replace("''", "'")


def native(db, text, case):
    from psycopg import sql
    _, name, domain, both, fallback = case
    array = both is None
    entry = expected(case)
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL statement_timeout='1500ms'")
        initial = missing(db, text, domain)
        ident = sql.Identifier(domain)
        db.execute(sql.SQL("CREATE DOMAIN public.{} AS integer").format(ident))
        row, = db.execute("""
            SELECT d.oid, a.oid, d.typbasetype, d.typtype, d.typisdefined, a.typelem,
                   d.typnotnull, d.typdefault, EXISTS(SELECT FROM pg_constraint WHERE contypid=d.oid)
            FROM pg_type d JOIN pg_type a ON a.oid=d.typarray AND a.typnamespace=d.typnamespace
            WHERE d.typnamespace='public'::regnamespace AND d.typname=%s
            """, (domain,)).fetchall()
        oid, arr = row[:2]
        require(oid != arr and min(oid, arr) > 0 and row[2:] == (23, "d", True, oid, False, None, False),
                ("domain and array", domain, row))
        if array:
            # pg_catalog.void shadows public.void on the initial path. The
            # backend never falls through to the domain's array in this case.
            require(db.execute("SELECT 'void'::regtype::oid").fetchone() == (2278,), domain)
            require(missing(db, text, domain) == initial, ("void array path", text))
            db.execute("SET LOCAL search_path=public,pg_catalog")
        require(db.execute("SELECT current_schemas(true),to_regtype(%s)::oid", (domain,)).fetchone()
                == (entry["searchPath"], oid), (domain, entry))
        db.execute(text)
        proc, = db.execute("""
            SELECT p.oid,p.proargtypes::text,p.prorettype,p.prosrc,p.prokind,p.provolatile,
                   p.proisstrict,p.proretset,p.prosecdef,p.proconfig,l.oid,l.lanvalidator
            FROM pg_proc p JOIN pg_language l ON l.oid=p.prolang
            WHERE p.pronamespace='public'::regnamespace AND p.proname=%s
              AND p.proowner=current_user::regrole AND l.lanname='plpgsql'
            """, (name,)).fetchall()
        src = stored_body(text)
        require(proc[1:10] == ("" if array else f"{oid} {oid}", arr if array else 16, src,
                               "f", "v" if array else "i", False, False, False, None), (text, proc))
        function = sql.Identifier("public", name)
        if array:
            statement = sql.SQL("SELECT {f}() IS NULL,pg_typeof({f}())::oid").format(f=function)
            require(db.execute(statement).fetchall() == [(True, arr)], (name, arr))
            values = [None]
        else:
            statement = sql.SQL("""
                SELECT {f}(x::public.{t},y::public.{t}) FROM (VALUES
                  (1,NULL::integer,NULL::integer),(2,2,2),(3,1,2),(4,NULL,0),(5,7,NULL),
                  (6,(-2147483647-1),2147483647)) v(i,x,y) ORDER BY i
                """).format(f=function, t=ident)
            values = [v for v, in db.execute(statement).fetchall()]
            want = [both, True, False, None if fallback is None else fallback == 0,
                    None if fallback is None else fallback == 7, False]
            require(encoded(values) == encoded(want), (name, values, want))
        require(set(values) == set(entry["values"]), (name, values, entry))
        return dict(initial=initial, defaultPathStillMissing=array, searchPath=entry["searchPath"],
                    domain=domain, domainOid=oid, arrayOid=arr, baseTypeOid=row[2], function=name,
                    functionOid=proc[0], arguments=list(map(int, proc[1].split())), resultOid=proc[2],
                    storedBodySha256=digest(src.encode()), languageOid=proc[10], validatorOid=proc[11],
                    checkFunctionBodies=True, sqlstate="00000", values=values)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    files = [args.binary, args.local_bin / "postgres"]
    hashes = [digest(p.read_bytes()) for p in files]
    cases, excluded = controls()
    excluded_names = name_controls(args.binary)
    pairs = [(q, typed(args.binary, q)["canonical"]) for q, *_ in cases]
    require(digest(encoded(pairs)) == PAIRS and len(pairs) == 8, "unreviewed declarations")
    observations, callers = [], []
    with TemporaryDirectory() as folder, local_cluster(args.local_bin) as db:
        empty = Path(folder) / "empty.json"
        empty.write_text('{"tables":[]}')
        stock(db)
        for pair, case in zip(pairs, cases, strict=True):
            items = [typed(args.binary, text) for text in pair]
            require(items[0]["ast"] == items[1]["ast"] and all(i["canonical"] == pair[1] for i in items), pair)
            bodies, results = [], []
            for text, item in zip(pair, items, strict=True):
                bodies.append(check_form(args, text, item["static"], case, empty))
                results.append(native(db, text, case))
                stock(db)
            require(bodies[0] == bodies[1] and results[0]["initial"] == results[1]["initial"]
                    and results[0]["values"] == results[1]["values"], pair)
            observations.append(dict(source=results[0], canonical=results[1], body=bodies[0]))
            callers.append(bodies[0] if args.baseline else bodies[0]["invocationAssurance"])
        require(digest(encoded(callers)) == CALLERS, "changed prior signature obligations")
        for text in excluded:
            item = typed(args.binary, text)
            for form in (text, item["canonical"]):
                for doc in [typed(args.binary, form)["static"]["bodyAssurance"],
                            *(assurance(args.binary, form, tier) for tier in ("contract", "checked"))]:
                    require("signatureEntry" not in doc, ("unrelated declaration", form, doc))
    require([digest(p.read_bytes()) for p in files] == hashes, "changed parser or server binary")
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in files}, "report overwrites input")
        report = dict(binarySha256=hashes[0], postgresSha256=hashes[1], serverVersion=160015,
                      baseline=args.baseline, pairsSha256=PAIRS, priorCallersSha256=CALLERS,
                      pairs=pairs, observations=observations,
                      excluded=excluded, excludedSha256=digest(encoded(excluded)), excludedNames=excluded_names)
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("PL/pgSQL signature entry", "baseline" if args.baseline else "candidate",
          len(pairs), "pairs,", len(excluded), "exclusions,", len(excluded_names), "name controls, all DDL rolled back")


if __name__ == "__main__":
    main()
