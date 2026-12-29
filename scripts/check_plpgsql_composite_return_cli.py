#!/usr/bin/env python3
"""Recheck PL/pgSQL registration and invocation under a supplied public composite."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg
from psycopg import sql

import check_plpgsql_row_invocation_cli as rows
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import fingerprint
from check_plpgsql_row_entry_cli import OTHER
from check_plpgsql_signature_entry_cli import stock, stored_body
from check_polymorphic_obligations_cli import typed
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance


# Eighteen upstream pairs in TARGETS order followed by both renamed controls.
PAIRS = "0e2a8edb7a2dbaa37c27ab48602da638032634ae3e35c76ac0a302640374401d"
CALLERS = "196c1b132c918ecb238ec18d64ac9dec6baf9ff58512c4c3391b7dbe7591c311"
EXPLICIT = "ec04cd9d7e299c3925bad21afba5aa52a794dd69b03a16f411ae69cf1cf9ea59"
TYPES = {"boolean": 16, "bigint": 20, "integer": 23, "text": 25, "varchar": 1043}


def install(db, text, spec, observed):
    """Check the actual descriptor, compiler and call in one rollback-only transaction."""
    env = spec["environment"]
    desc, = env["plpgsqlCompositeTypes"]
    name, fields = desc["name"], desc["columns"]
    args = env["routineInvocationArguments"]
    expected = [(i, c["name"], TYPES[c["type"]], -1, False, False)
                for i, c in enumerate(fields, 1)]
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL statement_timeout='1500ms'")
        cols = sql.SQL(", ").join(sql.SQL("{} {}").format(sql.Identifier(c["name"]), sql.SQL(c["type"]))
                                   for c in fields)
        db.execute(sql.SQL("CREATE TYPE public.{} AS ({})").format(sql.Identifier(name), cols))
        typ, = db.execute("""
            SELECT t.oid, a.oid, c.oid, t.typtype, t.typisdefined, c.relkind, c.relnatts,
                   a.typname, a.typelem, a.typisdefined, a.typcategory,
                   to_regtype(%s)::oid, to_regtype(%s)::oid, current_schemas(true)
              FROM pg_type t JOIN pg_class c ON c.oid=t.typrelid AND c.reltype=t.oid
                              AND t.typnamespace=c.relnamespace AND t.typname=c.relname
                   JOIN pg_type a ON t.typarray=a.oid AND a.typnamespace=t.typnamespace
             WHERE t.typnamespace='public'::regnamespace AND t.typname=%s
            """, (name, name + "[]", name)).fetchall()
        oid, array, relation = typ[:3]
        require(oid != array and min(typ[:3]) > 0 and typ[3:] == (
            "c", True, "c", len(fields), "_" + name, oid, True, "A", oid, array, ["pg_catalog", "public"]),
            (name, typ))
        attrs = db.execute("""
            SELECT attnum, attname, atttypid, atttypmod, attnotnull, attisdropped
            FROM pg_attribute WHERE attrelid=%s AND attnum>0 ORDER BY attnum
            """, (relation,)).fetchall()
        require(attrs == expected, (name, attrs, expected))
        require(db.execute(text, prepare=True).statusmessage == "CREATE FUNCTION", text)
        proc, = db.execute("""
            SELECT p.oid, l.oid, l.lanvalidator, p.proargtypes::oid[], p.prorettype, p.proretset,
                   p.prokind, p.provolatile, p.proisstrict, p.prosecdef, p.proconfig, p.prosrc
              FROM pg_proc p JOIN pg_language l ON l.oid=p.prolang
             WHERE p.pronamespace='public'::regnamespace AND p.proname=%s
               AND p.proowner=current_user::regrole AND l.lanname='plpgsql'
               AND l.lanvalidator='pg_catalog.plpgsql_validator(oid)'::regprocedure
            """, (spec["routine"],)).fetchall()
        source = stored_body(text)
        require(proc[3:] == ([23] * len(args), oid, spec["returnsSet"], "f", "v",
                             False, False, None, source), (text, proc))
        # Invoke the catalog validator explicitly, then call that same function.
        db.execute("SELECT pg_catalog.plpgsql_validator(%s::oid)", (proc[0],))
        call = sql.SQL("SELECT * FROM public.{}({})").format(
            sql.Identifier(spec["routine"]), sql.SQL(",").join(sql.SQL("%s::integer") for _ in args))
        try:
            actual = dict(sqlstate="00000", rows=db.execute(call, args or None).fetchall())
        except psycopg.Error as exc:
            actual = dict(sqlstate=exc.sqlstate)
        require(encoded(actual) == encoded(observed), (text, actual, observed))
        return dict(schema="public", type=name, typeOid=oid, arrayOid=array, relationOid=relation,
                    attributes=[dict(number=i, name=n, typeOid=t, typeMod=m, notNull=nn, dropped=d)
                                for i, n, t, m, nn, d in attrs],
                    searchPath=typ[-1], function=spec["routine"], functionOid=proc[0], languageOid=proc[1],
                    validatorOid=proc[2], argumentOids=proc[3], resultOid=proc[4], returnsSet=proc[5],
                    storedBodySha256=digest(source.encode()), checkFunctionBodies=True, compiled=True)


def renamed_record(db, pair, spec):
    desc, = spec["environment"]["plpgsqlCompositeTypes"]
    results = []
    for text in pair:
        fresh = rows.registration(db, text, desc["name"])
        primary = rows.native(db, text, spec)
        alternate = rows.native(db, text, spec, alternate=True)
        states = ("42809", "42702") if spec["relationRead"] else ("00000", "42804")
        require((primary["sqlstate"], alternate["sqlstate"]) == states, (text, primary, alternate))
        if not spec["relationRead"]:
            require(primary["rows"] == [[9, "λ"]], primary)
        results.append(dict(stockCreate=fresh, body=primary, alternate=alternate))
    require(results[0] == results[1], (pair, results))
    return dict(source="renamed", line=None, sqlSha256=digest(pair[0].encode()),
                canonicalSha256=digest(pair[1].encode()), fixture=spec,
                sourceObservation=results[0], canonicalObservation=results[1])


def native(args, originals, controls):
    with local_cluster(args.local_bin) as db:
        stock(db)
        records = [rows.replay(db, originals[k], k) for k in rows.TARGETS]
        require(digest(encoded(records)) == rows.NATIVE, "changed upstream registrations or calls")
        records.extend(renamed_record(db, pair, spec) for pair, spec in controls)
        pairs = [originals[k] for k in rows.TARGETS] + [pair for pair, _ in controls]
        for record, pair in zip(records, pairs, strict=True):
            for field, text in zip(("sourceObservation", "canonicalObservation"), pair, strict=True):
                observation = record[field]
                require(observation["stockCreate"] == "42704", (text, observation))
                observation["installation"] = install(db, text, record["fixture"], observation["body"])
                stock(db)
        return records


def compare(args, text, want, empty):
    model = typed(args.binary, text)["static"]
    creation = dict(model)
    body = creation.pop("bodyAssurance")
    pending = body if args.baseline else body["invocationAssurance"]
    proof = pending["staticContract"]
    desc, = want["environment"]["plpgsqlCompositeTypes"]
    require(pending["stage"] == "plpgsql-body" and pending["status"] == "unsupported"
            and pending["evidence"] == "none" and pending["diagnostic"]["code"] == "routine_plpgsql_arguments"
            and proof["kind"] == "row-entry" and proof["routine"] == want["routine"]
            and proof["returnsSet"] is want["returnsSet"]
            and proof["registration"] == dict(missingType=desc["name"], sqlstate="42704")
            and "compositeReturn" not in pending and "creationAssurance" not in pending, (text, pending))
    supplied = [typed(args.binary, text, empty)["static"]]
    for tier, ok, bad, evidence, level in (
        ("contract", "valid", "invalid", "declarative-derivation", "declarative"),
        ("checked", "checked", "rejected", "checker-acceptance", "executable"),
    ):
        direct = assurance(args.binary, text, tier)
        fresh = direct.pop("creationAssurance")
        require(fresh == dict(creation, status=bad, assurance=level)
                and fresh["stage"] == "plpgsql-creation" and fresh["diagnostic"]["code"] == "postgresql.42704"
                and fresh["evidence"] == "none" and "compositeReturn" not in fresh and "outputRoutine" not in fresh,
                (text, fresh))
        if args.baseline:
            require("staticContract" not in direct and dict(direct, staticContract=proof)
                    == dict(pending, assurance=level), (text, direct, pending))
        else:
            success = want["sqlstate"] == "00000"
            require(direct["stage"] == "plpgsql-body" and direct["assurance"] == level
                    and direct["status"] == (ok if success else bad) and direct["externalConditions"]
                    and direct["evidence"] == (evidence if success else "none")
                    and ("diagnostic" not in direct if success else
                         direct["diagnostic"]["code"] == "postgresql." + want["sqlstate"])
                    and encoded(direct["compositeReturn"]) == encoded(want)
                    and encoded(direct["invocationAssurance"]) == encoded(dict(pending, assurance=level))
                    and direct.get("independentBody") == pending.get("independentBody")
                    and (tier != "contract" or encoded(direct) == encoded(body)), (text, direct, want))
        explicit = assurance(args.binary, text, tier, empty)
        supplied.append(explicit)
        context = explicit["bodyContext"]
        require("compositeReturn" not in explicit and context["site"] == "row"
                and encoded(context["facts"]) == encoded(want), (text, explicit))
    return body, pending, supplied


def exclusions(args, originals):
    controls = [originals[k] for k in sorted(OTHER)]
    for k, old, new in [
        (("plpgsql.sql", 2876), "fipshash", "lower"),
        (("plpgsql.sql", 2876), "fipshash", "record_type"),
        (("rangefuncs.sql", 237), "rngfunc_rescan_seq2", "pg_class"),
        (("rangefuncs.sql", 237), "rngfunc_rescan_seq2", "rngfunc_rescan_t"),
    ]:
        pair = tuple(text.replace(old, new) for text in originals[k])
        require(all(old not in text and new in text for text in pair), (k, pair))
        controls.append(pair)
    for pair in controls:
        for text in pair:
            script = typed(args.binary, text)["static"]["bodyAssurance"]
            for doc in (script, *(assurance(args.binary, text, tier) for tier in ("contract", "checked"))):
                require("compositeReturn" not in doc, ("unexpected composite return", text, doc))
    return controls


def name_controls(binary, source):
    """A missing type alone cannot establish a fresh composite and its array."""
    controls = []
    for name, target in [("other_pair", "_pair"), ("other_pair", "pg_pair"),
                         ("other_pair", "x" * 63), ("other_pair", "other_pair"), ("_pair", "pair")]:
        text = source.replace("other_pair", name).replace("pair_result", target)
        pair = (text, typed(binary, text)["canonical"])
        for form in pair:
            initial = typed(binary, form)["static"]
            body = initial["bodyAssurance"]
            require(initial["diagnostic"]["code"] == "postgresql.42704"
                    and body["staticContract"]["registration"]["missingType"] == target, (form, initial))
            for doc in (body, *(assurance(binary, form, tier) for tier in ("contract", "checked"))):
                require(doc["status"] == "unsupported" and "compositeReturn" not in doc
                        and doc["diagnostic"]["code"] == "routine_plpgsql_arguments", (form, doc))
        controls.append(pair)
    return controls


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    files = [args.binary, args.local_bin / "postgres"]
    hashes = [digest(p.read_bytes()) for p in files]
    originals = rows.sources(args.binary)
    controls = rows.renamed(args.binary)
    pairs = [originals[k] for k in rows.TARGETS] + [pair for pair, _ in controls]
    require(len(rows.TARGETS) == 18 and len(controls) == 2 and fingerprint(controls) == rows.CONTROLS
            and digest(encoded(pairs)) == PAIRS, "unreviewed declarations")
    records = native(args, originals, controls)
    callers, explicit = [], []
    with TemporaryDirectory() as tmp:
        empty = Path(tmp) / "empty.json"
        empty.write_text('{"tables":[]}')
        for pair, record in zip(pairs, records, strict=True):
            facts = dict(record["fixture"], **record["sourceObservation"]["body"])
            first, second = [compare(args, text, facts, empty) for text in pair]
            require(encoded(first) == encoded(second), ("changed judgment on canonical rendering", pair))
            record["bodyAssurance"] = first[0]
            callers.append(first[1])
            explicit.append(first[2])
    require(digest(encoded(callers)) == CALLERS, "changed prior caller judgments")
    require(digest(encoded(explicit)) == EXPLICIT, "changed explicit table-only judgments")
    excluded = exclusions(args, originals)
    names = name_controls(args.binary, controls[0][0][0])
    require([digest(p.read_bytes()) for p in files] == hashes, "changed parser or server binary")
    counts = Counter(r["sourceObservation"]["body"]["sqlstate"] for r in records[:18])
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in files}, "report overwrites input")
        report = dict(binarySha256=hashes[0], postgresSha256=hashes[1], serverVersion=160015,
                      baseline=args.baseline, pairsSha256=PAIRS, priorCallersSha256=CALLERS,
                      explicitSha256=EXPLICIT, nativeSha256=rows.NATIVE, counts=counts,
                      rows=records[:18], renamed=records[18:], exclusions=excluded, excludedNames=names)
        args.report_json.write_bytes(encoded(report) + b"\n")
    print("PL/pgSQL composite return", "baseline" if args.baseline else "candidate",
          "18 upstream pairs", dict(counts), "2 renamed pairs,", len(excluded), "exclusions,",
          len(names), "name controls")


if __name__ == "__main__":
    main()
