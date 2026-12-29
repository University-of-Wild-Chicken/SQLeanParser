#!/usr/bin/env python3
"""Replay standalone registration and anonymous utility judgments in private PG 16.15."""
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import check_initial_external_registration_cli as external
import check_initial_pl_utilities_cli as utilities
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_initial_extension_routines_cli import OUTSIDE
from check_initial_routine_options_cli import assurance
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

# Reviewed input ordinals in the existing controls. The digest covers both
# spellings before sending any declaration to the private cluster.
EXTERNAL = (0, 1, 3, 4, 10, 13, 14, 15, 16, 18, 20, 21, 23, 24, 25, 26, 27, 28, 30, 31, 32, 35, 36, 37, 38)
LINKS = [("58P01", "missing-library"), ("42704", "missing-input"),
         ("42883", "missing-export"), ("42883", "missing-internal"),
         ("00000", "catalog-shell"), ("00000", "catalog-shell")]
PAIRS = "cb0cbf3ae3af68333e9ec6e184cac610992bbb07e69bbb534ff773279cd7802d"


def cases():
    for i in EXTERNAL:
        state, mode, sql = external.CASES[i]
        yield sql, state, "array-shell" if mode == "shell" else "registration", mode
    for i, (sql, state, named) in enumerate(utilities.CASES):
        if i not in (3, 20):
            yield sql, state, "pl-validator" if named else "first-utility", None
    for src, (state, rule) in zip(OUTSIDE, LINKS, strict=True):
        yield src.removesuffix(";"), state, rule, None


def premises(db, bins):
    external.passive_files(bins / "psql")
    external.catalog(db)
    utilities.first_errors(db)
    lib = bins.resolve().parent / "lib"
    require(not any((lib / ("unlisted_module" + suffix)).exists() for suffix in ("", ".so")),
            "the negative path observation no longer holds")
    fuzzy = lib / "fuzzystrmatch.so"
    exports = subprocess.check_output(["readelf", "-W", "--dyn-syms", fuzzy], text=True, timeout=20)
    names = {fields[7] for line in exports.splitlines() if len(fields := line.split()) == 8
             and fields[3:6] == ["FUNC", "GLOBAL", "DEFAULT"] and fields[6] != "UND"}
    require({"dmetaphone", "pg_finfo_dmetaphone"} <= names and "unlisted_symbol" not in exports, fuzzy)
    require(b"unlisted_symbol" not in (bins / "postgres").read_bytes(), "internal name present in binary")
    require(db.execute("""
       SELECT to_regtype('unlisted_arg') IS NULL AND to_regtype('pg_catalog.new_shell') IS NULL
          AND EXISTS (SELECT FROM pg_proc WHERE prolang=12 AND prosrc='booltext')
          AND NOT EXISTS (SELECT FROM pg_proc WHERE prolang=12 AND prosrc='unlisted_symbol')
          AND has_schema_privilege('pg_catalog','CREATE')
          AND current_setting('shared_preload_libraries')=''
          AND current_setting('session_preload_libraries')=''
          AND current_setting('local_preload_libraries')=''
       """).fetchone() == (True,), "unexpected initial catalog or loader state")
    return dict(fuzzystrmatchSha256=digest(fuzzy), missingModule=True, missingInput=True,
                absentInternal=True, absentModuleExport=True,
                dependencyExports="assumed by the conditional contract")


def catalog_shell(db, static):
    # No extension is loaded. Use a known INTERNAL link solely to allocate
    # the shell. Never invoke a declaration with an unverified ABI.
    row = static["outputRoutine"]
    internal = row["language"] == 12
    typ = "boolean" if internal else "text"
    require(row["language"] in (12, 13) and row["args"] == ([16] if internal else [25])
            and row["source"] == ("booltext" if internal else "dmetaphone")
            and row["binary"] == (None if internal else "$libdir/fuzzystrmatch"), row)
    with db.transaction(force_rollback=True):
        db.execute("CREATE FUNCTION public.alias_items(" + typ +
                   ") RETURNS pg_catalog.new_shell AS 'booltext' LANGUAGE internal")
        (seen,), = db.execute(external.PROC_ROW + " WHERE n.nspname='public'").fetchall()
        binding = db.execute("""
          SELECT t.typnamespace::regnamespace::text, t.typname, t.typisdefined, t.typarray, t.typelem
          FROM pg_type t WHERE t.oid=%s AND t.xmin::text=pg_current_xact_id()::text
          """, (seen["result"],)).fetchone()
        require(binding == ("pg_catalog", "new_shell", False, 0, 0) and seen["result"] >= 16384, binding)
        seen["result"] = dict(schema="pg_catalog", name="new_shell", defined=False, allocation="fresh-shell")
        if not internal:
            seen.update(language=13, binary="$libdir/fuzzystrmatch", source="dmetaphone")
        require(seen == row and seen["result"] == static["standaloneRoutine"]["shell"], (seen, row))
    require(db.execute("SELECT to_regtype('pg_catalog.new_shell') IS NULL").fetchone() == (True,),
            "shell escaped rollback")


def observe(db, text, case, static):
    import psycopg
    _, state, rule, mode = case
    if mode:
        external.probe(db, text, mode, state, static)
        return "passive-link" if mode in ("absent-library", "absent-export") else "registration-surrogate"
    if rule == "catalog-shell":
        catalog_shell(db, static)
        return "internal-shell-surrogate"
    if rule.startswith("missing-"):
        # Neither an unobserved link nor its definition reaches the server.
        return "catalog-and-package"
    require(rule in ("first-utility", "pl-validator"), case)
    observed = "00000"
    try:
        with db.transaction(force_rollback=True):
            db.execute("SET LOCAL statement_timeout='1500ms'")
            db.execute(text)
            if rule == "pl-validator":
                (seen,), = db.execute(external.PROC_ROW + " WHERE n.nspname='public'").fetchall()
                require(seen == static["outputRoutine"], (text, seen, static))
            if rule == "first-utility":
                installed = db.execute("SELECT proname FROM pg_proc WHERE pronamespace='public'::regnamespace").fetchall()
                expect = [] if static["catalogUnchanged"] else [("p_outer" if "PROCEDURE" in text else "nested_adder",)]
                require(installed == expect, (text, installed))
    except psycopg.Error as err:
        observed = err.sqlstate
    require(observed == state, (text, state, observed))
    return "first-utility" if rule == "first-utility" else "registration"


def verify(binary, path, doc, text, case):
    _, state, rule, _ = case
    script = dict(doc["static"])
    body = script.pop("bodyAssurance", None)
    inline = script.pop("inlineCompilation", None)
    require((body is not None) == (rule == "pl-validator") and
            (inline is not None) == (rule == "first-utility"), (text, script))
    if inline:
        require(inline["status"] == "valid", inline)
    specialized = path is not None or rule.startswith("missing-") or rule == "catalog-shell"
    require(("standaloneRoutine" in script) == specialized, (text, script))
    good = state == "00000"
    for tier in ("contract", "checked"):
        accepted, rejected = ("valid", "invalid") if tier == "contract" else ("checked", "rejected")
        direct = assurance(binary, text, tier, path)
        if body is not None:
            result = direct.pop("creationAssurance")
            require(direct["stage"] == "plpgsql-body" and (tier != "contract" or direct == body), (text, direct))
        else:
            result = direct
        require(result["status"] == (accepted if good else rejected) and result["externalConditions"]
                and (tier != "contract" or result == script), (text, script, result))
        if good and not inline:
            require(result["outputRoutine"] == script["outputRoutine"], result)
        if not good:
            require(result["diagnostic"]["code"] == "postgresql." + state and "outputRoutine" not in result, result)
        if specialized:
            facts = result["standaloneRoutine"]
            reason = (facts["operation"] if inline else "plpgsql.creation_catalog" if body else "language_routine.catalog")
            require(facts["rule"] == rule and facts == script["standaloneRoutine"]
                    and result["priorDiagnostic"]["code"] == reason, result)
            if rule.startswith("missing-"):
                require(facts["loaderReached"] == (rule in ("missing-library", "missing-export")), facts)
    return script


def check(args, tmp):
    path = tmp / "schema.json"
    inputs = list(cases())
    texts = [c[0] for c in inputs]
    source = typed(args.binary, path, texts, None)
    rendered = [item["canonical"] for item in source]
    pairs = list(zip(texts, rendered, strict=True))
    require(len(pairs) == 52 and fingerprint(pairs) == PAIRS, "unreviewed standalone declaration")
    batches = [source, typed(args.binary, path, rendered, None),
               typed(args.binary, path, texts, {"tables": []}),
               typed(args.binary, path, rendered, {"tables": []})]
    records = []
    with local_cluster(args.local_bin) as db:
        facts = premises(db, args.local_bin)
        for i, (pair, case) in enumerate(zip(pairs, inputs, strict=True)):
            sql, out = pair
            docs = [batch[i] for batch in batches]
            require(all(external.shape(doc) == external.shape(docs[0]) and doc["canonical"] == out for doc in docs),
                    ("changed AST or rendering", pair))
            observations = []
            for j, text in enumerate(pair):
                fresh = verify(args.binary, None, docs[j], text, case)
                compact = verify(args.binary, path, docs[j+2], text, case)
                require(fresh["status"] == compact["status"]
                        and fresh.get("outputRoutine") == compact.get("outputRoutine"), (fresh, compact))
                observations.append(observe(db, text, case, compact))
            require(observations[0] == observations[1], pair)
            records.append(dict(sqlSha256=sha(sql), canonicalSha256=sha(out),
                                conditionalSqlstate=case[1], evidence=observations[0],
                                facts=compact["standaloneRoutine"], stage=compact["stage"],
                                priorDiagnostic=compact["priorDiagnostic"]["code"]))
        external.catalog(db)
    richer = typed(args.binary, path, texts, {"tables": [], "rawModeVariables": ["custom"]})
    require(all("standaloneRoutine" not in d["static"] for d in richer), "replaced a supplied environment")
    return facts, records


def main():
    args = arguments()
    files = [Path(__file__), args.binary, args.local_bin / "postgres"]
    hashes = [digest(f) for f in files]
    with TemporaryDirectory() as tmp:
        premises_checked, records = check(args, Path(tmp))
    require([digest(f) for f in files] == hashes, "changed input")
    counts = Counter(r["facts"]["rule"] for r in records)
    result = dict(serverVersion=160015, pairsSha256=PAIRS, driverSha256=hashes[0], binarySha256=hashes[1],
                  postgresSha256=hashes[2], premises=premises_checked, counts=counts, records=records)
    if args.report_json:
        require(args.report_json.resolve() not in {f.resolve() for f in files}, "report overwrites input")
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print("Verified 31 language declarations, 12 PL/pgSQL registrations and 9 anonymous utility pairs "
          "on PostgreSQL 16.15. No declared routine was invoked.")


if __name__ == "__main__":
    main()
