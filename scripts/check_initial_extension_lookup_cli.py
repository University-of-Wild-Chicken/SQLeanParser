#!/usr/bin/env python3
"""Replay compact catalog lookups for independent PostgreSQL 16.15 commands.

Only the pinned utility commands run in rollback transactions. The existing
extension SQL driver checks SQL bodies with controlled bindings and PL/pgSQL
entry conditions with read-only probes. Never execute a DO block here.
"""
from collections import Counter
import csv
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_postgresql_extension_statements import inventory
from check_assurance_cli import ROOT
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments, native
from check_initial_routine_options_cli import assurance
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

INDEX = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-27-views/extensions.tsv"
BASE = "8810ea887b75f9fdd9e74bc4d86fefa25f0b811633f9a581a075903bcfbfc87e"
PAIRS = "b5eb1563282f665ee97bfdda74c7328b90724ee70375c0e9801ce30993def898"
PRIOR = "e8131d21df4946c2a263a5fd0957cd3d18c7c549b2e9d51a3196eac881423bbe"
# Both pg_file_rename wrappers now resolve NULL::pg_catalog.text before
# reaching the absent three-argument overload. The archived index predates this.
RENAME = {("adminpack--1.0.sql", 3), ("adminpack--1.1--2.0.sql", 5)}
UTILITY = {"conversionDDL", "dropRoutine", "searchDefinition", "extendedPrivileges", "foreignDDL", "objectOwner"}
ISSUES = {"conversion.catalog", "call_environment", "create_text_search.catalog", "extended_privilege.catalog",
          "foreign.catalog", "object_owner.catalog", "routine_signature", "function_signature",
          "cast_type", "plpgsql_local_type"}


def selection(bins):
    require(digest(INDEX) == BASE, "previous extension audit changed")
    with INDEX.open() as f:
        old = list(csv.DictReader(f, delimiter="\t"))
    for prior, row in zip(old, inventory(bins)[1], strict=True):
        require(prior["sqlSha256"] == sha(row["sql"]) and prior["source"] == row["source"]
                and int(prior["ordinal"]) == row["ordinal"], row)
        if prior["explicitReason"] in ISSUES:
            yield prior, row


def decision(doc, text):
    result = dict(doc["static"])
    if "doBlock" in doc["ast"]:
        inline = dict(result["inlineCompilation"])
        body = inline.pop("source")
        require(body and (body in text or "'" + body.replace("'", "''") + "'" in text)
                and inline == {"stage": "plpgsql-inline-compilation", "status": "valid"}, inline)
        result["inlineCompilation"] = inline
    return result


def check(args, tmp):
    path = tmp / "empty.json"
    old, rows = zip(*selection(args.local_bin))
    texts = [r["sql"] for r in rows]
    source = typed(args.binary, path, texts, None)
    printed = [r["canonical"] for r in source]
    cohort = [(r["source"], r["ordinal"], r["sql"], c) for r, c in zip(rows, printed, strict=True)]
    require(len(rows) == 82 and fingerprint(cohort) == PAIRS, "extension lookup pairs changed")
    compact = {"tables": []}
    views = [source, typed(args.binary, path, printed, None), typed(args.binary, path, texts, compact),
             typed(args.binary, path, printed, compact)]
    prior = []
    records = []
    with local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015 and db.autocommit, "expected isolated PostgreSQL 16.15")
        for i, (name, ordinal, sql, out) in enumerate(cohort):
            docs = [batch[i] for batch in views]
            kind, = source[i]["ast"]
            require(all(d["ast"] == source[i]["ast"] and d["canonical"] == out for d in docs), (name, ordinal))
            default, rendered, supplied, again = (decision(d, text)
                for d, text in zip(docs, (sql, out, sql, out), strict=True))
            require(default == rendered and supplied == again, (name, ordinal, "changed under rendering"))
            expected = old[i]["explicitReason"]
            if (name, ordinal) in RENAME:
                require(expected == "cast_type" and supplied["diagnostic"]["code"] == "postgresql.42883"
                        and supplied["requiredSqlBindings"] == [dict(schema="pg_catalog", name="pg_file_rename",
                            args=[25, 25, 25], result=16, columns=[], setResult=False)], (name, ordinal, supplied))
                expected = "function_signature"
            require(supplied["status"] in ("valid", "invalid") and supplied.get("externalConditions")
                    and supplied["priorDiagnostic"]["code"] == expected, (name, ordinal, supplied))
            prior.append((supplied["priorDiagnostic"], supplied.get("staticContract")))
            for key in ("status", "diagnostic", "externalConditions", "extensionEntry", "independentBody",
                        "requiredSqlBindings", "outputInitialChange", "catalogUnchanged", "stage"):
                require(default.get(key) == supplied.get(key), (name, ordinal, key))
            state = default.get("diagnostic", {}).get("code", "postgresql.00000").removeprefix("postgresql.")
            if kind in UTILITY:
                require(native(db, sql) == native(db, out) == state, (name, ordinal, state))
            elif kind == "doBlock":
                require(supplied["extensionEntry"] and supplied["independentBody"], (name, ordinal))
                if name == "hstore--1.1--1.2.sql":
                    entry = supplied["extensionEntry"]
                    require(state == "42704" and entry["found"] is False and entry["loaderReached"] is False
                            and entry["missingType"] == "hstore", entry)
            else:
                require(kind == "routine" and (state == "42704" or
                        (state == "42883" and supplied.get("requiredSqlBindings"))), (name, ordinal, supplied))
            for text in (sql, out):
                for tier, status in (("contract", supplied["status"]),
                                     ("checked", "checked" if state == "00000" else "rejected")):
                    reply = assurance(args.binary, text, tier, path)
                    require(reply["status"] == status and all(reply.get(k) == supplied.get(k) for k in
                            ("diagnostic", "priorDiagnostic", "staticContract", "extensionEntry",
                             "requiredSqlBindings", "externalConditions")), (name, ordinal, reply))
            records.append(dict(source=name, ordinal=ordinal, sqlSha256=sha(sql), canonicalSha256=sha(out),
                                kind=kind, sqlstate=state, native=kind in UTILITY, prior=old[i]["explicitReason"]))
    require(fingerprint(prior) == PRIOR, ("lost compact diagnostic or contract", fingerprint(prior)))
    require(sum(r["native"] for r in records) == 26, "wrong utility count")
    # A populated session never receives a blank-catalog specialization.
    for doc in typed(args.binary, path, texts, {"tables": [], "rawModeVariables": ["custom"]}):
        require("priorDiagnostic" not in doc["static"], doc)
    return records


def main():
    args = arguments()
    with TemporaryDirectory() as tmp:
        records = check(args, Path(tmp))
    result = dict(inputs=len(records), serverVersion=160015, pairsSha256=PAIRS, driverSha256=digest(Path(__file__)),
                  binarySha256=digest(args.binary), postgresSha256=digest(args.local_bin / "postgres"),
                  counts=Counter(r["sqlstate"] for r in records), records=records)
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print("Verified 82 compact lookups, including 26 isolated utility pairs and 56 body pairs.")


if __name__ == "__main__":
    main()
