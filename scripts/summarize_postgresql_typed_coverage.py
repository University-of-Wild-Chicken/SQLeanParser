#!/usr/bin/env python3
"""Summarize completed PostgreSQL 16 replays after checking their shared inputs."""
import argparse
import csv
import io
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

from sql_family_context import unbound
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_pair_boundary import validate_report as validate_pair_boundary
from check_fresh_static_replay import validate_report as validate_fresh_replay
import check_sql_additional_invocations_cli as additional
import check_sql_extended_invocations_cli as extended
import check_plpgsql_delayed_compilation_cli as delayed
import check_sql_polymorphic_families_cli as families
import check_plpgsql_catalog_bodies_cli as catalog_bodies
import check_initial_relation_audit_cli as bindings
import check_initial_pl_stock_relations_cli as stock
from check_polymorphic_source_calls import comparison as compare_polymorphic_calls, cohort_member
from check_initial_pl_bodies_cli import (argument_entries, check_replay as check_initial_bodies,
                                         composite_entries, signature_entries)
from check_initial_pl_inline_cli import check_replay as check_inline_failures
from plpgsql_composite_context import same
from plpgsql_installed_context import installed_entries
from check_postgresql_static_progress import population, validate as validate_progress
from check_vendored_guc_contracts import (COHORT as SETTINGS_COHORT, CONTROLS as SETTINGS_CONTROLS,
                                          ROLES, baseline as compare_settings, initial_cohort,
                                          COMPACT_COUNTS, compact_progress, named_action, session_action, supplied_comparison, targets)


def select(report, *fields):
    return {key: report[key] for key in fields}


def check_decisions(rows, replay, stage, total):
    """Recount decisions from source locations and check both forms against the native observations."""
    inline = stage == "compileInline"
    key = "inlineCompilation" if inline else "creationContracts"
    counts = Counter()
    states = Counter()
    require(len(rows) == len({(r["source"], r["line"]) for r in rows}) == total,
            f"missing or duplicate {key} source")
    for row in rows:
        outcomes = row[key]
        require(set(outcomes) == {"source", "canonical"}, "missing comparison spelling")
        if stage is None:
            state, canonical = row["nativeCreateSqlstate"], row["nativeCanonicalCreateSqlstate"]
        else:
            observation = row["nativeDefinition"]
            require(observation["stage"] == stage, "wrong compiler stage")
            state, canonical = observation["sourceSqlstate"], observation["canonicalSqlstate"]
        require(state == canonical, "changed definition SQLSTATE")
        states[state] += 1
        for form, result in outcomes.items():
            status = result["status"]
            require(status == ("valid" if state == "00000" else "invalid"),
                    f"incorrect {key} for {row['source']} line {row['line']}")
            if status == "invalid":
                require(result["diagnostic"]["code"] == "postgresql." + state, "routine SQLSTATE mismatch")
            elif not inline:
                require(bool(result.get("matchedProcRow")), "missing routine registration row")
            counts[form + "/" + status] += 1
    for field in ("sourceSqlstates", "canonicalSqlstates"):
        require(states == (replay[field] if stage is None else replay[field][stage]),
                f"incorrect {field} histogram")
    require(counts == replay["inlineCompilationCounts" if inline else "registrationCounts"],
            f"incorrect {key} totals")


def text_digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def inline_digest(sql):
    """Decode only the DO literal forms in this corpus, including psql's newline joins."""
    command = re.fullmatch(r"DO\s+(?:LANGUAGE\s+plpgsql\s+)?(.+?)(?:\s+LANGUAGE\s+plpgsql)?\s*;?",
                           sql, re.I | re.S)
    require(command, "expected a PL/pgSQL DO command")
    literal = command[1]
    dollar = re.fullmatch(r"(\$\w*\$)(.*)\1", literal, re.S)
    if dollar:
        require(dollar[1] not in dollar[2], "multiple DO dollar literals")
        return text_digest(dollar[2])
    quoted = r"'(?:[^']|'')*'"
    require(re.fullmatch(rf"{quoted}(?:\s*\n\s*{quoted})*", literal), "unexpected DO literal form")
    return text_digest("".join(part[1:-1].replace("''", "'") for part in re.findall(quoted, literal)))


def check_backend_polling(template, row):
    """Bind the polling judgment to the psql expansion and both command texts."""
    body = row["emptyCatalogContract"]
    pid = row.get("psqlInputs", {}).get("oldpid")
    # Historical reports left this block unresolved. Other templates use
    # unrelated psql variables and cannot carry a polling receipt.
    if "backendPolling" not in body and (pid is None or body["status"] == "unsupported"):
        return
    require(isinstance(pid, str) and re.fullmatch(r"[1-9][0-9]{0,9}", pid)
            and int(pid) <= 2147483647 and template.count(":'oldpid'") == 1
            and template.replace(":'oldpid'", f"'{pid}'") == row["serverSql"]
            and f'"pid" = {pid})' in row["canonicalSql"], "changed backend polling PID")
    expected = dict(stage="inline-entry", pid=int(pid), counter="c", initial=0,
                    maxClears=2147483647, overflowSqlstate="22003", refresh="pg_stat_clear_snapshot")
    require(body["status"] == "valid" and body.get("externalConditions")
            and same(body.get("backendPolling"), expected), "changed backend polling contract")


def check_plpgsql_sources(pl, source):
    """Bind compiler observations to the original source spans and public canonical SQL."""
    inputs = {text_digest(row["sql"]): row for row in source["rows"]}
    for expanded, rows in ((False, pl["definitions"]), (True, pl["psqlTemplateBodies"])):
        for row in rows:
            location = [row[k] for k in ("source", "line", "startChar", "endChar")]
            original = inputs.get(row["sqlSha256"])
            require(original and location in original["locations"], f"unmatched PL/pgSQL source {location}")
            observed = row["nativeDefinition"]
            sql = original["sql"]
            if expanded:
                require(observed["stage"] == "compileInline" and row["kind"] in original["clientContext"],
                        "unexpected psql template")
                require(row["sourceFileSha256"] == source["files"][row["source"]]["sha256"]
                        and sql in row["clientSql"] and text_digest(row["clientSql"]) == row["clientSha256"],
                        "changed psql client input")
                sql = row["serverSql"]
                require(text_digest(sql) == row["serverSqlSha256"], "changed expanded DO command")
                require(row["sourceExecutionSqlstate"] == row["canonicalExecutionSqlstate"] == "00000",
                        "psql template execution failed")
                canonical = row["canonicalSql"]
                expected = text_digest(canonical)
                require(expected == row["canonicalSqlSha256"], "changed expanded DO rendering")
                check_backend_polling(original["sql"], row)
            else:
                require(original["native"] == "accepted" and "serverSqlSha256" not in row,
                        "unexpected direct PL/pgSQL input")
                canonical = original["canonical"].strip().rstrip(";")
                expected = text_digest(canonical)
            require(expected == observed.get("canonicalSha256") and re.fullmatch("[0-9a-f]{64}", expected),
                    "changed canonical PL/pgSQL command")
            if observed["stage"] == "compileInline":
                require(inline_digest(sql) == observed.get("sourceBodySha256"), "changed source DO body")
                body = observed.get("canonicalBodySha256", "")
                require(re.fullmatch("[0-9a-f]{64}", body) and body == inline_digest(canonical),
                        "changed canonical DO body")


def pending_initial_bodies(programs):
    """Cross-tabulate direct body obligations with the separate native entry stage."""
    entries, after_entry = Counter(), Counter()
    for row in programs:
        forms = row["initialBodyContract"]
        source = forms["source"]
        require(source["status"] == forms["canonical"]["status"], "different body status on rendering")
        if source["status"] != "unsupported":
            continue
        native = row["nativeDefinition"]
        stage, state = native["stage"], native["sourceSqlstate"]
        require(stage in ("create", "compileInline") and state == native["canonicalSqlstate"],
                "unmatched native entry outcome")
        entries[stage + "/" + state] += 1
        if state == "00000":
            code = source["diagnostic"]["code"]
            require(code == forms["canonical"]["diagnostic"]["code"], "different pending body diagnostic")
            after_entry[code] += 1
    return {"nativeDefinition": entries, "diagnosticsAfterSuccessfulDefinition": after_entry}


def plpgsql_execution(programs, replay):
    """Recount the independent execution checks, including the expanded DO programs."""
    totals, registrations, creations, inline = Counter(), Counter(), Counter(), Counter()
    for row in programs:
        status = row["emptyCatalogContract"]["status"]
        require(status in ("valid", "invalid", "unsupported"), "unexpected PL/pgSQL execution status")
        totals[status] += 1
        observed = row["nativeDefinition"]
        if observed["stage"] == "create":
            registrations[status + "/" + row["creationContracts"]["source"]["status"]] += 1
            creations[status + "/" + observed["sourceSqlstate"]] += 1
        else:
            require(observed["stage"] == "compileInline", "unknown PL/pgSQL compilation stage")
            inline[status + "/" + observed["sourceSqlstate"]] += 1
    for key, observed in (("bodyVsRegistration", registrations), ("emptyBodyAndNativeCreation", creations),
                          ("emptyInlineAndNativeCompilation", inline)):
        require(observed == replay[key], f"incorrect {key} cross-tabulation")
    return totals


BASELINE = (Path(__file__).resolve().parents[1] / "fixtures/statement_families"
            / "postgresql-empty-catalog-baseline.json")
BASELINE_SHA256 = "80dee0da92b96e398d0c8797152f83a81d94eb2278633c61351895ddf515c8cd"


def compare_catalog_rows(rows, baseline):
    """Join unchanged SQL by digest, preserving duplicate source locations as one input."""
    return population(rows, baseline)[0]


def session_settings(source, settings):
    cohort = initial_cohort(source["rows"])
    spellings = {text_digest(r["sql"]): r["canonical"] for r in cohort}
    expected = {text_digest(row["sql"]): text_digest(row["canonical"]) for row in cohort}
    bound = settings["withRoles"]
    require(settings["cohortSha256"] == SETTINGS_COHORT and settings["controls"] == len(SETTINGS_CONTROLS)
            and settings["previousSessionCatalog"] == compare_settings(settings["rows"])
            and settings["previousProjection"] == supplied_comparison(settings["rows"]),
            "invalid session replay comparison")
    role_inputs = {text_digest(r["sql"]) for r in cohort if targets(r["sql"]) == ROLES}
    roles = {r["sqlSha256"] for r in settings["rows"] if r.get("diagnostic") == "postgresql.22023"
             and r["sqlSha256"] in role_inputs}
    require(len(set(bound["roles"])) == len(bound["roles"]) == 136 and bound["inputs"] == 153
            and bound["counts"] == {"valid": 153}, "missing role fixtures")
    for group, expected_roles, totals in [
        (settings, role_inputs, {"valid": 8, "invalid": 153, "unsupported": 1}),
        (bound, roles, {"valid": 73, "unsupported": 80}),
    ]:
        subset = group["identityProjection"]
        checks = subset["rows"]
        supplied = {r["sqlSha256"]: r["status"] for r in group["rows"]}
        require(len(checks) == len(expected_roles) and {r["sqlSha256"] for r in checks} == expected_roles
                and subset["counts"] == Counter(r["status"] for r in checks) == totals
                and all("action" not in r if r["status"] == "unsupported" else
                        "action" in r and r["status"] == supplied[r["sqlSha256"]] for r in checks),
                "partial role binding drift")
    compact = Counter(row["compactStatus"] for row in settings["rows"])
    # Earlier reports measured the prerequisite before the stock lookup.
    # compact_progress checks the full SQL digest set for each generation.
    resolved = sum(r.get("compactAction", {}).get("kind") == "sessionLookup" for r in settings["rows"])
    expected_compact = COMPACT_COUNTS if resolved else {"valid": 620, "invalid": 16, "unsupported": 23}
    require(compact == settings["compactCounts"] == expected_compact
            and settings["compactProgress"] == compact_progress(settings["rows"])
            and settings["compactProgress"]["preserved"] + sum(settings["compactProgress"]["resolved"].values())
            == compact["valid"] + compact["invalid"],
            "incorrect compact setting counts")
    for row in settings["rows"]:
        if row["compactStatus"] == "unsupported":
            require("compactAction" not in row, "unexpected action for unresolved setting")
        else:
            action = row["compactAction"]
            if action["kind"] == "sessionLookup":
                require(action == session_action(row["native"]) and row["compactStatus"] == row["status"],
                        "compact session lookup disagrees with backend")
                continue
            if action["kind"] == "conditionalIdentity":
                require(row["sqlSha256"] in role_inputs and row["compactStatus"] == "valid"
                        and action == named_action(spellings[row["sqlSha256"]])
                        and row["native"]["sqlstate"] == ("00000" if row["status"] == "valid" else action["absent"]),
                        "conditional identity does not match the target or the initial catalog")
                continue
            require(row["compactStatus"] == row["status"] and
                    (action == {"kind": "refuse", "sqlState": row["native"]["sqlstate"]}
                     if row["status"] == "invalid" else action["kind"] in
                     ("display", "restore", "identifier", "searchPath", "dateStyle", "transactionModes", "restoreIdentity")),
                    "compact setting outcome disagrees with backend")
    for batch in (settings, bound):
        rows = batch["rows"]
        keys = {r["sqlSha256"] for r in rows}
        require(len(keys) == len(rows) == batch["inputs"] and
                Counter(r["status"] for r in rows) == batch["counts"], "session totals changed")
        require(keys == (set(expected) if batch is settings else roles), "session cohort mismatch")
        for row in rows:
            require(expected[row["sqlSha256"]] == row["canonicalSha256"], "changed setting rendering")
            if row["status"] == "unsupported":
                require("native" not in row and "canonicalNative" not in row, "unexpected setting decision")
            else:
                native = row["native"]
                require(native == row["canonicalNative"] and (
                    (row["status"] == "valid" and native["sqlstate"] == "00000") or
                    (row["status"] == "invalid" and native["sqlstate"] != "00000" and
                     row["diagnostic"] == "postgresql." + native["sqlstate"])), "unmatched setting decision")
    return {**select(settings, "profile", "snapshotSha256", "cohortSha256", "inputs", "counts",
                     "previousSessionCatalog", "controls", "previousProjection", "hookCatalog", "compactCounts",
                     "compactProgress"),
            "withRoles": {"roleCount": len(bound["roles"]), **select(bound, "snapshotSha256", "inputs", "counts")}}


def catalog_baseline(source):
    raw = BASELINE.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == BASELINE_SHA256, "whole-source reference changed")
    baseline = json.loads(raw)
    transitions = compare_catalog_rows(source["rows"], baseline)
    require(sum(transitions.values()) == 37385, "missing native acceptances")
    require(transitions["unsupported/valid"] >= 124, "missing newly certified inputs")
    return {**select(baseline, "parserSha256", "sourceReportSha256"),
            "registrySha256": BASELINE_SHA256, "transitions": transitions}


def body_diagnostic(row):
    if "emptyCatalogContract" in row:
        return (row["emptyCatalogContract"]["diagnostic"] or {}).get("code")
    return row.get("diagnostic")


def concrete_calls(calls, declarations, programs):
    """Require one result per original polymorphic declaration and both call receipts."""
    expected = {(lang, r["source"], r["line"], r["sqlSha256"])
                for lang, rows in (("sql", declarations), ("plpgsql", programs))
                for r in rows if cohort_member(r, lang)}
    rows = calls["calls"]
    observed = {(r["language"], r["source"], r["line"], r["sqlSha256"]) for r in rows}
    require(expected == observed and len(rows) == len(expected), "polymorphic invocation population changed")
    counts, remaining = Counter(), Counter()
    for row in rows:
        counts[row["language"] + "/" + row["status"]] += 1
        if row["status"] == "valid":
            require(row.get("invocationTypes") and row.get("native") is not None and
                    row["native"] == row.get("canonicalNative"), "unmatched native polymorphic call")
        else:
            require(row["status"] == "unsupported" and "native" not in row, "unexpected call result")
            remaining[row["diagnostic"]] += 1
    require(counts == calls["counts"], "incorrect invocation totals")
    return {"counts": counts, "unsupportedDiagnostics": remaining}


def additional_calls(report, original):
    """Match every extra concrete vector to its prior declaration and registered signature."""
    def key(r):
        return r["language"], r["source"], r["line"], r["sqlSha256"]

    baseline = {key(r): r for r in original["calls"]}
    require(len(baseline) == len(original["calls"]), "duplicate original invocation")
    expected = {(k, family): types for k, r in baseline.items()
                for family, types, _ in additional.contexts(r["formalOids"])}
    found, vectors, counts = set(), set(), Counter()
    for r in report["calls"]:
        k = key(r)
        pair = (k, r["family"])
        vector = (k, tuple(r["types"]))
        require(pair not in found and expected.get(pair) == r["types"]
                and vector not in vectors and r["types"] != baseline[k]["invocationTypes"],
                "missing, duplicate or incorrect invocation types")
        found.add(pair)
        vectors.add(vector)
        counts[r["language"] + "/" + r["family"]] += 1
    digest = additional.digest(additional.encoded(report["calls"]))
    require(expected.keys() == found and report["counts"] == counts
            and digest == report["receiptsSha256"] == additional.EXPECTED,
            "changed additional invocation evidence")
    return {"counts": counts, "declarations": len(baseline), "invocations": len(found), "receiptsSha256": digest}


def definition_index(declarations, programs):
    """Preserve the source coordinates and hashes of each observed server command."""
    output = io.StringIO()
    writer = csv.writer(output, delimiter="\t", lineterminator="\n")
    writer.writerow(["language", "stage", "source", "line", "body", "emptyCatalogStatus", "emptyCatalogDiagnostic",
                     "sourceDecision", "sourceSqlstate", "canonicalDecision", "canonicalSqlstate",
                     "serverSqlSha256", "canonicalSha256", "plpgsqlTemplateSha256"])
    for language, rows in (("sql", declarations), ("plpgsql", programs)):
        for row in rows:
            if language == "sql":
                stage, body = "create", row["contract"]
                state, canonical = row["nativeCreateSqlstate"], row["nativeCanonicalCreateSqlstate"]
                rendered = row["canonicalSha256"]
            else:
                obs = row["nativeDefinition"]
                stage, body = obs["stage"], row["emptyCatalogContract"]["status"]
                state, canonical = obs["sourceSqlstate"], obs["canonicalSqlstate"]
                rendered = obs["canonicalSha256"]
            decisions = row["inlineCompilation" if stage == "compileInline" else "creationContracts"]
            writer.writerow([language, stage, row["source"], row["line"], row["body"], body, body_diagnostic(row),
                             decisions["source"]["status"], state, decisions["canonical"]["status"], canonical,
                             row.get("serverSqlSha256", row["sqlSha256"]), rendered,
                             row["sqlSha256"] if "serverSqlSha256" in row and language == "plpgsql" else ""])
    return output.getvalue().encode()


PRIOR_INDEX = (Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37"
               / "2026-12-11-routines/definition-replay.tsv")
PRIOR_INDEX_SHA256 = "b1fbc9e8fe269bde99d25214f7889ac40b6b97f1af6f489cc41d7fbbdf3a096f"
STATIC_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-15-static/postgresql-static-progress.json"
STATIC_INDEX = STATIC_REFERENCE.with_name("definition-replay.tsv")
STATIC_INDEX_SHA256 = "e4aec96fc4860cc53a6bee37bf8b5913fad22907fedff5be0d54f2cd44beef3c"
STATIC_REFERENCE_SHA256 = "8b818ef1e636c0f715c8f08ae0df9cd56d98e960da4e83d29e2f5401a7454ef8"
BODIES_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-15-bodies/postgresql-static-progress.json"
BODIES_REFERENCE_SHA256 = "49ade9eb1e7f45b968108ac34d3d864a4381f1a4a53f2ef06dab34e19d6b3824"
BODIES_INDEX = BODIES_REFERENCE.with_name("definition-replay.tsv")
BODIES_INDEX_SHA256 = "8498488aa4783888ad608d8b127c335c14d60a131d2c9af3bb8df310dedcb30d"
CATALOG_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-15-catalog/postgresql-static-progress.json"
CATALOG_REFERENCE_SHA256 = "253f5379357c54c87edc49edee9025f5f5bc42aa97d717597fd28b7cb5bd10d4"
CATALOG_INDEX = CATALOG_REFERENCE.with_name("definition-replay.tsv")
CATALOG_INDEX_SHA256 = "336c3caaf286ff64479abf885d958c6642a0fe50d25ed99063459064f91630b0"
LOOKUPS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-15-lookups/postgresql-static-progress.json"
LOOKUPS_REFERENCE_SHA256 = "d78a99b89eb8489d713bbc0df24315cc3677209a526a647514b1023ecc44d611"
LOOKUPS_INDEX = LOOKUPS_REFERENCE.with_name("definition-replay.tsv")
LOOKUPS_INDEX_SHA256 = "3a9f0cf5dffffa1892d1a417afe2689d5b87bdd73af22479ccf87a9f3bf77786"
SESSION_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-15-session/postgresql-static-progress.json"
SESSION_REFERENCE_SHA256 = "3c21c940db1cba7724d663174a64f3685823605ed10285d14dea1fc7cdacc98d"
SESSION_INDEX = SESSION_REFERENCE.with_name("definition-replay.tsv")
SESSION_INDEX_SHA256 = "e0011a1be44d5426e4019204a55496fb77b66234e144f9b55a829a25cac2a461"
INVOCATION_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-15-invocation/postgresql-static-progress.json"
INVOCATION_REFERENCE_SHA256 = "3826ded2b17a6258a391f74198289aa86510a5c38cf2ae0a4feb302ca63a4d6b"
INVOCATION_INDEX = INVOCATION_REFERENCE.with_name("definition-replay.tsv")
INVOCATION_INDEX_SHA256 = "b738eb12a24148080912b10be7a8dd7e915160a05c6a1b87c5bc783682ba93ee"
FOREIGN_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-15-foreign/postgresql-static-progress.json"
FOREIGN_REFERENCE_SHA256 = "01bcb9c979d471adc7af97999ebd47fa595f2912b8b9a0e17012fc1129dcd700"
FOREIGN_INDEX = FOREIGN_REFERENCE.with_name("definition-replay.tsv")
FOREIGN_INDEX_SHA256 = "ff009a7cb946fb4e285a24fe295cb3e4f69df7f7a212191824206384084e4708"
FOREIGN_CHECKPOINT = FOREIGN_REFERENCE.with_name("checkpoint.json")
FOREIGN_CHECKPOINT_SHA256 = "1a5d89baedb16496f19a1586f652c71bb290606724535d7fdd68c17ae99655f3"
DEFINITIONS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-15-definitions/postgresql-static-progress.json"
DEFINITIONS_REFERENCE_SHA256 = "c13c1a3a75723204e9969bb7fcacd56e7c3ae4c36779be011928c6ac536cf43c"
DEFINITIONS_INDEX = DEFINITIONS_REFERENCE.with_name("definition-replay.tsv")
DEFINITIONS_INDEX_SHA256 = "fc451ef94ae55405e19bdb0b1f3ca61958ed296981d73a0718907d2a447c97cd"
DEFINITIONS_CHECKPOINT = DEFINITIONS_REFERENCE.with_name("checkpoint.json")
DEFINITIONS_CHECKPOINT_SHA256 = "e940eb4fd3635a74667a974e3526d3417dad88e9e14f4ea1f48ff2674b125752"
DEFINITIONS_OPEN = DEFINITIONS_REFERENCE.with_name("open-obligations.tsv")
DEFINITIONS_OPEN_SHA256 = "b7646449d8ab2483245d6b6b565bf47b7259053f07b4f995ab4051d728cfda90"
ACCESS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-15-access/postgresql-static-progress.json"
ACCESS_REFERENCE_SHA256 = "91df6f34ff79620b372ff0796a4229d847ad9752ac7d6e68a63d77f2a85d1136"
ACCESS_INDEX = ACCESS_REFERENCE.with_name("definition-replay.tsv")
ACCESS_INDEX_SHA256 = "7cf56c0e09128a5654f968e1f4e61f9263f18d8ddb5b0c6c1ab16f3480a12e2f"
ACCESS_CHECKPOINT = ACCESS_REFERENCE.with_name("checkpoint.json")
ACCESS_CHECKPOINT_SHA256 = "f81fb0ac5a047ed4301022609e88bee0d798d17578c186791675ce07cb3856b7"
ACCESS_OPEN = ACCESS_REFERENCE.with_name("open-obligations.tsv")
ACCESS_OPEN_SHA256 = "1bd5f795f30e8d6d227c4d4b00ad9844f98422171b5e8de0962d57d7ea6f41b2"
FUNCTIONS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-15-functions/postgresql-static-progress.json"
FUNCTIONS_REFERENCE_SHA256 = "0899c2943a9dc86cafe104a22257a77ce06e0b08898f5e041d3d920690108af9"
FUNCTIONS_INDEX = FUNCTIONS_REFERENCE.with_name("definition-replay.tsv")
FUNCTIONS_INDEX_SHA256 = "f73c9f8acea41031823a8e32e62826e3a483c636db4325dc2240f3efa7946027"
FUNCTIONS_CHECKPOINT = FUNCTIONS_REFERENCE.with_name("checkpoint.json")
FUNCTIONS_CHECKPOINT_SHA256 = "b5ac91a9a50b2bda1d65a091d1cbb1539464c434ee4ba6423e8ecf97e6bb871c"
FUNCTIONS_OPEN = FUNCTIONS_REFERENCE.with_name("open-obligations.tsv")
FUNCTIONS_OPEN_SHA256 = "6a0fcd157308601e8cfefba83789a25f7d24df970ff7926709e5d59400f8f3c6"
ADMINISTRATION_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-15-administration/postgresql-static-progress.json"
ADMINISTRATION_REFERENCE_SHA256 = "94555d660d52c991d2bdeda0f2759e4c5f5a3943d9474984ce4e58fe168b7b44"
ADMINISTRATION_INDEX = ADMINISTRATION_REFERENCE.with_name("definition-replay.tsv")
ADMINISTRATION_INDEX_SHA256 = "4ff05572922cc62312489982537c795f48c54ed7422c97950ab78577f2121243"
ADMINISTRATION_CHECKPOINT = ADMINISTRATION_REFERENCE.with_name("checkpoint.json")
ADMINISTRATION_CHECKPOINT_SHA256 = "d5960e6e9b2d110569a3a07a76c1b8598b05c6029afeb35757bd0cb959482743"
ADMINISTRATION_OPEN = ADMINISTRATION_REFERENCE.with_name("open-obligations.tsv")
ADMINISTRATION_OPEN_SHA256 = "4073e1e41a6b15331870438c3b9d24054919892f5d6b900c7b6835f92e89fbdc"
EXPRESSIONS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-15-expressions/postgresql-static-progress.json"
EXPRESSIONS_REFERENCE_SHA256 = "128e7b80f0f3571ffc8eaba6516f163c48a6d0349f6c61ee1d9cf536b1dfd1fd"
EXPRESSIONS_INDEX = EXPRESSIONS_REFERENCE.with_name("definition-replay.tsv")
EXPRESSIONS_INDEX_SHA256 = "cd442b7b143a54b6a8ed2c6ae312d723af7ee7d40128ac74dd21064988bd751e"
EXPRESSIONS_CHECKPOINT = EXPRESSIONS_REFERENCE.with_name("checkpoint.json")
EXPRESSIONS_CHECKPOINT_SHA256 = "143f038f5354cadb539eab88aefab76ed13859d2c97f52ed985bfdae6e2434e3"
EXPRESSIONS_OPEN = EXPRESSIONS_REFERENCE.with_name("open-obligations.tsv")
EXPRESSIONS_OPEN_SHA256 = "797c9134e3b9ad4c3e4fd5641ffbdf6ec28c2e73ed0d7914a1055c9599257be6"
DECLARATIONS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-15-declarations/postgresql-static-progress.json"
DECLARATIONS_REFERENCE_SHA256 = "df8063301d8c9cbef802d6796a05292d8cb3d9d04dfdbddde519a9cfd0a2a2b7"
DECLARATIONS_INDEX = DECLARATIONS_REFERENCE.with_name("definition-replay.tsv")
DECLARATIONS_INDEX_SHA256 = "37278a370821e8cd25f8cb0ec5a5b0a81bbbf9cd7be93b457e16afba4fb7044a"
DECLARATIONS_CHECKPOINT = DECLARATIONS_REFERENCE.with_name("checkpoint.json")
DECLARATIONS_CHECKPOINT_SHA256 = "ac391fa38e9740c8663681e2feba3a7878761a2562eb8b94bbd6b3f3cdee14d7"
DECLARATIONS_OPEN = DECLARATIONS_REFERENCE.with_name("open-obligations.tsv")
DECLARATIONS_OPEN_SHA256 = "f79905d1e6fb2aaf383ef11b63df4fb5f1ba70e545d190c801ff662e22bd8e18"
RECORDS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-15-records/postgresql-static-progress.json"
RECORDS_REFERENCE_SHA256 = "a23fe487925a53671a30c8b2ad37530f700fa53be1ef7389566d2bbede8b583e"
RECORDS_INDEX = RECORDS_REFERENCE.with_name("definition-replay.tsv")
RECORDS_INDEX_SHA256 = "b1f5df7fd3a4b56e09b0908894ab628d3d730dfe43d99c557701432deed45d77"
RECORDS_CHECKPOINT = RECORDS_REFERENCE.with_name("checkpoint.json")
RECORDS_CHECKPOINT_SHA256 = "3a2fd1e08d4fdcf559962ad0c00075bd4d9930f941cf0f9cdfa0a255f5c6785f"
RECORDS_OPEN = RECORDS_REFERENCE.with_name("open-obligations.tsv")
RECORDS_OPEN_SHA256 = "86445514ea5792ef785f3d18c2116bab8ec713dc2e0be5b042bea46bc9cca675"
CATALOG_TYPES_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-15-catalog-types/postgresql-static-progress.json"
CATALOG_TYPES_REFERENCE_SHA256 = "d77bb343e2537ba878dc0bd277db5e18b142215cbce0f4293531464885f61c9e"
CATALOG_TYPES_INDEX = CATALOG_TYPES_REFERENCE.with_name("definition-replay.tsv")
CATALOG_TYPES_INDEX_SHA256 = "1e0a3b644d9ed3c61200863d73b7424f6e71d35975b898f94eae694357d3784a"
CATALOG_TYPES_CHECKPOINT = CATALOG_TYPES_REFERENCE.with_name("checkpoint.json")
CATALOG_TYPES_CHECKPOINT_SHA256 = "7b59046b65003c94da5a1f34c822311940dd4535ac3ecde102ae067e814d2d7d"
CATALOG_TYPES_OPEN = CATALOG_TYPES_REFERENCE.with_name("open-obligations.tsv")
CATALOG_TYPES_OPEN_SHA256 = "9f523dfa45c94efb244fa2880e091b465a16c50c951bcea7c26bcfb1812e7f25"
PROJECTIONS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-16-projections/postgresql-static-progress.json"
PROJECTIONS_REFERENCE_SHA256 = "584e2adbd0d9b4866d2b5830828bc3c4bf5fc645db0df6abf67d23e31e3edfc2"
PROJECTIONS_INDEX = PROJECTIONS_REFERENCE.with_name("definition-replay.tsv")
PROJECTIONS_INDEX_SHA256 = "20b9d6016a710f0f69db8ba104e8fe21ce5212bb02e0e38f96ebeb8157d21463"
PROJECTIONS_CHECKPOINT = PROJECTIONS_REFERENCE.with_name("checkpoint.json")
PROJECTIONS_CHECKPOINT_SHA256 = "b5cd5b150b041fa69a5e76d104429aa32776bb65d4c52140efb0c0b63ac12413"
PROJECTIONS_OPEN = PROJECTIONS_REFERENCE.with_name("open-obligations.tsv")
PROJECTIONS_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
ENVIRONMENTS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-16-environments/postgresql-static-progress.json"
ENVIRONMENTS_REFERENCE_SHA256 = "3d5af8eb1d09bf869e5b8228f067659474a36e8effa40b210ce90c18f2a65982"
ENVIRONMENTS_INDEX = ENVIRONMENTS_REFERENCE.with_name("definition-replay.tsv")
ENVIRONMENTS_INDEX_SHA256 = "59a64e35f8b268870418831fe89b4fdeb4668ccee21ac3db2ebdf473a1750e34"
ENVIRONMENTS_CHECKPOINT = ENVIRONMENTS_REFERENCE.with_name("checkpoint.json")
ENVIRONMENTS_CHECKPOINT_SHA256 = "875a8b4a6d90ed3408b22e3694f8cbe3d6d84a511525be488d6879840619a0c0"
ENVIRONMENTS_OPEN = ENVIRONMENTS_REFERENCE.with_name("open-obligations.tsv")
ENVIRONMENTS_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
CONDITIONAL_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-16-conditional/postgresql-static-progress.json"
CONDITIONAL_REFERENCE_SHA256 = "88f3bed8eadac1a315c2d22db4a122a55e0cffc19136effc160dc0010c1ce17e"
CONDITIONAL_INDEX = CONDITIONAL_REFERENCE.with_name("definition-replay.tsv")
CONDITIONAL_INDEX_SHA256 = "5696b494b16305a5c2b2cb7478cc842c85dfaac8a6bded91ec25459b3220e434"
CONDITIONAL_CHECKPOINT = CONDITIONAL_REFERENCE.with_name("checkpoint.json")
CONDITIONAL_CHECKPOINT_SHA256 = "27948c014e730d40c8cfa8f01c39a25fa32dfd01208fffefecd58a87df7fc90e"
CONDITIONAL_OPEN = CONDITIONAL_REFERENCE.with_name("open-obligations.tsv")
CONDITIONAL_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
WITNESSES_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-16-witnesses/postgresql-static-progress.json"
WITNESSES_REFERENCE_SHA256 = "0ba175d6d173d075c9bfe78c8ed06c294314788007939d59db35b2402907c4fa"
WITNESSES_INDEX = WITNESSES_REFERENCE.with_name("definition-replay.tsv")
WITNESSES_INDEX_SHA256 = "e55be8d8f23f7a615c88bfc451ae13192e306667a077e4d704cb527c895da0ca"
WITNESSES_CHECKPOINT = WITNESSES_REFERENCE.with_name("checkpoint.json")
WITNESSES_CHECKPOINT_SHA256 = "ec9dc2e31ee7017cc499b3bd5f4014cdbeed9bd7f4b0d7339b84999f2d71ae35"
WITNESSES_OPEN = WITNESSES_REFERENCE.with_name("open-obligations.tsv")
WITNESSES_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
BINDINGS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-16-bindings/postgresql-static-progress.json"
BINDINGS_REFERENCE_SHA256 = "d6c3a870d497540e7c3f4b4d357c08fafe998d3507d8c8262edefb6d5ddc7596"
BINDINGS_INDEX = BINDINGS_REFERENCE.with_name("definition-replay.tsv")
BINDINGS_INDEX_SHA256 = "13a3bb8219fdd67afdfe06bfadf360d264486ef819033cf73a3383ff644eafbe"
BINDINGS_CHECKPOINT = BINDINGS_REFERENCE.with_name("checkpoint.json")
BINDINGS_CHECKPOINT_SHA256 = "4db150b8ac7fa299c7884bfe4206fcb662cd2bbeea8476545c8d506728b203b4"
BINDINGS_OPEN = BINDINGS_REFERENCE.with_name("open-obligations.tsv")
BINDINGS_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
EXECUTION_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-16-execution/postgresql-static-progress.json"
EXECUTION_REFERENCE_SHA256 = "7ea4c23d53a1295ef5932f189c9e070a5720c41b5cebc981d697d69c208dc4bb"
EXECUTION_INDEX = EXECUTION_REFERENCE.with_name("definition-replay.tsv")
EXECUTION_INDEX_SHA256 = "a9c23832535e1848245dd58128d21ce2d84e41fe7634ae97244235afbb8d55b8"
EXECUTION_CHECKPOINT = EXECUTION_REFERENCE.with_name("checkpoint.json")
EXECUTION_CHECKPOINT_SHA256 = "da090dd68806ed5c35e0b911034812c7209a2519f66d7e86822a0dc77ff10948"
EXECUTION_OPEN = EXECUTION_REFERENCE.with_name("open-obligations.tsv")
EXECUTION_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
SESSIONS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-16-sessions/postgresql-static-progress.json"
SESSIONS_REFERENCE_SHA256 = "3686f3452fde60a1f4131e526294a92b665b51eb02deda0f4beb79b5f22f52a2"
SESSIONS_INDEX = SESSIONS_REFERENCE.with_name("definition-replay.tsv")
SESSIONS_INDEX_SHA256 = "ad67884c25284c2e250a32c5f3872e28275dc52e3ddd2769d36786bd11b9f5ba"
SESSIONS_CHECKPOINT = SESSIONS_REFERENCE.with_name("checkpoint.json")
SESSIONS_CHECKPOINT_SHA256 = "be20b5df72061a22d9fdae7ddcba2f3e360e050a6d6d889b04e16ba4c7e63510"
SESSIONS_OPEN = SESSIONS_REFERENCE.with_name("open-obligations.tsv")
SESSIONS_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
SCOPE_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-16-scope/postgresql-static-progress.json"
SCOPE_REFERENCE_SHA256 = "bea4c9828db50b00dd9ccc8cdbf4e68bd2c02bc388887df3c50166277cfbfaf5"
SCOPE_INDEX = SCOPE_REFERENCE.with_name("definition-replay.tsv")
SCOPE_INDEX_SHA256 = "e3a62d0b9455f1e096b6d2aeace22043b5cc712333169ffef72218a4d5b0da79"
SCOPE_CHECKPOINT = SCOPE_REFERENCE.with_name("checkpoint.json")
SCOPE_CHECKPOINT_SHA256 = "795be0a773ae1857440cdf43aaf1dba78e76ac2deea400a62704983d76c0fbf5"
SCOPE_OPEN = SCOPE_REFERENCE.with_name("open-obligations.tsv")
SCOPE_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
UTILITIES_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-16-utilities/postgresql-static-progress.json"
UTILITIES_REFERENCE_SHA256 = "88c7b96e536e1bf848e2c17e45867513621f516fd9e5fe20438e1326ee7be746"
UTILITIES_INDEX = UTILITIES_REFERENCE.with_name("definition-replay.tsv")
UTILITIES_INDEX_SHA256 = "75a3163e860aeb5652eea4708b29f8b3a31600a19cbe019d733309f124368262"
UTILITIES_CHECKPOINT = UTILITIES_REFERENCE.with_name("checkpoint.json")
UTILITIES_CHECKPOINT_SHA256 = "f22d29515227a77fcef37a3c486c5e0cdac7357dc4915d8351910b7b8510993c"
UTILITIES_OPEN = UTILITIES_REFERENCE.with_name("open-obligations.tsv")
UTILITIES_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
OBLIGATIONS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-16-obligations/postgresql-static-progress.json"
OBLIGATIONS_REFERENCE_SHA256 = "53021d22eecc1e945e1db98fd09697082299362e0a33eb485d38bd5e8a1dbed0"
OBLIGATIONS_INDEX = OBLIGATIONS_REFERENCE.with_name("definition-replay.tsv")
OBLIGATIONS_INDEX_SHA256 = "de54a5cdaf4415fcdc266be894d5b59e519c26c36097d8cbe188dfa41ae9e7a3"
OBLIGATIONS_CHECKPOINT = OBLIGATIONS_REFERENCE.with_name("checkpoint.json")
OBLIGATIONS_CHECKPOINT_SHA256 = "05024ba93a0b58cdc1eb2b098e4518ec11f9871e34a185dc340fa7ef0728157e"
OBLIGATIONS_OPEN = OBLIGATIONS_REFERENCE.with_name("open-obligations.tsv")
OBLIGATIONS_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
ENTRIES_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-16-entries/postgresql-static-progress.json"
ENTRIES_REFERENCE_SHA256 = "8cc3ae12fb64ed0fcdc27f9ba96dd37868b2deeed2a09727ca76c30ed8f3cedf"
ENTRIES_INDEX = ENTRIES_REFERENCE.with_name("definition-replay.tsv")
ENTRIES_INDEX_SHA256 = "35089ca041290256f72af5050f21bc039d77ea816303bac7074571ce949b99ed"
ENTRIES_CHECKPOINT = ENTRIES_REFERENCE.with_name("checkpoint.json")
ENTRIES_CHECKPOINT_SHA256 = "1bf471270222470ddd8abb3427e70fc34ae9d2b0fc671410e7e3dfc88548e1a4"
ENTRIES_OPEN = ENTRIES_REFERENCE.with_name("open-obligations.tsv")
ENTRIES_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
FIXTURES_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-16-fixtures/postgresql-static-progress.json"
FIXTURES_REFERENCE_SHA256 = "8565b3fc75086b2bfaf3b1c54fffb955e6ed08a79d52ed7a685bf6150c635067"
FIXTURES_INDEX = FIXTURES_REFERENCE.with_name("definition-replay.tsv")
FIXTURES_INDEX_SHA256 = "9a81a9f6052564636a59baefb962258526e8bd4d976cd1cafcaf7b130d85eee2"
FIXTURES_CHECKPOINT = FIXTURES_REFERENCE.with_name("checkpoint.json")
FIXTURES_CHECKPOINT_SHA256 = "e79e4a05f3066d714ce5cc126cabc3518eb2ca646c13d5bad229d5a0f3863541"
FIXTURES_OPEN = FIXTURES_REFERENCE.with_name("open-obligations.tsv")
FIXTURES_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
BATCHES_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-16-batches/postgresql-static-progress.json"
BATCHES_REFERENCE_SHA256 = "19e92ad448b44d9ff5234b401921c8ef0b9f174281f5bac59f7c3e569b51c35c"
BATCHES_INDEX = BATCHES_REFERENCE.with_name("definition-replay.tsv")
BATCHES_INDEX_SHA256 = "0a16adaa56ba44417b84714e60805fc5980a1af454399fb462a976a2e904e7d7"
BATCHES_CHECKPOINT = BATCHES_REFERENCE.with_name("checkpoint.json")
BATCHES_CHECKPOINT_SHA256 = "9cd192af3cf6c3daa1cb7100c00fdeaddf84c9c3524faabc666de42914ccc824"
BATCHES_OPEN = BATCHES_REFERENCE.with_name("open-obligations.tsv")
BATCHES_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
CALLS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-16-calls/postgresql-static-progress.json"
CALLS_REFERENCE_SHA256 = "d95b89532746faa537c4846d1e60a1efa695b8b861588abbf0eb78b9ce603b90"
CALLS_INDEX = CALLS_REFERENCE.with_name("definition-replay.tsv")
CALLS_INDEX_SHA256 = "c3a708f82e3d27d0343a1b93aef46e5e80a14ba3c129f39886ef4fadbf1600ca"
CALLS_CHECKPOINT = CALLS_REFERENCE.with_name("checkpoint.json")
CALLS_CHECKPOINT_SHA256 = "66c0486ff3f93245d050743cea25ad094ed710c42500829e5adf057ee398b39a"
CALLS_OPEN = CALLS_REFERENCE.with_name("open-obligations.tsv")
CALLS_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
ACTUALS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-16-actuals/postgresql-static-progress.json"
ACTUALS_REFERENCE_SHA256 = "256ba4539bb6e9924676797f6bf17662e9927fa48f94f7e26ef27a1ae24c6377"
ACTUALS_INDEX = ACTUALS_REFERENCE.with_name("definition-replay.tsv")
ACTUALS_INDEX_SHA256 = "5c2698a8b053468056b020b4519d0561c13ac6bf46dbbb901fb8fae508fbd69f"
ACTUALS_CHECKPOINT = ACTUALS_REFERENCE.with_name("checkpoint.json")
ACTUALS_CHECKPOINT_SHA256 = "127b25699b2e9c74f73b74dd1cfc6aabb4eef23221e3f3e2157f68e1674a1746"
ACTUALS_OPEN = ACTUALS_REFERENCE.with_name("open-obligations.tsv")
ACTUALS_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
SESSIONSQL_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-16-sessionsql/postgresql-static-progress.json"
SESSIONSQL_REFERENCE_SHA256 = "1c6861301cb05dd0d613119ceaf0866fbda6cb446967f6b2aa970669f2810150"
SESSIONSQL_INDEX = SESSIONSQL_REFERENCE.with_name("definition-replay.tsv")
SESSIONSQL_INDEX_SHA256 = "f3b5ad4aeb33f64662f97758432862507d76d4c8617eb0b4c7ef0b2024d7b941"
SESSIONSQL_CHECKPOINT = SESSIONSQL_REFERENCE.with_name("checkpoint.json")
SESSIONSQL_CHECKPOINT_SHA256 = "733f778716131370315490d97d161952fcc21a093ae5a6003dd2b235faaf6d68"
SESSIONSQL_OPEN = SESSIONSQL_REFERENCE.with_name("open-obligations.tsv")
SESSIONSQL_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
TRIGGERS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-16-triggers/postgresql-static-progress.json"
TRIGGERS_REFERENCE_SHA256 = "2a9740eadf2a5093175797a783204e2e224e475d6d88239a9007ad1c6b787971"
TRIGGERS_INDEX = TRIGGERS_REFERENCE.with_name("definition-replay.tsv")
TRIGGERS_INDEX_SHA256 = "234e1aacc419af862f680243910728500e064c2e22b73b16a6d2ba1688a0ffbb"
TRIGGERS_CHECKPOINT = TRIGGERS_REFERENCE.with_name("checkpoint.json")
TRIGGERS_CHECKPOINT_SHA256 = "5dff6b041dd99cc0fe1102dde0ceb9288a56d5ff97136828c1ea7689b91828b9"
TRIGGERS_OPEN = TRIGGERS_REFERENCE.with_name("open-obligations.tsv")
TRIGGERS_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
OVERLOADS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-16-overloads/postgresql-static-progress.json"
OVERLOADS_REFERENCE_SHA256 = "10b8c5f4da91ddc7f59c9e295b6464cdeae9f7f8771518c63c3ac9caff8eb14f"
OVERLOADS_INDEX = OVERLOADS_REFERENCE.with_name("definition-replay.tsv")
OVERLOADS_INDEX_SHA256 = "a3223dce877830a82c0e7b05b5ac034741baf1422bf5e9a5a557a62bc317af85"
OVERLOADS_CHECKPOINT = OVERLOADS_REFERENCE.with_name("checkpoint.json")
OVERLOADS_CHECKPOINT_SHA256 = "38c620f4c9607bad6914574bfc15a1af90cf2cd8448a8338e0906f07594242fc"
OVERLOADS_OPEN = OVERLOADS_REFERENCE.with_name("open-obligations.tsv")
OVERLOADS_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
ROUTINE_LOOKUPS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-16-lookups/postgresql-static-progress.json"
ROUTINE_LOOKUPS_REFERENCE_SHA256 = "877a3197112bb9875326feb12b88fe4009b6b9568f85e69fa13d36a14df51ce2"
ROUTINE_LOOKUPS_INDEX = ROUTINE_LOOKUPS_REFERENCE.with_name("definition-replay.tsv")
ROUTINE_LOOKUPS_INDEX_SHA256 = "cc1dc3528dab0ceec8efd8f3a8e74406aaa542b8e12f7f76edfc1ed71412e1d1"
ROUTINE_LOOKUPS_CHECKPOINT = ROUTINE_LOOKUPS_REFERENCE.with_name("checkpoint.json")
ROUTINE_LOOKUPS_CHECKPOINT_SHA256 = "932f8e7b4ce244924c36ba5686b395faf25fdeec6a7f72ec0a825844124440f6"
ROUTINE_LOOKUPS_OPEN = ROUTINE_LOOKUPS_REFERENCE.with_name("open-obligations.tsv")
ROUTINE_LOOKUPS_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
CONTEXTS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-16-contexts/postgresql-static-progress.json"
CONTEXTS_REFERENCE_SHA256 = "c092fe075a88844bb6547e2cc8581c36ae4e147b42f0b673e9cd514149513831"
CONTEXTS_INDEX = CONTEXTS_REFERENCE.with_name("definition-replay.tsv")
CONTEXTS_INDEX_SHA256 = "17db53460f0e87e51debb10056f019a8d125e917d9e9da9b3e5e0605b83742ee"
CONTEXTS_CHECKPOINT = CONTEXTS_REFERENCE.with_name("checkpoint.json")
CONTEXTS_CHECKPOINT_SHA256 = "0d8cb0391ba19b327f2108510c19ba97a3db93466757b12ee0a12561ee8d976b"
CONTEXTS_OPEN = CONTEXTS_REFERENCE.with_name("open-obligations.tsv")
CONTEXTS_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
NAMESPACES_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-16-namespaces/postgresql-static-progress.json"
NAMESPACES_REFERENCE_SHA256 = "ab79dbcb67b2a2bda7c3c9a66a740dd719752f247578d779e0af4e2775765830"
NAMESPACES_INDEX = NAMESPACES_REFERENCE.with_name("definition-replay.tsv")
NAMESPACES_INDEX_SHA256 = "04f9bd08ed5457f5bab52cb03f6cf0c22e1a98d659ddc48c6ca925f66248082f"
NAMESPACES_CHECKPOINT = NAMESPACES_REFERENCE.with_name("checkpoint.json")
NAMESPACES_CHECKPOINT_SHA256 = "71a84adc31ba15aa071005830076ca2386f7f500068d130c1c9a5c3d7d0e1334"
NAMESPACES_OPEN = NAMESPACES_REFERENCE.with_name("open-obligations.tsv")
NAMESPACES_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
DOMAINS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-19-domains/postgresql-static-progress.json"
DOMAINS_REFERENCE_SHA256 = "6c72abb68fa7ea6620f4f66b1ce395ccc1456835946fcc4f18fa78073173119a"
DOMAINS_INDEX = DOMAINS_REFERENCE.with_name("definition-replay.tsv")
DOMAINS_INDEX_SHA256 = "bf5f156675f621f85f9ae75d8679a515239484d8f82e8b0d93323153cf21aa9f"
DOMAINS_CHECKPOINT = DOMAINS_REFERENCE.with_name("checkpoint.json")
DOMAINS_CHECKPOINT_SHA256 = "0b3e34ffdcca39c9be9579c7910fc2a83595f30601aaa9f7d058db35a313b0f7"
DOMAINS_OPEN = DOMAINS_REFERENCE.with_name("open-obligations.tsv")
DOMAINS_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
ROWS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-19-rows/postgresql-static-progress.json"
ROWS_REFERENCE_SHA256 = "d006b9fc94b33db1d0febad8e7cdb4e839bd332081a551e5629139dfa2e8f3f2"
ROWS_INDEX = ROWS_REFERENCE.with_name("definition-replay.tsv")
ROWS_INDEX_SHA256 = "8834a32c6af25657409e3a72b39629bd3f1d70dc62824eaba18bb81746928337"
ROWS_CHECKPOINT = ROWS_REFERENCE.with_name("checkpoint.json")
ROWS_CHECKPOINT_SHA256 = "60fc0f9b2556b89c5da73169982a397be3d076198d25ee214502c7e8427b799c"
ROWS_OPEN = ROWS_REFERENCE.with_name("open-obligations.tsv")
ROWS_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
LOCALS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-19-locals/postgresql-static-progress.json"
LOCALS_REFERENCE_SHA256 = "b88516d4b6ad4335ca55cffe2b4fd7a3785dfd6264c5eabdc9570c224b78f9c2"
LOCALS_INDEX = LOCALS_REFERENCE.with_name("definition-replay.tsv")
LOCALS_INDEX_SHA256 = "0478c7c443d9ce687adc4cad74e5efd98f165fe5b7ce16324157252d9a39b8a8"
LOCALS_CHECKPOINT = LOCALS_REFERENCE.with_name("checkpoint.json")
LOCALS_CHECKPOINT_SHA256 = "2eac1448bcb375647187f58c19c8aeb0eb4707ae7399bcf280cfbfb036d71182"
LOCALS_OPEN = LOCALS_REFERENCE.with_name("open-obligations.tsv")
LOCALS_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
TYPE_NAMES_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-19-types/postgresql-static-progress.json"
TYPE_NAMES_REFERENCE_SHA256 = "fd29867a4b2c9e725ef3e52e78f9fee076c4832c3dabea3e421a0a25691eef8e"
TYPE_NAMES_INDEX = TYPE_NAMES_REFERENCE.with_name("definition-replay.tsv")
TYPE_NAMES_INDEX_SHA256 = "482a8e6d2446af311e8ba2b9a29f7320a172b7de5b01dfe70bc224a682eb8c67"
TYPE_NAMES_CHECKPOINT = TYPE_NAMES_REFERENCE.with_name("checkpoint.json")
TYPE_NAMES_CHECKPOINT_SHA256 = "b3fdc11181ef96d77ca94f4e926977a11f746e044f1a43fd64c897ab77f51530"
TYPE_NAMES_OPEN = TYPE_NAMES_REFERENCE.with_name("open-obligations.tsv")
TYPE_NAMES_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
RELSET_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-19-settings/postgresql-static-progress.json"
RELSET_REFERENCE_SHA256 = "a0b99ba6aac23e95daa5a69a77b703f77a40730fab030be1196c07db64e9de1c"
RELSET_INDEX = RELSET_REFERENCE.with_name("definition-replay.tsv")
RELSET_INDEX_SHA256 = "a4f88cf69daed123865b353128e867af6765e36c20365a939e202994099812a7"
RELSET_CHECKPOINT = RELSET_REFERENCE.with_name("checkpoint.json")
RELSET_CHECKPOINT_SHA256 = "4d1d879dfad96d9c4f62dd143336b949b97704758fb62f2b308ecbf1606fdc30"
RELSET_OPEN = RELSET_REFERENCE.with_name("open-obligations.tsv")
RELSET_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
RENAME_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-19-renames/postgresql-static-progress.json"
RENAME_CHECKS_REFERENCE_SHA256 = "403b8c32e1494b1aa82bf3f480e75fcb53d758a9e8022ab0c63f0df2d5c1d286"
RENAME_CHECKS_INDEX = RENAME_CHECKS_REFERENCE.with_name("definition-replay.tsv")
RENAME_CHECKS_INDEX_SHA256 = "f654becab7e38313cd1d5f0ac6a794158218808c022967f268783492f36faf15"
RENAME_CHECKS_CHECKPOINT = RENAME_CHECKS_REFERENCE.with_name("checkpoint.json")
RENAME_CHECKS_CHECKPOINT_SHA256 = "d6b61d0d27f15ff49e6b0583c9d4bacca5a345d380d6caf34b536629f5afa477"
RENAME_CHECKS_OPEN = RENAME_CHECKS_REFERENCE.with_name("open-obligations.tsv")
RENAME_CHECKS_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
PRIV_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-19-privileges/postgresql-static-progress.json"
PRIV_CHECKS_REFERENCE_SHA256 = "fc9cc7eda68eaa279ad361e33ad814a68eb90399b22cff0ba4e427b56e76edec"
PRIV_CHECKS_INDEX = PRIV_CHECKS_REFERENCE.with_name("definition-replay.tsv")
PRIV_CHECKS_INDEX_SHA256 = "a2ca527b6017c3607713f31bb198e7eb18ca52d982c307eeb6fdb9718487c288"
PRIV_CHECKS_CHECKPOINT = PRIV_CHECKS_REFERENCE.with_name("checkpoint.json")
PRIV_CHECKS_CHECKPOINT_SHA256 = "77ec964a9f4a5d6416449aff0278c79cf45d9b2d56a3a7b88076a78624172eed"
PRIV_CHECKS_OPEN = PRIV_CHECKS_REFERENCE.with_name("open-obligations.tsv")
PRIV_CHECKS_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
LOOKUP_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-19-lookups/postgresql-static-progress.json"
LOOKUP_CHECKS_REFERENCE_SHA256 = "d03480abbd418c6be3abdd1a653ed8c09f66c7acbd0561ba513d47ecfe9895ab"
LOOKUP_CHECKS_INDEX = LOOKUP_CHECKS_REFERENCE.with_name("definition-replay.tsv")
LOOKUP_CHECKS_INDEX_SHA256 = "dd67e0c5a84b37d847003514c57c4a5f53728af365361f1a6080b8161e468024"
LOOKUP_CHECKS_CHECKPOINT = LOOKUP_CHECKS_REFERENCE.with_name("checkpoint.json")
LOOKUP_CHECKS_CHECKPOINT_SHA256 = "0d274f536bcb702f7aa91dc9c00ed79036582505839526ea9adf7196bb146ae4"
LOOKUP_CHECKS_OPEN = LOOKUP_CHECKS_REFERENCE.with_name("open-obligations.tsv")
LOOKUP_CHECKS_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
REGISTRATION_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-19-registrations/postgresql-static-progress.json"
REGISTRATION_CHECKS_REFERENCE_SHA256 = "fff7fc8f4ef57eb46dd3bcfa0ee7bd3d0fdcaab8510bf20679ba6250decab880"
REGISTRATION_CHECKS_INDEX = REGISTRATION_CHECKS_REFERENCE.with_name("definition-replay.tsv")
REGISTRATION_CHECKS_INDEX_SHA256 = "44329234ea60253b4c57ada09869826bc76ee0a80e99c0b5209d8ea369123f41"
REGISTRATION_CHECKS_CHECKPOINT = REGISTRATION_CHECKS_REFERENCE.with_name("checkpoint.json")
REGISTRATION_CHECKS_CHECKPOINT_SHA256 = "880181c5f469b229af872fce6ffe92b0f972ac3b1078efbe775ff2e24ae68571"
REGISTRATION_CHECKS_OPEN = REGISTRATION_CHECKS_REFERENCE.with_name("open-obligations.tsv")
REGISTRATION_CHECKS_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
ROUTINE_INPUTS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-21-routine-inputs/postgresql-static-progress.json"
ROUTINE_INPUTS_REFERENCE_SHA256 = "fdba27285ce37057636a97c38442718f276922fe6b647437dcf367819688bb29"
ROUTINE_INPUTS_INDEX = ROUTINE_INPUTS_REFERENCE.with_name("definition-replay.tsv")
ROUTINE_INPUTS_INDEX_SHA256 = "c7d4c6b1b0dfef15e3f04008b09a5ba9651cf61f93c36e5177e7bd55fd245adb"
ROUTINE_INPUTS_CHECKPOINT = ROUTINE_INPUTS_REFERENCE.with_name("checkpoint.json")
ROUTINE_INPUTS_CHECKPOINT_SHA256 = "f2927c8bb1aaae98a67eb7f3e93cd0dc4a485f8718a8ee490d3018d2c8aa7a92"
ROUTINE_INPUTS_OPEN = ROUTINE_INPUTS_REFERENCE.with_name("open-obligations.tsv")
ROUTINE_INPUTS_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
BINDINGS_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-21-bindings/postgresql-static-progress.json"
BINDINGS_CHECKS_REFERENCE_SHA256 = "5e357ca9978dc79db588203abaf9f6ff6c9d8289c1666daf91d87d0e9df9faf0"
BINDINGS_CHECKS_INDEX = BINDINGS_CHECKS_REFERENCE.with_name("definition-replay.tsv")
BINDINGS_CHECKS_INDEX_SHA256 = "baedccfc5076593532459afa16898ea8a4ce5f066253fe02a9c4d1403389f9b5"
BINDINGS_CHECKS_CHECKPOINT = BINDINGS_CHECKS_REFERENCE.with_name("checkpoint.json")
BINDINGS_CHECKS_CHECKPOINT_SHA256 = "eb0226f677d48ffd6f67dc1509a5bac2dba5f987a5b689df01b61deb680d965d"
BINDINGS_CHECKS_OPEN = BINDINGS_CHECKS_REFERENCE.with_name("open-obligations.tsv")
BINDINGS_CHECKS_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
TRANSITIONS_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-21-transitions/postgresql-static-progress.json"
TRANSITIONS_CHECKS_REFERENCE_SHA256 = "461e75b23c961bb827a6ccce960f947656a376e1fbd78c8173da979d24f4ff93"
TRANSITIONS_CHECKS_INDEX = TRANSITIONS_CHECKS_REFERENCE.with_name("definition-replay.tsv")
TRANSITIONS_CHECKS_INDEX_SHA256 = "d55ff9af422702de755a261eea6ffbc91694ca74073dc45d40e0958cbf5c2ad4"
TRANSITIONS_CHECKS_CHECKPOINT = TRANSITIONS_CHECKS_REFERENCE.with_name("checkpoint.json")
TRANSITIONS_CHECKS_CHECKPOINT_SHA256 = "cda4fb8c65c455fbd0f54fece754d34d6e4ffc5f4f1378c3b18bbef9838480a2"
TRANSITIONS_CHECKS_OPEN = TRANSITIONS_CHECKS_REFERENCE.with_name("open-obligations.tsv")
TRANSITIONS_CHECKS_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
IDENTITIES_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-21-identities/postgresql-static-progress.json"
IDENTITIES_CHECKS_REFERENCE_SHA256 = "6af4f9775336baf8533b251ef64b9b0899e751b20de57eb551fdf068a9e1de4d"
IDENTITIES_CHECKS_INDEX = IDENTITIES_CHECKS_REFERENCE.with_name("definition-replay.tsv")
IDENTITIES_CHECKS_INDEX_SHA256 = "2fe6942777667df03f524d4584f4df41660114d048aa7dc3ae8a4d0e6105b662"
IDENTITIES_CHECKS_CHECKPOINT = IDENTITIES_CHECKS_REFERENCE.with_name("checkpoint.json")
IDENTITIES_CHECKS_CHECKPOINT_SHA256 = "07add4cf760db3d985839ad8fb773f9d5e62d596c95a00b69cbd865f77b53644"
IDENTITIES_CHECKS_OPEN = IDENTITIES_CHECKS_REFERENCE.with_name("open-obligations.tsv")
IDENTITIES_CHECKS_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
RESOLUTIONS_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-21-resolutions/postgresql-static-progress.json"
RESOLUTIONS_CHECKS_REFERENCE_SHA256 = "11cfdcc98355e1f512f490285e68364bcdf39d776c304460bc1c28000a42795a"
RESOLUTIONS_CHECKS_INDEX = RESOLUTIONS_CHECKS_REFERENCE.with_name("definition-replay.tsv")
RESOLUTIONS_CHECKS_INDEX_SHA256 = "5f10dac1092cb38661fb3c498dfc5204a5226b2c4ee4bf6e07203fe231d1ec4b"
RESOLUTIONS_CHECKS_CHECKPOINT = RESOLUTIONS_CHECKS_REFERENCE.with_name("checkpoint.json")
RESOLUTIONS_CHECKS_CHECKPOINT_SHA256 = "6c556c6142d141fc455fe29ac1ca17c6e6fdc3ab11153b41fed012a358be5bbb"
RESOLUTIONS_CHECKS_OPEN = RESOLUTIONS_CHECKS_REFERENCE.with_name("open-obligations.tsv")
RESOLUTIONS_CHECKS_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
ATTRIBUTES_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-21-attributes/postgresql-static-progress.json"
ATTRIBUTES_CHECKS_REFERENCE_SHA256 = "a39605b7f0b42bfe401653bd0767f8267711d79a489be953f15c49079c79cdbc"
ATTRIBUTES_CHECKS_INDEX = ATTRIBUTES_CHECKS_REFERENCE.with_name("definition-replay.tsv")
ATTRIBUTES_CHECKS_INDEX_SHA256 = "6859c80fc694a2e8f4ddd9b30ba6997ec0abdbff08a4e9d9a63465af09b1469c"
ATTRIBUTES_CHECKS_CHECKPOINT = ATTRIBUTES_CHECKS_REFERENCE.with_name("checkpoint.json")
ATTRIBUTES_CHECKS_CHECKPOINT_SHA256 = "8184731169d30091aa6410fd2f34ce3ac1ee76542212b058643337622169ac76"
ATTRIBUTES_CHECKS_OPEN = ATTRIBUTES_CHECKS_REFERENCE.with_name("open-obligations.tsv")
ATTRIBUTES_CHECKS_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
PORTALS_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-21-portals/postgresql-static-progress.json"
PORTALS_CHECKS_REFERENCE_SHA256 = "b3960ce774f8636ac1cd6aa4bc623cdab343a6fe33623d6f2596fceeb2aac5c5"
PORTALS_CHECKS_INDEX = PORTALS_CHECKS_REFERENCE.with_name("definition-replay.tsv")
PORTALS_CHECKS_INDEX_SHA256 = "2437120c6d578d646e8d1dd12243bccf01a2d552d5e798a50ecbf7ab7c2f2ab6"
PORTALS_CHECKS_CHECKPOINT = PORTALS_CHECKS_REFERENCE.with_name("checkpoint.json")
PORTALS_CHECKS_CHECKPOINT_SHA256 = "98b83f1c80fb0c66bbcf4932bec27b0197fb8c48a6632d756c67be94c5a1efdd"
PORTALS_CHECKS_OPEN = PORTALS_CHECKS_REFERENCE.with_name("open-obligations.tsv")
PORTALS_CHECKS_OPEN_SHA256 = "aaf62d0cebdb45cd6fdfd2f7629f160dd7f359e6bd4e620286b22ae68e7dd937"
COMPILATION_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-21-compilation/postgresql-static-progress.json"
COMPILATION_CHECKS_REFERENCE_SHA256 = "b880d765f08136a3e146a792a91262d54353f03db16c96c5cb45341069e1e78a"
COMPILATION_CHECKS_INDEX = COMPILATION_CHECKS_REFERENCE.with_name("definition-replay.tsv")
COMPILATION_CHECKS_INDEX_SHA256 = "b27113cf866ed7d474ecc389ef2680bdb123713250abc708bd9a986111a30c93"
COMPILATION_CHECKS_CHECKPOINT = COMPILATION_CHECKS_REFERENCE.with_name("checkpoint.json")
COMPILATION_CHECKS_CHECKPOINT_SHA256 = "ae728d17eac934118dae3b586024db1cf1be4c25952835e6e228cf63a4a0ea04"
COMPILATION_CHECKS_OPEN = COMPILATION_CHECKS_REFERENCE.with_name("open-obligations.tsv")
COMPILATION_CHECKS_OPEN_SHA256 = "41c07c49e1b10079f4c7f728545218555970189e332fc33c8c302dbf6b3b1d59"
LITERALS_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-21-literals/postgresql-static-progress.json"
LITERALS_CHECKS_REFERENCE_SHA256 = "2d0a17518428606bc0bc6b60acdb3439fad8124cb269b68a7870cd276fc74c8c"
LITERALS_CHECKS_INDEX = LITERALS_CHECKS_REFERENCE.with_name("definition-replay.tsv")
LITERALS_CHECKS_INDEX_SHA256 = "39c66cc81e6d1c211cb06d5d421eed85733652a5702d0e825666adeddb49f422"
LITERALS_CHECKS_CHECKPOINT = LITERALS_CHECKS_REFERENCE.with_name("checkpoint.json")
LITERALS_CHECKS_CHECKPOINT_SHA256 = "5235d8e7dbf816b36da485fe5119ff4cbb498d933357707db0fcb0f508cb907b"
LITERALS_CHECKS_OPEN = LITERALS_CHECKS_REFERENCE.with_name("open-obligations.tsv")
LITERALS_CHECKS_OPEN_SHA256 = "41c07c49e1b10079f4c7f728545218555970189e332fc33c8c302dbf6b3b1d59"
DESTINATIONS_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-21-destinations/postgresql-static-progress.json"
DESTINATIONS_CHECKS_REFERENCE_SHA256 = "d40628649d6f871a1d405da17271608f27b3eec0661d8c294cc2db5fff48ae48"
DESTINATIONS_CHECKS_INDEX = DESTINATIONS_CHECKS_REFERENCE.with_name("definition-replay.tsv")
DESTINATIONS_CHECKS_INDEX_SHA256 = "1c958b772302d3bc1e8c22cc2da2f7f651e56c40ddbe03538269213c6f90764a"
DESTINATIONS_CHECKS_CHECKPOINT = DESTINATIONS_CHECKS_REFERENCE.with_name("checkpoint.json")
DESTINATIONS_CHECKS_CHECKPOINT_SHA256 = "78beab9f7083b923d940535d0a54b96d34f04a4fad71a94e5bcdf649f62f2f91"
DESTINATIONS_CHECKS_OPEN = DESTINATIONS_CHECKS_REFERENCE.with_name("open-obligations.tsv")
DESTINATIONS_CHECKS_OPEN_SHA256 = "41c07c49e1b10079f4c7f728545218555970189e332fc33c8c302dbf6b3b1d59"
REGISTRATIONS_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-21-registrations/postgresql-static-progress.json"
REGISTRATIONS_CHECKS_REFERENCE_SHA256 = "1b180b32e8bc759f338cbb16c66b32ac6bf3e2a320b878eb6b9b6e98cfd80b1a"
REGISTRATIONS_CHECKS_INDEX = REGISTRATIONS_CHECKS_REFERENCE.with_name("definition-replay.tsv")
REGISTRATIONS_CHECKS_INDEX_SHA256 = "4b23b0271870d1e2547bd289082ca1207975429425aedde00ab0d832f8b41333"
REGISTRATIONS_CHECKS_CHECKPOINT = REGISTRATIONS_CHECKS_REFERENCE.with_name("checkpoint.json")
REGISTRATIONS_CHECKS_CHECKPOINT_SHA256 = "a4e79a6741bd60d274bac46d3c748bcd6908a909017ad7b6f8557cf9ad7e9726"
REGISTRATIONS_CHECKS_OPEN = REGISTRATIONS_CHECKS_REFERENCE.with_name("open-obligations.tsv")
REGISTRATIONS_CHECKS_OPEN_SHA256 = "41c07c49e1b10079f4c7f728545218555970189e332fc33c8c302dbf6b3b1d59"
EXECUTION_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-21-execution/postgresql-static-progress.json"
EXECUTION_CHECKS_REFERENCE_SHA256 = "ea79f8e9abbd44cd48aa40805357502e9e6993dbce9a4b260d5813557a4b0499"
EXECUTION_CHECKS_INDEX = EXECUTION_CHECKS_REFERENCE.with_name("definition-replay.tsv")
EXECUTION_CHECKS_INDEX_SHA256 = "1d6edd2fc1deee73d3a6f82d26239b6ce33f40a5536dbefc31965a770f225743"
EXECUTION_CHECKS_CHECKPOINT = EXECUTION_CHECKS_REFERENCE.with_name("checkpoint.json")
EXECUTION_CHECKS_CHECKPOINT_SHA256 = "ee693b6226aaa0efc88050128137a880dfcd4a51257578a89180a2c1fb8b62ef"
EXECUTION_CHECKS_OPEN = EXECUTION_CHECKS_REFERENCE.with_name("open-obligations.tsv")
EXECUTION_CHECKS_OPEN_SHA256 = "41c07c49e1b10079f4c7f728545218555970189e332fc33c8c302dbf6b3b1d59"
TYPE_PATHS_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-21-type-paths/postgresql-static-progress.json"
TYPE_PATHS_CHECKS_REFERENCE_SHA256 = "bd4c68036744d62b8bc9eb36def5eec93c5205da944d6541ef18ae72e0480fff"
TYPE_PATHS_CHECKS_INDEX = TYPE_PATHS_CHECKS_REFERENCE.with_name("definition-replay.tsv")
TYPE_PATHS_CHECKS_INDEX_SHA256 = "b9b9b03a8dbed3b2886291871db172e9721616785bf21c895dab37ceccc261c0"
TYPE_PATHS_CHECKS_CHECKPOINT = TYPE_PATHS_CHECKS_REFERENCE.with_name("checkpoint.json")
TYPE_PATHS_CHECKS_CHECKPOINT_SHA256 = "afaa2927a62a46bfa64446e0f28cf1c4aa0a89d821cb010406405b1ac0579992"
TYPE_PATHS_CHECKS_OPEN = TYPE_PATHS_CHECKS_REFERENCE.with_name("open-obligations.tsv")
TYPE_PATHS_CHECKS_OPEN_SHA256 = "41c07c49e1b10079f4c7f728545218555970189e332fc33c8c302dbf6b3b1d59"
OBJECT_PATHS_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-21-object-paths/postgresql-static-progress.json"
OBJECT_PATHS_CHECKS_REFERENCE_SHA256 = "80212845418cef06f56d5dba36cb2c22d1940b3e4d11b0be1a8747938008b76c"
OBJECT_PATHS_CHECKS_INDEX = OBJECT_PATHS_CHECKS_REFERENCE.with_name("definition-replay.tsv")
OBJECT_PATHS_CHECKS_INDEX_SHA256 = "63ac00ae59450c76cadc02fd7ca390bc41ac3ac84acaee7fd41ef70461165492"
OBJECT_PATHS_CHECKS_CHECKPOINT = OBJECT_PATHS_CHECKS_REFERENCE.with_name("checkpoint.json")
OBJECT_PATHS_CHECKS_CHECKPOINT_SHA256 = "97761d032e06f956d3413a01ba065cd26ccf03ab90dd45e4936f2fab8174b4a9"
OBJECT_PATHS_CHECKS_OPEN = OBJECT_PATHS_CHECKS_REFERENCE.with_name("open-obligations.tsv")
OBJECT_PATHS_CHECKS_OPEN_SHA256 = "41c07c49e1b10079f4c7f728545218555970189e332fc33c8c302dbf6b3b1d59"
DEPENDENCIES_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-21-dependencies/postgresql-static-progress.json"
DEPENDENCIES_CHECKS_REFERENCE_SHA256 = "b9cbb1b4a19f3cb96de4fe129ac6e5c51adeec1cef318e86cae6ac588ba08460"
DEPENDENCIES_CHECKS_INDEX = DEPENDENCIES_CHECKS_REFERENCE.with_name("definition-replay.tsv")
DEPENDENCIES_CHECKS_INDEX_SHA256 = "105615ae578a293ec0edc622dac76f796f73ca168beaa239211ca8393082a225"
DEPENDENCIES_CHECKS_CHECKPOINT = DEPENDENCIES_CHECKS_REFERENCE.with_name("checkpoint.json")
DEPENDENCIES_CHECKS_CHECKPOINT_SHA256 = "ec14c117b4e2a70faef74dc86b03d5fd3cd3d7139afc57373fba8133e5509f37"
DEPENDENCIES_CHECKS_OPEN = DEPENDENCIES_CHECKS_REFERENCE.with_name("open-obligations.tsv")
DEPENDENCIES_CHECKS_OPEN_SHA256 = "41c07c49e1b10079f4c7f728545218555970189e332fc33c8c302dbf6b3b1d59"
RELOCATIONS_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-21-relocations/postgresql-static-progress.json"
RELOCATIONS_CHECKS_REFERENCE_SHA256 = "0842d3836db91170172f05440fe95fa32d21b02aaf709d0e94a6e91ea4c8007e"
RELOCATIONS_CHECKS_INDEX = RELOCATIONS_CHECKS_REFERENCE.with_name("definition-replay.tsv")
RELOCATIONS_CHECKS_INDEX_SHA256 = "e70dad1597825e4b157d404b2d6357e72ad5a00050ab19e62500fab51f630395"
RELOCATIONS_CHECKS_CHECKPOINT = RELOCATIONS_CHECKS_REFERENCE.with_name("checkpoint.json")
RELOCATIONS_CHECKS_CHECKPOINT_SHA256 = "a7fbc693afead1d55967442f5a4c15e380a02778d4aa3433690d344675bada8b"
RELOCATIONS_CHECKS_OPEN = RELOCATIONS_CHECKS_REFERENCE.with_name("open-obligations.tsv")
RELOCATIONS_CHECKS_OPEN_SHA256 = "41c07c49e1b10079f4c7f728545218555970189e332fc33c8c302dbf6b3b1d59"
ROUTINE_LOOKUP_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-21-routine-lookup/postgresql-static-progress.json"
ROUTINE_LOOKUP_CHECKS_REFERENCE_SHA256 = "6f5b8753be2f54eb7b9abd9bc15c1f008d74259cbddf7553d1eee3b33c38d7fe"
ROUTINE_LOOKUP_CHECKS_INDEX = ROUTINE_LOOKUP_CHECKS_REFERENCE.with_name("definition-replay.tsv")
ROUTINE_LOOKUP_CHECKS_INDEX_SHA256 = "9d25ae73273066a8f45f9efb87e965978817ae999aab3259a64f909f915ea245"
ROUTINE_LOOKUP_CHECKS_CHECKPOINT = ROUTINE_LOOKUP_CHECKS_REFERENCE.with_name("checkpoint.json")
ROUTINE_LOOKUP_CHECKS_CHECKPOINT_SHA256 = "11979eef41680cd5a65d6ebe1e14424f2c8a34d215d963714da1b5b43d169217"
ROUTINE_LOOKUP_CHECKS_OPEN = ROUTINE_LOOKUP_CHECKS_REFERENCE.with_name("open-obligations.tsv")
ROUTINE_LOOKUP_CHECKS_OPEN_SHA256 = "41c07c49e1b10079f4c7f728545218555970189e332fc33c8c302dbf6b3b1d59"
SESSION_ACTIONS_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-21-session-actions/postgresql-static-progress.json"
SESSION_ACTIONS_CHECKS_REFERENCE_SHA256 = "30c635735194f6202920f2f3acc7b210a7bfd1c5c5cf508bd074925179876677"
SESSION_ACTIONS_CHECKS_INDEX = SESSION_ACTIONS_CHECKS_REFERENCE.with_name("definition-replay.tsv")
SESSION_ACTIONS_CHECKS_INDEX_SHA256 = "dcd938aedf39b758ab63542418263203b04bcecfde19abfc95dd9cabd6b2f041"
SESSION_ACTIONS_CHECKS_CHECKPOINT = SESSION_ACTIONS_CHECKS_REFERENCE.with_name("checkpoint.json")
SESSION_ACTIONS_CHECKS_CHECKPOINT_SHA256 = "ea74d877b1d4ff7242e3ed1c3879d5030180d248acb809241fa84ad7b673b911"
SESSION_ACTIONS_CHECKS_OPEN = SESSION_ACTIONS_CHECKS_REFERENCE.with_name("open-obligations.tsv")
SESSION_ACTIONS_CHECKS_OPEN_SHA256 = "41c07c49e1b10079f4c7f728545218555970189e332fc33c8c302dbf6b3b1d59"
STOCK_SETTINGS_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-21-stock-settings/postgresql-static-progress.json"
STOCK_SETTINGS_CHECKS_REFERENCE_SHA256 = "ba14635a8eeed1dc72c5dbd2d24b9c4e976180774fff2c536c59303950838fdb"
STOCK_SETTINGS_CHECKS_INDEX = STOCK_SETTINGS_CHECKS_REFERENCE.with_name("definition-replay.tsv")
STOCK_SETTINGS_CHECKS_INDEX_SHA256 = "34257933eff1f85b2a4e1cc43690489769f285b392eb12e309cea381522d5e7c"
STOCK_SETTINGS_CHECKS_CHECKPOINT = STOCK_SETTINGS_CHECKS_REFERENCE.with_name("checkpoint.json")
STOCK_SETTINGS_CHECKS_CHECKPOINT_SHA256 = "292310c8c0eb1bed9929791df3cab366131e02dd1aff4f7c81a210394d96f810"
STOCK_SETTINGS_CHECKS_OPEN = STOCK_SETTINGS_CHECKS_REFERENCE.with_name("open-obligations.tsv")
STOCK_SETTINGS_CHECKS_OPEN_SHA256 = "41c07c49e1b10079f4c7f728545218555970189e332fc33c8c302dbf6b3b1d59"
STOCK_VALUES_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-22-stock-values/postgresql-static-progress.json"
STOCK_VALUES_CHECKS_REFERENCE_SHA256 = "ccdeb36c741333202b949bdfe7491a6605e9c10265cd7713370394bf32ed01b1"
STOCK_VALUES_CHECKS_INDEX = STOCK_VALUES_CHECKS_REFERENCE.with_name("definition-replay.tsv")
STOCK_VALUES_CHECKS_INDEX_SHA256 = "6eeed4b6a9dbb9c005432f00d680f4fc63c9fde35bf0f1ae36d7d776cc5f9cf7"
STOCK_VALUES_CHECKS_CHECKPOINT = STOCK_VALUES_CHECKS_REFERENCE.with_name("checkpoint.json")
STOCK_VALUES_CHECKS_CHECKPOINT_SHA256 = "b12c58ea3864fe3bc862044d7bf359065b708b8fd9a8ea87aebb0845d67dc4e3"
STOCK_VALUES_CHECKS_OPEN = STOCK_VALUES_CHECKS_REFERENCE.with_name("open-obligations.tsv")
STOCK_VALUES_CHECKS_OPEN_SHA256 = "41c07c49e1b10079f4c7f728545218555970189e332fc33c8c302dbf6b3b1d59"
TRANSACTION_MODES_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-22-transaction-modes/postgresql-static-progress.json"
TRANSACTION_MODES_CHECKS_REFERENCE_SHA256 = "a9eb2fbe18ddb1e4166c82ae70201690cf9318e0429bea1573577317d429261a"
TRANSACTION_MODES_CHECKS_INDEX = TRANSACTION_MODES_CHECKS_REFERENCE.with_name("definition-replay.tsv")
TRANSACTION_MODES_CHECKS_INDEX_SHA256 = "ce598feb5bd68dbe960f7d84c45b3355f11a961ae3e7827b26b1c06589e9ef88"
TRANSACTION_MODES_CHECKS_CHECKPOINT = TRANSACTION_MODES_CHECKS_REFERENCE.with_name("checkpoint.json")
TRANSACTION_MODES_CHECKS_CHECKPOINT_SHA256 = "74dd306df0fe4843f0e23d490c0bdf81b48e202fb8db26bf06eb2672e0162378"
TRANSACTION_MODES_CHECKS_OPEN = TRANSACTION_MODES_CHECKS_REFERENCE.with_name("open-obligations.tsv")
TRANSACTION_MODES_CHECKS_OPEN_SHA256 = "41c07c49e1b10079f4c7f728545218555970189e332fc33c8c302dbf6b3b1d59"
IDENTITY_ACTIONS_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-22-identity-actions/postgresql-static-progress.json"
IDENTITY_ACTIONS_CHECKS_REFERENCE_SHA256 = "df0465afc176134845dd3147b02e9b472715e8de0cbafdcdd15a388772c5daa3"
IDENTITY_ACTIONS_CHECKS_INDEX = IDENTITY_ACTIONS_CHECKS_REFERENCE.with_name("definition-replay.tsv")
IDENTITY_ACTIONS_CHECKS_INDEX_SHA256 = "04c0c45c965b40511ac2ad4e8736f648e88fbe36b577c07eecc5dc52d4a07b2f"
IDENTITY_ACTIONS_CHECKS_CHECKPOINT = IDENTITY_ACTIONS_CHECKS_REFERENCE.with_name("checkpoint.json")
IDENTITY_ACTIONS_CHECKS_CHECKPOINT_SHA256 = "88869f25910e2109450e74e61f64b71874a0c053a3281a9996a461bb09ffaa4b"
IDENTITY_ACTIONS_CHECKS_OPEN = IDENTITY_ACTIONS_CHECKS_REFERENCE.with_name("open-obligations.tsv")
IDENTITY_ACTIONS_CHECKS_OPEN_SHA256 = "41c07c49e1b10079f4c7f728545218555970189e332fc33c8c302dbf6b3b1d59"
TRANSACTION_CONTROL_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-22-transaction-control/postgresql-static-progress.json"
TRANSACTION_CONTROL_CHECKS_REFERENCE_SHA256 = "493dccc25f29660da422a521f748e758535b1c48bfbe3b09fd604d63bc61f8f3"
TRANSACTION_CONTROL_CHECKS_INDEX = TRANSACTION_CONTROL_CHECKS_REFERENCE.with_name("definition-replay.tsv")
TRANSACTION_CONTROL_CHECKS_INDEX_SHA256 = "c1b0aa7aefd5e07ed0fdfd792d86d8dca2b5ea80ba30a9e0752879aaeec2774e"
TRANSACTION_CONTROL_CHECKS_CHECKPOINT = TRANSACTION_CONTROL_CHECKS_REFERENCE.with_name("checkpoint.json")
TRANSACTION_CONTROL_CHECKS_CHECKPOINT_SHA256 = "d10f505a036c3f57afe2fdb2b623ef68a47e1ed21f7fe809317eee2780fa97e3"
TRANSACTION_CONTROL_CHECKS_OPEN = TRANSACTION_CONTROL_CHECKS_REFERENCE.with_name("open-obligations.tsv")
TRANSACTION_CONTROL_CHECKS_OPEN_SHA256 = "41c07c49e1b10079f4c7f728545218555970189e332fc33c8c302dbf6b3b1d59"
CURSOR_SESSIONS_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-22-cursor-sessions/postgresql-static-progress.json"
CURSOR_SESSIONS_CHECKS_REFERENCE_SHA256 = "f94dd4132e79ca7924cf49747ebcb0db34de3ad147c81cb0f257289d87f2964c"
CURSOR_SESSIONS_CHECKS_INDEX = CURSOR_SESSIONS_CHECKS_REFERENCE.with_name("definition-replay.tsv")
CURSOR_SESSIONS_CHECKS_INDEX_SHA256 = "4cb659f1edc3ca9d11508c0b1d947282cec6baacf6124368e464c8e1f94b7116"
CURSOR_SESSIONS_CHECKS_CHECKPOINT = CURSOR_SESSIONS_CHECKS_REFERENCE.with_name("checkpoint.json")
CURSOR_SESSIONS_CHECKS_CHECKPOINT_SHA256 = "ed30af6afa983588b9aac0e459f0b501bd871b055171b07169efd2fd923213cd"
CURSOR_SESSIONS_CHECKS_OPEN = CURSOR_SESSIONS_CHECKS_REFERENCE.with_name("open-obligations.tsv")
CURSOR_SESSIONS_CHECKS_OPEN_SHA256 = "41c07c49e1b10079f4c7f728545218555970189e332fc33c8c302dbf6b3b1d59"
SYSTEM_TYPES_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-22-system-types/postgresql-static-progress.json"
SYSTEM_TYPES_CHECKS_REFERENCE_SHA256 = "505447b0dc7eb7652d2c44b9834f82c525fc4e87683ee154b662dc81725a4002"
SYSTEM_TYPES_CHECKS_INDEX = SYSTEM_TYPES_CHECKS_REFERENCE.with_name("definition-replay.tsv")
SYSTEM_TYPES_CHECKS_INDEX_SHA256 = "c9a44312a80921693a9388cdc2179af0f5ccac6c6f17c0a2d16a9a542099a84f"
SYSTEM_TYPES_CHECKS_CHECKPOINT = SYSTEM_TYPES_CHECKS_REFERENCE.with_name("checkpoint.json")
SYSTEM_TYPES_CHECKS_CHECKPOINT_SHA256 = "fef9d8a75d99688626e9af54287d35f70033831d4d5ce21fe09a18dac190f78a"
SYSTEM_TYPES_CHECKS_OPEN = SYSTEM_TYPES_CHECKS_REFERENCE.with_name("open-obligations.tsv")
SYSTEM_TYPES_CHECKS_OPEN_SHA256 = "41c07c49e1b10079f4c7f728545218555970189e332fc33c8c302dbf6b3b1d59"
ROLE_BOOLEANS_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-22-role-booleans/postgresql-static-progress.json"
ROLE_BOOLEANS_CHECKS_REFERENCE_SHA256 = "6479396919b53f4f6e07789bf8bf432e69e73259f400815a92644a70197d803e"
ROLE_BOOLEANS_CHECKS_INDEX = ROLE_BOOLEANS_CHECKS_REFERENCE.with_name("definition-replay.tsv")
ROLE_BOOLEANS_CHECKS_INDEX_SHA256 = "c89e0380668a38fc4338a69d37b48f934926bd3f89f3533a372a5f7a47166c5c"
ROLE_BOOLEANS_CHECKS_CHECKPOINT = ROLE_BOOLEANS_CHECKS_REFERENCE.with_name("checkpoint.json")
ROLE_BOOLEANS_CHECKS_CHECKPOINT_SHA256 = "d01c2774af71a59765ab093d8b14acaef4073cff097f267fcbc2c46df1a440ba"
ROLE_BOOLEANS_CHECKS_OPEN = ROLE_BOOLEANS_CHECKS_REFERENCE.with_name("open-obligations.tsv")
ROLE_BOOLEANS_CHECKS_OPEN_SHA256 = "41c07c49e1b10079f4c7f728545218555970189e332fc33c8c302dbf6b3b1d59"
CURSOR_CARDINALITY_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-22-cursor-cardinality/postgresql-static-progress.json"
CURSOR_CARDINALITY_CHECKS_REFERENCE_SHA256 = "ecfd6faae36964c310ebda6576dc99aa195bac790a8cfa5f099a4586cd153e42"
CURSOR_CARDINALITY_CHECKS_INDEX = CURSOR_CARDINALITY_CHECKS_REFERENCE.with_name("definition-replay.tsv")
CURSOR_CARDINALITY_CHECKS_INDEX_SHA256 = "54139156ceaa4be1286328d4125c2845c30f0440346394fd81234c8a2e0b37a4"
CURSOR_CARDINALITY_CHECKS_CHECKPOINT = CURSOR_CARDINALITY_CHECKS_REFERENCE.with_name("checkpoint.json")
CURSOR_CARDINALITY_CHECKS_CHECKPOINT_SHA256 = "1a3ba4330711190bf3b427ef96143b1ea2aff1106d9057146cc130d36eba7b4b"
CURSOR_CARDINALITY_CHECKS_OPEN = CURSOR_CARDINALITY_CHECKS_REFERENCE.with_name("open-obligations.tsv")
CURSOR_CARDINALITY_CHECKS_OPEN_SHA256 = "41c07c49e1b10079f4c7f728545218555970189e332fc33c8c302dbf6b3b1d59"
FIXED_SETTINGS_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-22-fixed-settings/postgresql-static-progress.json"
FIXED_SETTINGS_CHECKS_REFERENCE_SHA256 = "bd9ed9eb075b6e3ea8efcb404ac808cb2f252d798b6a8579037df5f1c48dd3ed"
FIXED_SETTINGS_CHECKS_INDEX = FIXED_SETTINGS_CHECKS_REFERENCE.with_name("definition-replay.tsv")
FIXED_SETTINGS_CHECKS_INDEX_SHA256 = "ea7f2ef493d5799bde869ba275684d2f9e4b8e2dc1a527e7d92f3c9476984adc"
FIXED_SETTINGS_CHECKS_CHECKPOINT = FIXED_SETTINGS_CHECKS_REFERENCE.with_name("checkpoint.json")
FIXED_SETTINGS_CHECKS_CHECKPOINT_SHA256 = "9a672f7716ca17fa01dfd9fb8a7fd7751a689fbac0c96105f5bf1bcb7589f15c"
FIXED_SETTINGS_CHECKS_OPEN = FIXED_SETTINGS_CHECKS_REFERENCE.with_name("open-obligations.tsv")
FIXED_SETTINGS_CHECKS_OPEN_SHA256 = "41c07c49e1b10079f4c7f728545218555970189e332fc33c8c302dbf6b3b1d59"
ROLE_ENUMS_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-22-role-enums/postgresql-static-progress.json"
ROLE_ENUMS_CHECKS_REFERENCE_SHA256 = "6ecda5e54cae67248abef4656407fe986fa4de587cd6eff839807c9f56d6060b"
ROLE_ENUMS_CHECKS_INDEX = ROLE_ENUMS_CHECKS_REFERENCE.with_name("definition-replay.tsv")
ROLE_ENUMS_CHECKS_INDEX_SHA256 = "117806fce0a5a880877453d22a8ded0dd70229382cb0364915b0f197404f6866"
ROLE_ENUMS_CHECKS_CHECKPOINT = ROLE_ENUMS_CHECKS_REFERENCE.with_name("checkpoint.json")
ROLE_ENUMS_CHECKS_CHECKPOINT_SHA256 = "c7b7195f494f3dccd8e1f10d8dc75b2abd74f9c7948c95f3526111ab933402bf"
ROLE_ENUMS_CHECKS_OPEN = ROLE_ENUMS_CHECKS_REFERENCE.with_name("open-obligations.tsv")
ROLE_ENUMS_CHECKS_OPEN_SHA256 = "41c07c49e1b10079f4c7f728545218555970189e332fc33c8c302dbf6b3b1d59"
CLIENT_ENCODING_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-22-client-encoding/postgresql-static-progress.json"
CLIENT_ENCODING_CHECKS_REFERENCE_SHA256 = "5bd82cb7783e243b518dfc9ccc983a3a68f637233ef29115debaeb9a3c43bfc2"
CLIENT_ENCODING_CHECKS_INDEX = CLIENT_ENCODING_CHECKS_REFERENCE.with_name("definition-replay.tsv")
CLIENT_ENCODING_CHECKS_INDEX_SHA256 = "d2fefcf835a593324b0296b04f920051b9a2d0fbe6d1dddfb6ec463c04a676fd"
CLIENT_ENCODING_CHECKS_CHECKPOINT = CLIENT_ENCODING_CHECKS_REFERENCE.with_name("checkpoint.json")
CLIENT_ENCODING_CHECKS_CHECKPOINT_SHA256 = "a2a7423e68e555da9291ebbce038681ea0417f294a43ccd3998d8673ab4f296e"
CLIENT_ENCODING_CHECKS_OPEN = CLIENT_ENCODING_CHECKS_REFERENCE.with_name("open-obligations.tsv")
CLIENT_ENCODING_CHECKS_OPEN_SHA256 = "41c07c49e1b10079f4c7f728545218555970189e332fc33c8c302dbf6b3b1d59"
ROLE_NUMBERS_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-22-role-numbers/postgresql-static-progress.json"
ROLE_NUMBERS_CHECKS_REFERENCE_SHA256 = "d1184f9726838bab47061807d0ecfac25a989cb93288ddd259d122ab41ba4a36"
ROLE_NUMBERS_CHECKS_INDEX = ROLE_NUMBERS_CHECKS_REFERENCE.with_name("definition-replay.tsv")
ROLE_NUMBERS_CHECKS_INDEX_SHA256 = "6d5d6be1c5572e566c2f349cc6f757580309eb0e23a263dc01b4d198cfc7d9c5"
ROLE_NUMBERS_CHECKS_CHECKPOINT = ROLE_NUMBERS_CHECKS_REFERENCE.with_name("checkpoint.json")
ROLE_NUMBERS_CHECKS_CHECKPOINT_SHA256 = "a4d5e22663cc0ac4eb870c6e8809e5fa7b099f4adc5b4de660390553865003fa"
ROLE_NUMBERS_CHECKS_OPEN = ROLE_NUMBERS_CHECKS_REFERENCE.with_name("open-obligations.tsv")
ROLE_NUMBERS_CHECKS_OPEN_SHA256 = "41c07c49e1b10079f4c7f728545218555970189e332fc33c8c302dbf6b3b1d59"
MEMBERSHIP_IDENTITIES_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-22-membership-identities/postgresql-static-progress.json"
MEMBERSHIP_IDENTITIES_CHECKS_REFERENCE_SHA256 = "7aab6e9aa4423c953efdd90122b0444111da1cc09306a52d30e2a60d9109c867"
MEMBERSHIP_IDENTITIES_CHECKS_INDEX = MEMBERSHIP_IDENTITIES_CHECKS_REFERENCE.with_name("definition-replay.tsv")
MEMBERSHIP_IDENTITIES_CHECKS_INDEX_SHA256 = "525dfee6916c1c3ce6d45a200c1c606bf9a10cc1f50f4096dbbe6c2524837960"
MEMBERSHIP_IDENTITIES_CHECKS_CHECKPOINT = MEMBERSHIP_IDENTITIES_CHECKS_REFERENCE.with_name("checkpoint.json")
MEMBERSHIP_IDENTITIES_CHECKS_CHECKPOINT_SHA256 = "e52fd112bbd5b99b8cb65ce9d6eca5c74dd051f1a8ae8102960d5a07b2edba42"
MEMBERSHIP_IDENTITIES_CHECKS_OPEN = MEMBERSHIP_IDENTITIES_CHECKS_REFERENCE.with_name("open-obligations.tsv")
MEMBERSHIP_IDENTITIES_CHECKS_OPEN_SHA256 = "41c07c49e1b10079f4c7f728545218555970189e332fc33c8c302dbf6b3b1d59"
TIME_ZONE_OFFSETS_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-22-time-zone-offsets/postgresql-static-progress.json"
TIME_ZONE_OFFSETS_CHECKS_REFERENCE_SHA256 = "ac9b60ef74e8407998943e547c2fea8b0cd9c95a18484d9a772bc843aa5bf4c5"
TIME_ZONE_OFFSETS_CHECKS_INDEX = TIME_ZONE_OFFSETS_CHECKS_REFERENCE.with_name("definition-replay.tsv")
TIME_ZONE_OFFSETS_CHECKS_INDEX_SHA256 = "c18941adb289dc5ed7772ac917fcd1adb4e23118a606912db77a0fafdadc619a"
TIME_ZONE_OFFSETS_CHECKS_CHECKPOINT = TIME_ZONE_OFFSETS_CHECKS_REFERENCE.with_name("checkpoint.json")
TIME_ZONE_OFFSETS_CHECKS_CHECKPOINT_SHA256 = "a795c93b9d823ad08acdce04c94094196d8f2ab633f375c40a40ae2324f6b589"
TIME_ZONE_OFFSETS_CHECKS_OPEN = TIME_ZONE_OFFSETS_CHECKS_REFERENCE.with_name("open-obligations.tsv")
TIME_ZONE_OFFSETS_CHECKS_OPEN_SHA256 = "41c07c49e1b10079f4c7f728545218555970189e332fc33c8c302dbf6b3b1d59"
RUNNING_MODES_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-22-running-modes/postgresql-static-progress.json"
RUNNING_MODES_CHECKS_REFERENCE_SHA256 = "3261940634d309ab46eab879bcd7b2229723f90b429456d5d6f433cecb6955a1"
RUNNING_MODES_CHECKS_INDEX = RUNNING_MODES_CHECKS_REFERENCE.with_name("definition-replay.tsv")
RUNNING_MODES_CHECKS_INDEX_SHA256 = "48694931a9f9cafaff4f0076548a523b1a720703bcaf558356ab5ec6851a8bb8"
RUNNING_MODES_CHECKS_CHECKPOINT = RUNNING_MODES_CHECKS_REFERENCE.with_name("checkpoint.json")
RUNNING_MODES_CHECKS_CHECKPOINT_SHA256 = "54caa37c1716899af1d57ec9f167c0abcd4e905485382ffbb8f46403f9f1a08c"
RUNNING_MODES_CHECKS_OPEN = RUNNING_MODES_CHECKS_REFERENCE.with_name("open-obligations.tsv")
RUNNING_MODES_CHECKS_OPEN_SHA256 = "41c07c49e1b10079f4c7f728545218555970189e332fc33c8c302dbf6b3b1d59"
SETTING_HOOKS_CHECKS_REFERENCE = PRIOR_INDEX.parents[1] / "2026-12-22-setting-hooks/postgresql-static-progress.json"
SETTING_HOOKS_CHECKS_REFERENCE_SHA256 = "04e49113cb930827b26dd03d399b3187124fb2af93bab2cd3dcb88593a9d5393"
SETTING_HOOKS_CHECKS_INDEX = SETTING_HOOKS_CHECKS_REFERENCE.with_name("definition-replay.tsv")
SETTING_HOOKS_CHECKS_INDEX_SHA256 = "e9fef717ed1fd29847c8d0e41547ee5e68c43484d0a2348caecd10a9a914e77c"
SETTING_HOOKS_CHECKS_CHECKPOINT = SETTING_HOOKS_CHECKS_REFERENCE.with_name("checkpoint.json")
SETTING_HOOKS_CHECKS_CHECKPOINT_SHA256 = "8f162016385b1b7c7b0e5247137f22d0e1d6d62ad4a0c5e114f980e93d0b593f"
SETTING_HOOKS_CHECKS_OPEN = SETTING_HOOKS_CHECKS_REFERENCE.with_name("open-obligations.tsv")
SETTING_HOOKS_CHECKS_OPEN_SHA256 = "41c07c49e1b10079f4c7f728545218555970189e332fc33c8c302dbf6b3b1d59"


def preserve_invocations(rows, reference=FOREIGN_CHECKPOINT, reference_sha=FOREIGN_CHECKPOINT_SHA256):
    """A repeated program still has a distinct source occurrence."""
    raw = reference.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == reference_sha, "prior invocation reference changed")
    prior = json.loads(raw)["plpgsql"]["initialInvocations"]
    current = {(r["source"], r["line"]): r for r in rows}
    require(len(current) == len(rows), "duplicate invocation occurrence")
    for old in prior:
        require(current.get((old["source"], old["line"])) == old, ("changed first use", old["sqlSha256"]))
    return len(prior)


# The renderer now preserves comma lists instead of printing parenthesized
# CROSS JOINs. Pin the complete old/new digest pairs, including the four
# affected stored procedure texts. An explicit CROSS JOIN can coexist with
# a comma in a single statement, so text substitution would be ambiguous.
COMMA_JOIN_CHANGES = "a5c7cbe74ecb951f3e7974f3f81e0068b944626cdb10734da5ead7705919673d"


def historical_renderings(rows, reference, changes_sha):
    """Project only the reviewed spelling changes for historical comparisons."""
    previous = {r["sqlSha256"]: r for r in reference}
    require(len(previous) == len(reference), "duplicate reference SQL")
    projected, changes = [], []
    for row in rows:
        key = row["sqlSha256"]
        old = previous.get(key)
        if old is None or old["canonicalSha256"] == row["canonicalSha256"]:
            projected.append(row)
            continue
        prior = dict(row, canonicalSha256=old["canonicalSha256"])
        procs = []
        if "initialCreation" in old:
            records = row.get("initialCreation", [])
            require(len(records) == len(old["initialCreation"]), ("changed creation count", key))
            prior["initialCreation"] = list(records)
            for i, (a, b) in enumerate(zip(old["initialCreation"], records, strict=True)):
                if a.get("canonicalProcSha256") == b.get("canonicalProcSha256"):
                    continue
                identity = ("source", "line", "stage", "sourceProcSha256")
                require(all(k in a and a[k] == b.get(k) for k in identity)
                        and "canonicalProcSha256" in a and "canonicalProcSha256" in b,
                        ("changed creation identity", key, i))
                procs.append([i, *(a[k] for k in identity), a["canonicalProcSha256"], b["canonicalProcSha256"]])
                prior["initialCreation"][i] = dict(b, canonicalProcSha256=a["canonicalProcSha256"])
        changes.append([key, old["canonicalSha256"], row["canonicalSha256"], procs])
        projected.append(prior)
    actual = text_digest(json.dumps(sorted(changes), separators=(",", ":")))
    require(actual == changes_sha, ("unreviewed canonical rendering changes", len(changes), actual))
    return projected, {"statements": len(changes), "registrations": sum(len(c[3]) for c in changes),
                       "changesSha256": actual}


def preserve_static_cases(rows, *, reference=STATIC_REFERENCE, reference_sha=STATIC_REFERENCE_SHA256,
                          family_contexts=None):
    """Preserve both spellings, native results, descriptors and any invocation receipts."""
    raw = reference.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == reference_sha, "static reference changed")
    current = {r["sqlSha256"]: r for r in rows}
    require(len(current) == len(rows), "duplicate static result")
    prior = json.loads(raw)["rows"]
    for old in prior:
        key = old["sqlSha256"]
        # Earlier registrations only recorded the unbound caller. Add the
        # separately checked certificate for this exact occurrence. Keep all
        # prior fields, the order and multiplicity of the registrations.
        if family_contexts and "initialCreation" in old:
            for item in old["initialCreation"]:
                occurrence = key, item["source"], item["line"]
                if (item["stage"] == "sql-creation" and "deferredBody" in item
                        and occurrence in family_contexts):
                    item.setdefault("familyContext", family_contexts[occurrence])
        require(key in current and all(k in current[key] and current[key][k] == v for k, v in old.items()),
                ("lost static result", key))
    return len(prior)


# psql expands the backend PID and the fresh build directory on every replay.
# The older TSV recorded only the expanded SQL digest. Bind its two locations
# to the upstream templates, whose spans are checked in check_plpgsql_sources.
PL_TEMPLATES = {
    ("src/test/modules/test_extensions/sql/test_extensions.sql", "56"):
        "73b3c357413d12afbb6ca511c5202eda27c197ff05614f5fc81fe7f4ed951b1d",
    ("src/test/regress/sql/largeobject.sql", "141"):
        "70e3f985249c4eeb0cb643412b2b543b0c067190b6aa83ec07bf763ab0035ebe",
}


def definition_progress(index, *, reference=PRIOR_INDEX, reference_sha=PRIOR_INDEX_SHA256):
    """Compare bodies separately from CREATE and inline compiler decisions."""
    raw = reference.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == reference_sha, "routine baseline changed")

    def keyed(data, *, prior=False):
        rows = list(csv.DictReader(io.StringIO(data.decode()), delimiter="\t"))
        records = {}
        for r in rows:
            location = r["source"], r["line"]
            template = PL_TEMPLATES.get(location, "") if r["stage"] == "compileInline" else ""
            if not prior:
                require(r["plpgsqlTemplateSha256"] == template, ("changed PL/pgSQL template", location))
            records[(r["language"], r["stage"], *location, template or r["serverSqlSha256"])] = r
        require(len(rows) == len(records) == 1021, "missing or repeated routine source")
        return records

    prior, current = keyed(raw, prior=True), keyed(index)
    require(prior.keys() == current.keys(), "routine input set changed")
    transitions = Counter()
    unresolved = Counter()
    for key, entry in current.items():
        old = prior[key]
        for field in ("sourceDecision", "sourceSqlstate", "canonicalDecision", "canonicalSqlstate"):
            require(old[field] == entry[field], ("changed definition observation", key, field))
        before, after = old["emptyCatalogStatus"], entry["emptyCatalogStatus"]
        require(after in ("valid", "invalid", "unsupported") and (before == "unsupported" or before == after),
                ("lost body decision", key, before, after))
        transitions["/".join((*key[:2], before, after))] += 1
        if after == "unsupported":
            unresolved["/".join((*key[:2], entry["emptyCatalogDiagnostic"]))] += 1
    return {"priorIndexSha256": reference_sha, "transitions": transitions, "unsupportedDiagnostics": unresolved}


def check_initial_sql_families(sql):
    """Recount conditional decisions and preserve the earlier unbound-call cohort."""
    selected = [r for r in sql["definitions"] if "initialCreationContract" in r]
    require(len(selected) == 90, "changed initial SQL family population")
    contexts = []
    for row in selected:
        caller = unbound(row)
        require(caller["contract"] == "unsupported" and caller.get("diagnostic") == "routine_polymorphic_invocation"
                and all(row["initialCreationContract"][form]["status"] == "valid" for form in ("source", "canonical")),
                "changed SQL registration or caller requirement")
        if "familyContext" in row:
            contexts.append(row["familyContext"])
    if contexts or "initialFamilyContexts" in sql:
        totals = Counter(c["policy"] for c in contexts)
        totals.update({key: sum(c[key] for c in contexts) for key in ("count", "admitted", "refused")})
        require(len(contexts) == len(selected) and totals == sql.get("initialFamilyContexts"),
                "changed SQL family coverage")
    return len(selected)


def open_obligations(source, sql, pl):
    """Index distinct statements and body occurrences as three overlapping populations."""
    rows = []
    diagnostics = Counter()
    for r in source["rows"]:
        if r["native"] != "accepted":
            continue
        judgment = r["emptyCatalogContract"]
        if judgment["status"] != "unsupported":
            continue
        path, line, *_ = min(r["locations"])
        diagnostics[judgment["code"]] += 1
        rows.append(("statement", path, line, len(r["locations"]), r["nativeNodeOrState"],
                     judgment["code"], "", text_digest(r["sql"]), text_digest(r["canonical"])))
    require(diagnostics == source["unsupportedDiagnostics"], "changed pending statement diagnostics")
    require(len({r[-2] for r in rows}) == len(rows), "duplicate pending statement")
    for r in sql["definitions"]:
        if r["contract"] == "unsupported":
            rows.append(("sql-body", r["source"], r["line"], 1, "create", r["diagnostic"],
                         r["nativeCreateSqlstate"], r.get("serverSqlSha256", r["sqlSha256"]), r["canonicalSha256"]))
    for r in pl["definitions"]:
        judgment = r["initialBodyContract"]["source"]
        if judgment["status"] == "unsupported":
            observed = r["nativeDefinition"]
            rows.append(("plpgsql-body", r["source"], r["line"], 1, observed["stage"],
                         judgment["diagnostic"]["code"], observed["sourceSqlstate"],
                         r["sqlSha256"], observed["canonicalSha256"]))
    counts = Counter(r[0] for r in rows)
    require(counts["statement"] == source["nativeAcceptedEmptyCatalogContracts"].get("unsupported", 0)
            and counts["sql-body"] == sql["emptyCatalogContracts"].get("unsupported", 0)
            and counts["plpgsql-body"] == pl["initialBodyCounts"].get("source/unsupported", 0),
            "pending population changed")
    output = io.StringIO()
    writer = csv.writer(output, delimiter="\t", lineterminator="\n")
    writer.writerow(["population", "source", "line", "occurrences", "nodeOrStage", "diagnostic",
                     "definitionSqlstate", "sqlSha256", "canonicalSha256"])
    for row in sorted(rows):
        require(row[5] and all(re.fullmatch(r"[0-9a-f]{64}", h) for h in row[-2:]),
                "incomplete pending evidence")
        writer.writerow(row)
    return output.getvalue().encode(), counts


def empty_schema_conditions(pl):
    """Keep explicit table-only conditions distinct from initial registration and invocation."""
    rows = pl["definitions"]
    statuses = Counter()
    conditions = Counter()
    entries = []
    for row in rows:
        body = row["emptyCatalogContract"]
        statuses[body["status"]] += 1
        if "staticContract" not in body:
            continue
        kind = body["staticContract"].get("kind")
        require(body["status"] == "unsupported" and isinstance(kind, str) and kind,
                "unexpected conditional body result")
        conditions[kind] += 1
        entries.append(dict(source=row["source"], line=row["line"], sqlSha256=row["sqlSha256"],
                            diagnostic=body["diagnostic"]["code"], kind=kind))
    require(conditions == pl["emptySchemaConditions"], "conditional body counts changed")
    return dict(direct=len(rows), statuses=statuses, kinds=conditions,
                withoutContract=statuses["unsupported"] - len(entries), conditional=entries)


def withdrawn_bindings(source):
    """Reconstruct exact newly open rows only from the authenticated audit cohort."""
    result = {}
    for key, row in bindings.cohort(source).items():
        judgment = row["emptyCatalogContract"]
        if judgment["status"] != "unsupported":
            continue
        path, line, *_ = min(row["locations"])
        result[("statement", path, str(line), key)] = {
            "population": "statement", "source": path, "line": str(line), "occurrences": str(len(row["locations"])),
            "nodeOrStage": row["nativeNodeOrState"], "diagnostic": judgment["code"], "definitionSqlstate": "",
            "sqlSha256": key, "canonicalSha256": text_digest(row["canonical"])}
    return result


def prior_obligations(pending, reference=DEFINITIONS_OPEN, reference_sha=DEFINITIONS_OPEN_SHA256, *, withdrawn=None):
    """Do not let a newly open input replace an older one with the same diagnostic."""
    def indexed(data):
        rows = list(csv.DictReader(io.StringIO(data.decode()), delimiter="\t"))
        index = {(r["population"], r["source"], r["line"], r["sqlSha256"]): r for r in rows}
        require(len(index) == len(rows), "duplicate open obligation")
        return index

    raw = reference.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == reference_sha, "prior open obligations changed")
    old, new = indexed(raw), indexed(pending)
    withdrawn = withdrawn or {}
    require(new.keys() - old.keys() == withdrawn.keys(), "new or changed open obligation")
    for key, current in new.items():
        if key in withdrawn:
            require(withdrawn[key] == current, ("changed withdrawn obligation", key))
            continue
        require(key in old and all(old[key][k] == v for k, v in current.items() if k != "diagnostic"),
                ("new or changed open obligation", key))
    return {"priorSha256": reference_sha,
            "resolved": Counter(key[0] for key in old.keys() - new.keys()),
            "reopened": Counter(key[0] for key in withdrawn),
            "remaining": Counter(key[0] for key in new),
            "changedDiagnostic": Counter(key[0] for key in new.keys() & old.keys()
                                         if old[key]["diagnostic"] != new[key]["diagnostic"])}


def conditional_bodies(pending, sql, pl):
    """Join validated conditional judgments to occurrences without changing initial outcomes."""
    def key(language, row, source_hash, canonical_hash):
        return (language, row["source"], int(row["line"]), source_hash, canonical_hash)

    facts = {}

    def add(identity, evidence):
        require(identity not in facts and evidence, ("duplicate or empty body fact", identity))
        facts[identity] = evidence

    for row in sql["definitions"]:
        if row["contract"] != "unsupported":
            continue
        pair = row["initialPolymorphicFamily"]
        family = pair["source"]
        require(family == pair["canonical"] and family["outputShape"], "missing paired SQL derivation")
        body = family.get("symbolicBody")
        require(isinstance(body, dict) and type(body.get("discarded")) is bool and
                isinstance(body.get("tokens"), list) and body["tokens"] and
                isinstance(body.get("scope"), str) and body["scope"].strip(),
                "missing SQL value program or conditions")
        add(key("sql-body", row, row.get("serverSqlSha256", row["sqlSha256"]), row["canonicalSha256"]),
            {"stage": "after-binding", "outputShape": family["outputShape"],
             "symbolicBody": family["symbolicBody"]})
    for row in pl["definitions"]:
        pair = row["initialBodyContract"]
        if pair["source"]["status"] != "unsupported":
            continue
        fact = pair["source"]["independentBody"]
        require(pair["canonical"]["status"] == "unsupported" and fact == pair["canonical"]["independentBody"],
                "changed PL/pgSQL derivation")
        add(key("plpgsql-body", row, row["sqlSha256"], row["nativeDefinition"]["canonicalSha256"]), fact)
    result = []
    for row in csv.DictReader(io.StringIO(pending.decode()), delimiter="\t"):
        if row["population"] == "statement":
            continue
        identity = key(row["population"], row, row["sqlSha256"], row["canonicalSha256"])
        require(identity in facts, ("unmatched conditional body", identity))
        result.append({**row, "judgment": facts.pop(identity)})
    require(not facts, "conditional derivation outside pending population")
    return {"stages": Counter(row["judgment"]["stage"] for row in result), "occurrences": result}


def summarize(directory, index_path=None, open_path=None):
    hashes = {}

    def read(name):
        raw = (directory / name).read_bytes()
        hashes[name] = hashlib.sha256(raw).hexdigest()
        return json.loads(raw)

    raw = read("native-raw-actions.json")
    script = read("typed-script.json")
    pairs = read("production-pairs.json")
    boundary = validate_pair_boundary(read("pair-boundary.json"), pairs)
    require(set(pairs["initialStatic"]) == {"default", "type-name"}
            and pairs["initialStatic"].keys() <= pairs["acceptedStatic"].keys(),
            "missing initial production comparison")
    require(pairs["prerequisiteKinds"].keys() == pairs["acceptedStatic"].keys(),
            "missing production prerequisite inventory")
    require(pairs["byMode"].keys() == pairs["acceptedStatic"].keys(),
            "missing static comparison for a parser mode")
    for mode, counts in pairs["acceptedStatic"].items():
        for snapshot in (counts, pairs["initialStatic"].get(mode, {})):
            require(snapshot.keys() <= {"valid", "invalid", "unsupported", "emptyScript"}
                    and all(type(n) is int and n >= 0 for n in snapshot.values()),
                    ("invalid production decision counts", mode))
        require(sum(counts.values()) == pairs["byMode"][mode]["nativeAcceptedTyped"],
                ("unaccounted typed production inputs", mode))
        prerequisites = pairs["prerequisiteKinds"][mode]
        if mode == "type-name":
            require(set(prerequisites) <= {"type-lookup"} and not counts.get("emptyScript", 0),
                    "unexpected type-name prerequisite or empty fragment")
        require(all(kind and type(n) is int and n > 0 for kind, n in prerequisites.items())
                and sum(prerequisites.values()) == counts.get("unsupported", 0),
                ("unaccounted production prerequisites", mode))
        if mode in pairs["initialStatic"]:
            initial = pairs["initialStatic"][mode]
            require(initial.get("unsupported", 0) == 0
                    and counts.get("emptyScript", 0) == initial.get("emptyScript", 0),
                    ("incomplete initial production decisions", mode))
            require(sum(counts.values()) == sum(initial.values()),
                    ("different compact and initial production populations", mode))
    fresh = validate_fresh_replay(read("fresh-static-replay.json"),
                                  pairs["parserSha256"], pairs["postgresSha256"])
    source = read("postgresql-vendored-statements.json")
    modules = read("postgresql-module-functions.json")
    incidence = read("typed-production-incidence.json")
    table = read("create-table-vendored-contracts.json")
    literals = read("select-literal-inputs.json")
    sql = read("sql-source-bodies.json")
    pl = read("plpgsql-source-bodies.json")
    catalog_body_report = read("plpgsql-catalog-bodies.json")
    calls = read("polymorphic-source-calls.json")
    extra_calls = read("sql-additional-invocations.json")
    family_report = read("sql-polymorphic-families.json")
    relation_report = read("initial-relation-audit.json")
    settings = read("vendored-guc-contracts.json")
    progress = read("postgresql-static-progress.json")
    for report in (settings, progress, relation_report):
        require(report["postgresCommit"] == COMMIT and report["serverVersion"] == 160015 and
                report["parserSha256"] == pairs["parserSha256"] and report["postgresSha256"] == pairs["postgresSha256"]
                and report["vendoredReportSha256"] == hashes["postgresql-vendored-statements.json"],
                "mixed static coverage inputs")
    require(progress["plpgsqlReportSha256"] == hashes["plpgsql-source-bodies.json"], "mixed compiler inputs")
    require(progress["sqlReportSha256"] == hashes["sql-source-bodies.json"], "mixed SQL registration inputs")
    require(calls["parserSha256"] == pairs["parserSha256"] and calls["postgresSha256"] == pairs["postgresSha256"]
            and calls["postgresCommit"] == COMMIT and calls["inputsSha256"] ==
            select(hashes, "sql-source-bodies.json", "plpgsql-source-bodies.json"), "mixed invocation reports")
    require(extra_calls["serverVersion"] == 160015 and
            all(extra_calls[k] == calls[k] for k in ("parserSha256", "postgresSha256", "postgresCommit", "inputsSha256")),
            "mixed additional invocation inputs")
    sql_replay, pl_replay = sql["definitionReplay"], pl["nativeDefinitionReplay"]

    require({raw["source_commit"], source["sourceCommit"], incidence["postgresCommit"],
             pairs["postgresqlCommit"], modules["postgresCommit"], table["sourceCommit"], literals["postgresCommit"],
             sql["postgresCommit"], pl["postgresCommit"]} == {COMMIT}, "PostgreSQL source pin changed")
    require({str(r["serverVersion"]) for r in (pairs, incidence, modules, table, literals, sql_replay, pl_replay)}
            == {str(script["server_version_num"])} == {"160015"}, "PostgreSQL version changed")
    require({raw["sha256"]["sqlean"], script["sha256"]["sqlean"], source["sha256"]["binary"],
             incidence["sha256"]["binary"], table["binarySha256"], modules["parserSha256"], literals["parserSha256"],
             sql["binarySha256"], pl["binarySha256"]} == {pairs["parserSha256"]}, "mixed parser binaries")
    require({raw["sha256"]["postgres"], script["sha256"]["postgres"], source["sha256"]["postgres"],
             incidence["sha256"]["postgres"], modules["postgresSha256"], sql_replay["postgresSha256"], pl_replay["postgresSha256"]}
            == {pairs["postgresSha256"]}, "mixed PostgreSQL binaries")
    require(incidence["sha256"]["grammarBinary"] == pairs["grammarSha256"], "mixed grammar binaries")
    require(incidence["sha256"]["inventory"] == pairs["inventorySha256"] == script["inventorySha256"],
            "mixed grammar inventories")
    require(incidence["sha256"]["vendoredReport"] == table["vendoredReportSha256"] == modules["vendoredReportSha256"]
            == hashes["postgresql-vendored-statements.json"], "mixed upstream SQL reports")

    require(modules["inputs"] == {"test_regex": 659, "test_predtest": 74, "check_estimated_rows": 155}
            and modules["descriptorMatches"] == 1776, "incomplete test module replay")
    conversions = Counter(("prepared" if r["nativeSqlstate"] == "00000" else "rejected") + "/" +
                          r["current"]["status"] for r in literals["results"])
    programs = pl["definitions"] + pl["psqlTemplateBodies"]
    concrete = concrete_calls(calls, sql["definitions"], programs)
    concrete["comparison"] = compare_polymorphic_calls(calls["calls"])
    require(concrete["comparison"] == calls["comparison"], "mixed invocation comparison")
    require((len(pl["definitions"]), len(pl["psqlTemplateBodies"])) == (585, 2),
            "unaccounted PL/pgSQL programs")
    check_plpgsql_sources(pl, source)
    bodies = Counter(r["body"] for r in programs)
    require(bodies == {"typed": 585, "typed-body-rejection": 2}, "changed PL/pgSQL body coverage")
    execution = plpgsql_execution(programs, pl_replay)
    initial = check_initial_bodies(pl["definitions"])
    inline_failures = check_inline_failures(pl["definitions"])
    registered_families = check_initial_sql_families(sql)
    require(initial == pl["initialBodyCounts"], "changed initial PL/pgSQL body totals")
    signatures = signature_entries(pl["definitions"])
    composites = composite_entries(pl["definitions"])
    arguments = argument_entries(pl["definitions"])
    installed = installed_entries(pl["definitions"])
    # Preserve occurrence multiplicity. The whole-statement replay, by
    # contrast, counts a given server command just once across locations.
    invocations = [
        {**select(r, "source", "line", "sqlSha256"), **r["initialBodyReplay"]}
        for r in pl["definitions"] if "initialBodyReplay" in r
    ]
    check_decisions(sql["definitions"], sql_replay, None, 434)
    for stage, total in (("create", 505), ("compileInline", 82)):
        check_decisions([r for r in programs if r["nativeDefinition"]["stage"] == stage],
                        pl_replay, stage, total)
    require(not sql_replay["differences"] and not pl_replay["differences"],
            "a canonical spelling changed its creation or compilation outcome")
    comparison = catalog_baseline(source)
    relation_audit = bindings.validate(source, relation_report, hashes["postgresql-vendored-statements.json"])
    earlier_selects = bindings.validate_earlier(source, relation_report)
    withdrawn = withdrawn_bindings(source)
    require(len(withdrawn) == relation_audit["unsupported"], "missing withdrawn decisions")
    family_results = families.validate(sql, family_report, hashes["sql-source-bodies.json"])
    index = definition_index(sql["definitions"], programs)
    bodies_progress = definition_progress(index)
    static_progress = validate_progress(source, progress, sql, pl)
    baseline = SETTING_HOOKS_CHECKS_REFERENCE.read_bytes()
    require(hashlib.sha256(baseline).hexdigest() == SETTING_HOOKS_CHECKS_REFERENCE_SHA256,
            "changed pre-comma-join reference")
    comparison_rows, static_progress["commaJoinRenderings"] = historical_renderings(
        progress["rows"], json.loads(baseline)["rows"], COMMA_JOIN_CHANGES)
    family_contexts = {(r["sqlSha256"], r["source"], r["line"]): r["familyContext"]
                       for r in sql["definitions"] if "familyContext" in r}
    for since, preserved, idx, idx_sha, ref, ref_sha in (
        ("sinceDecember15Static", "preservedDecember15", STATIC_INDEX, STATIC_INDEX_SHA256,
         STATIC_REFERENCE, STATIC_REFERENCE_SHA256),
        ("sinceDecember15Bodies", "preservedDecember15Bodies", BODIES_INDEX, BODIES_INDEX_SHA256,
         BODIES_REFERENCE, BODIES_REFERENCE_SHA256),
        ("sinceDecember15Catalog", "preservedDecember15Catalog", CATALOG_INDEX, CATALOG_INDEX_SHA256,
         CATALOG_REFERENCE, CATALOG_REFERENCE_SHA256),
        ("sinceDecember15Lookups", "preservedDecember15Lookups", LOOKUPS_INDEX, LOOKUPS_INDEX_SHA256,
         LOOKUPS_REFERENCE, LOOKUPS_REFERENCE_SHA256),
        ("sinceDecember15Session", "preservedDecember15Session", SESSION_INDEX, SESSION_INDEX_SHA256,
         SESSION_REFERENCE, SESSION_REFERENCE_SHA256),
        ("sinceDecember15Invocation", "preservedDecember15Invocation", INVOCATION_INDEX, INVOCATION_INDEX_SHA256,
         INVOCATION_REFERENCE, INVOCATION_REFERENCE_SHA256),
        ("sinceDecember15Foreign", "preservedDecember15Foreign", FOREIGN_INDEX, FOREIGN_INDEX_SHA256,
         FOREIGN_REFERENCE, FOREIGN_REFERENCE_SHA256),
        ("sinceDecember15Definitions", "preservedDecember15Definitions", DEFINITIONS_INDEX, DEFINITIONS_INDEX_SHA256,
         DEFINITIONS_REFERENCE, DEFINITIONS_REFERENCE_SHA256),
        ("sinceDecember15Access", "preservedDecember15Access", ACCESS_INDEX, ACCESS_INDEX_SHA256,
         ACCESS_REFERENCE, ACCESS_REFERENCE_SHA256),
        ("sinceDecember15Functions", "preservedDecember15Functions", FUNCTIONS_INDEX, FUNCTIONS_INDEX_SHA256,
         FUNCTIONS_REFERENCE, FUNCTIONS_REFERENCE_SHA256),
        ("sinceDecember15Administration", "preservedDecember15Administration", ADMINISTRATION_INDEX, ADMINISTRATION_INDEX_SHA256,
         ADMINISTRATION_REFERENCE, ADMINISTRATION_REFERENCE_SHA256),
        ("sinceDecember15Expressions", "preservedDecember15Expressions", EXPRESSIONS_INDEX, EXPRESSIONS_INDEX_SHA256,
         EXPRESSIONS_REFERENCE, EXPRESSIONS_REFERENCE_SHA256),
        ("sinceDecember15Declarations", "preservedDecember15Declarations", DECLARATIONS_INDEX, DECLARATIONS_INDEX_SHA256,
         DECLARATIONS_REFERENCE, DECLARATIONS_REFERENCE_SHA256),
        ("sinceDecember15Records", "preservedDecember15Records", RECORDS_INDEX, RECORDS_INDEX_SHA256,
         RECORDS_REFERENCE, RECORDS_REFERENCE_SHA256),
        ("sinceDecember15CatalogTypes", "preservedDecember15CatalogTypes", CATALOG_TYPES_INDEX, CATALOG_TYPES_INDEX_SHA256,
         CATALOG_TYPES_REFERENCE, CATALOG_TYPES_REFERENCE_SHA256),
        ("sinceDecember16Projections", "preservedDecember16Projections", PROJECTIONS_INDEX, PROJECTIONS_INDEX_SHA256,
         PROJECTIONS_REFERENCE, PROJECTIONS_REFERENCE_SHA256),
        ("sinceDecember16Environments", "preservedDecember16Environments", ENVIRONMENTS_INDEX, ENVIRONMENTS_INDEX_SHA256,
         ENVIRONMENTS_REFERENCE, ENVIRONMENTS_REFERENCE_SHA256),
        ("sinceDecember16Conditional", "preservedDecember16Conditional", CONDITIONAL_INDEX, CONDITIONAL_INDEX_SHA256,
         CONDITIONAL_REFERENCE, CONDITIONAL_REFERENCE_SHA256),
        ("sinceDecember16Witnesses", "preservedDecember16Witnesses", WITNESSES_INDEX, WITNESSES_INDEX_SHA256,
         WITNESSES_REFERENCE, WITNESSES_REFERENCE_SHA256),
        ("sinceDecember16Bindings", "preservedDecember16Bindings", BINDINGS_INDEX, BINDINGS_INDEX_SHA256,
         BINDINGS_REFERENCE, BINDINGS_REFERENCE_SHA256),
        ("sinceDecember16Execution", "preservedDecember16Execution", EXECUTION_INDEX, EXECUTION_INDEX_SHA256,
         EXECUTION_REFERENCE, EXECUTION_REFERENCE_SHA256),
        ("sinceDecember16Sessions", "preservedDecember16Sessions", SESSIONS_INDEX, SESSIONS_INDEX_SHA256,
         SESSIONS_REFERENCE, SESSIONS_REFERENCE_SHA256),
        ("sinceDecember16Scope", "preservedDecember16Scope", SCOPE_INDEX, SCOPE_INDEX_SHA256,
         SCOPE_REFERENCE, SCOPE_REFERENCE_SHA256),
        ("sinceDecember16Utilities", "preservedDecember16Utilities", UTILITIES_INDEX, UTILITIES_INDEX_SHA256,
         UTILITIES_REFERENCE, UTILITIES_REFERENCE_SHA256),
        ("sinceDecember16Obligations", "preservedDecember16Obligations", OBLIGATIONS_INDEX, OBLIGATIONS_INDEX_SHA256,
         OBLIGATIONS_REFERENCE, OBLIGATIONS_REFERENCE_SHA256),
        ("sinceDecember16Entries", "preservedDecember16Entries", ENTRIES_INDEX, ENTRIES_INDEX_SHA256,
         ENTRIES_REFERENCE, ENTRIES_REFERENCE_SHA256),
        ("sinceDecember16Fixtures", "preservedDecember16Fixtures", FIXTURES_INDEX, FIXTURES_INDEX_SHA256,
         FIXTURES_REFERENCE, FIXTURES_REFERENCE_SHA256),
        ("sinceDecember16Batches", "preservedDecember16Batches", BATCHES_INDEX, BATCHES_INDEX_SHA256,
         BATCHES_REFERENCE, BATCHES_REFERENCE_SHA256),
        ("sinceDecember16Calls", "preservedDecember16Calls", CALLS_INDEX, CALLS_INDEX_SHA256,
         CALLS_REFERENCE, CALLS_REFERENCE_SHA256),
        ("sinceDecember16Actuals", "preservedDecember16Actuals", ACTUALS_INDEX, ACTUALS_INDEX_SHA256,
         ACTUALS_REFERENCE, ACTUALS_REFERENCE_SHA256),
        ("sinceDecember16Sessionsql", "preservedDecember16Sessionsql", SESSIONSQL_INDEX, SESSIONSQL_INDEX_SHA256,
         SESSIONSQL_REFERENCE, SESSIONSQL_REFERENCE_SHA256),
        ("sinceDecember16Triggers", "preservedDecember16Triggers", TRIGGERS_INDEX, TRIGGERS_INDEX_SHA256,
         TRIGGERS_REFERENCE, TRIGGERS_REFERENCE_SHA256),
        ("sinceDecember16Overloads", "preservedDecember16Overloads", OVERLOADS_INDEX, OVERLOADS_INDEX_SHA256,
         OVERLOADS_REFERENCE, OVERLOADS_REFERENCE_SHA256),
        ("sinceDecember16Lookups", "preservedDecember16Lookups", ROUTINE_LOOKUPS_INDEX, ROUTINE_LOOKUPS_INDEX_SHA256,
         ROUTINE_LOOKUPS_REFERENCE, ROUTINE_LOOKUPS_REFERENCE_SHA256),
        ("sinceDecember16Contexts", "preservedDecember16Contexts", CONTEXTS_INDEX, CONTEXTS_INDEX_SHA256,
         CONTEXTS_REFERENCE, CONTEXTS_REFERENCE_SHA256),
        ("sinceDecember16Namespaces", "preservedDecember16Namespaces", NAMESPACES_INDEX, NAMESPACES_INDEX_SHA256,
         NAMESPACES_REFERENCE, NAMESPACES_REFERENCE_SHA256),
        ("sinceDecember19Domains", "preservedDecember19Domains", DOMAINS_INDEX, DOMAINS_INDEX_SHA256,
         DOMAINS_REFERENCE, DOMAINS_REFERENCE_SHA256),
        ("sinceDecember19Rows", "preservedDecember19Rows", ROWS_INDEX, ROWS_INDEX_SHA256,
         ROWS_REFERENCE, ROWS_REFERENCE_SHA256),
        ("sinceDecember19Locals", "preservedDecember19Locals", LOCALS_INDEX, LOCALS_INDEX_SHA256,
         LOCALS_REFERENCE, LOCALS_REFERENCE_SHA256),
        ("sinceDecember19Types", "preservedDecember19Types", TYPE_NAMES_INDEX, TYPE_NAMES_INDEX_SHA256,
         TYPE_NAMES_REFERENCE, TYPE_NAMES_REFERENCE_SHA256),
        ("sinceDecember19Settings", "preservedDecember19Settings", RELSET_INDEX, RELSET_INDEX_SHA256,
         RELSET_REFERENCE, RELSET_REFERENCE_SHA256),
        ("sinceDecember19Renames", "preservedDecember19Renames", RENAME_CHECKS_INDEX, RENAME_CHECKS_INDEX_SHA256,
         RENAME_CHECKS_REFERENCE, RENAME_CHECKS_REFERENCE_SHA256),
        ("sinceDecember19Privileges", "preservedDecember19Privileges", PRIV_CHECKS_INDEX, PRIV_CHECKS_INDEX_SHA256,
         PRIV_CHECKS_REFERENCE, PRIV_CHECKS_REFERENCE_SHA256),
        ("sinceDecember19Lookups", "preservedDecember19Lookups", LOOKUP_CHECKS_INDEX, LOOKUP_CHECKS_INDEX_SHA256,
         LOOKUP_CHECKS_REFERENCE, LOOKUP_CHECKS_REFERENCE_SHA256),
        ("sinceDecember19Registrations", "preservedDecember19Registrations", REGISTRATION_CHECKS_INDEX, REGISTRATION_CHECKS_INDEX_SHA256,
         REGISTRATION_CHECKS_REFERENCE, REGISTRATION_CHECKS_REFERENCE_SHA256),
        ("sinceDecember21RoutineInputs", "preservedDecember21RoutineInputs", ROUTINE_INPUTS_INDEX, ROUTINE_INPUTS_INDEX_SHA256,
         ROUTINE_INPUTS_REFERENCE, ROUTINE_INPUTS_REFERENCE_SHA256),
        ("sinceDecember21Bindings", "preservedDecember21Bindings", BINDINGS_CHECKS_INDEX, BINDINGS_CHECKS_INDEX_SHA256,
         BINDINGS_CHECKS_REFERENCE, BINDINGS_CHECKS_REFERENCE_SHA256),
        ("sinceDecember21Transitions", "preservedDecember21Transitions", TRANSITIONS_CHECKS_INDEX, TRANSITIONS_CHECKS_INDEX_SHA256,
         TRANSITIONS_CHECKS_REFERENCE, TRANSITIONS_CHECKS_REFERENCE_SHA256),
        ("sinceDecember21Identities", "preservedDecember21Identities", IDENTITIES_CHECKS_INDEX, IDENTITIES_CHECKS_INDEX_SHA256,
         IDENTITIES_CHECKS_REFERENCE, IDENTITIES_CHECKS_REFERENCE_SHA256),
        ("sinceDecember21Resolutions", "preservedDecember21Resolutions", RESOLUTIONS_CHECKS_INDEX, RESOLUTIONS_CHECKS_INDEX_SHA256,
         RESOLUTIONS_CHECKS_REFERENCE, RESOLUTIONS_CHECKS_REFERENCE_SHA256),
        ("sinceDecember21Attributes", "preservedDecember21Attributes", ATTRIBUTES_CHECKS_INDEX, ATTRIBUTES_CHECKS_INDEX_SHA256,
         ATTRIBUTES_CHECKS_REFERENCE, ATTRIBUTES_CHECKS_REFERENCE_SHA256),
        ("sinceDecember21Portals", "preservedDecember21Portals", PORTALS_CHECKS_INDEX, PORTALS_CHECKS_INDEX_SHA256,
         PORTALS_CHECKS_REFERENCE, PORTALS_CHECKS_REFERENCE_SHA256),
        ("sinceDecember21Compilation", "preservedDecember21Compilation", COMPILATION_CHECKS_INDEX, COMPILATION_CHECKS_INDEX_SHA256,
         COMPILATION_CHECKS_REFERENCE, COMPILATION_CHECKS_REFERENCE_SHA256),
        ("sinceDecember21Literals", "preservedDecember21Literals", LITERALS_CHECKS_INDEX, LITERALS_CHECKS_INDEX_SHA256,
         LITERALS_CHECKS_REFERENCE, LITERALS_CHECKS_REFERENCE_SHA256),
        ("sinceDecember21Destinations", "preservedDecember21Destinations", DESTINATIONS_CHECKS_INDEX, DESTINATIONS_CHECKS_INDEX_SHA256,
         DESTINATIONS_CHECKS_REFERENCE, DESTINATIONS_CHECKS_REFERENCE_SHA256),
        ("sinceDecember21Registrations", "preservedDecember21Registrations", REGISTRATIONS_CHECKS_INDEX, REGISTRATIONS_CHECKS_INDEX_SHA256,
         REGISTRATIONS_CHECKS_REFERENCE, REGISTRATIONS_CHECKS_REFERENCE_SHA256),
        ("sinceDecember21Execution", "preservedDecember21Execution", EXECUTION_CHECKS_INDEX, EXECUTION_CHECKS_INDEX_SHA256,
         EXECUTION_CHECKS_REFERENCE, EXECUTION_CHECKS_REFERENCE_SHA256),
        ("sinceDecember21TypePaths", "preservedDecember21TypePaths", TYPE_PATHS_CHECKS_INDEX, TYPE_PATHS_CHECKS_INDEX_SHA256,
         TYPE_PATHS_CHECKS_REFERENCE, TYPE_PATHS_CHECKS_REFERENCE_SHA256),
        ("sinceDecember21ObjectPaths", "preservedDecember21ObjectPaths", OBJECT_PATHS_CHECKS_INDEX, OBJECT_PATHS_CHECKS_INDEX_SHA256,
         OBJECT_PATHS_CHECKS_REFERENCE, OBJECT_PATHS_CHECKS_REFERENCE_SHA256),
        ("sinceDecember21Dependencies", "preservedDecember21Dependencies", DEPENDENCIES_CHECKS_INDEX, DEPENDENCIES_CHECKS_INDEX_SHA256,
         DEPENDENCIES_CHECKS_REFERENCE, DEPENDENCIES_CHECKS_REFERENCE_SHA256),
        ("sinceDecember21Relocations", "preservedDecember21Relocations", RELOCATIONS_CHECKS_INDEX, RELOCATIONS_CHECKS_INDEX_SHA256,
         RELOCATIONS_CHECKS_REFERENCE, RELOCATIONS_CHECKS_REFERENCE_SHA256),
        ("sinceDecember21RoutineLookup", "preservedDecember21RoutineLookup", ROUTINE_LOOKUP_CHECKS_INDEX, ROUTINE_LOOKUP_CHECKS_INDEX_SHA256,
         ROUTINE_LOOKUP_CHECKS_REFERENCE, ROUTINE_LOOKUP_CHECKS_REFERENCE_SHA256),
        ("sinceDecember21SessionActions", "preservedDecember21SessionActions", SESSION_ACTIONS_CHECKS_INDEX, SESSION_ACTIONS_CHECKS_INDEX_SHA256,
         SESSION_ACTIONS_CHECKS_REFERENCE, SESSION_ACTIONS_CHECKS_REFERENCE_SHA256),
        ("sinceDecember21StockSettings", "preservedDecember21StockSettings", STOCK_SETTINGS_CHECKS_INDEX, STOCK_SETTINGS_CHECKS_INDEX_SHA256,
         STOCK_SETTINGS_CHECKS_REFERENCE, STOCK_SETTINGS_CHECKS_REFERENCE_SHA256),
        ("sinceDecember22StockValues", "preservedDecember22StockValues", STOCK_VALUES_CHECKS_INDEX, STOCK_VALUES_CHECKS_INDEX_SHA256,
         STOCK_VALUES_CHECKS_REFERENCE, STOCK_VALUES_CHECKS_REFERENCE_SHA256),
        ("sinceDecember22TransactionModes", "preservedDecember22TransactionModes", TRANSACTION_MODES_CHECKS_INDEX, TRANSACTION_MODES_CHECKS_INDEX_SHA256,
         TRANSACTION_MODES_CHECKS_REFERENCE, TRANSACTION_MODES_CHECKS_REFERENCE_SHA256),
        ("sinceDecember22IdentityActions", "preservedDecember22IdentityActions", IDENTITY_ACTIONS_CHECKS_INDEX, IDENTITY_ACTIONS_CHECKS_INDEX_SHA256,
         IDENTITY_ACTIONS_CHECKS_REFERENCE, IDENTITY_ACTIONS_CHECKS_REFERENCE_SHA256),
        ("sinceDecember22TransactionControl", "preservedDecember22TransactionControl", TRANSACTION_CONTROL_CHECKS_INDEX, TRANSACTION_CONTROL_CHECKS_INDEX_SHA256,
         TRANSACTION_CONTROL_CHECKS_REFERENCE, TRANSACTION_CONTROL_CHECKS_REFERENCE_SHA256),
        ("sinceDecember22CursorSessions", "preservedDecember22CursorSessions", CURSOR_SESSIONS_CHECKS_INDEX, CURSOR_SESSIONS_CHECKS_INDEX_SHA256,
         CURSOR_SESSIONS_CHECKS_REFERENCE, CURSOR_SESSIONS_CHECKS_REFERENCE_SHA256),
        ("sinceDecember22SystemTypes", "preservedDecember22SystemTypes", SYSTEM_TYPES_CHECKS_INDEX, SYSTEM_TYPES_CHECKS_INDEX_SHA256,
         SYSTEM_TYPES_CHECKS_REFERENCE, SYSTEM_TYPES_CHECKS_REFERENCE_SHA256),
        ("sinceDecember22RoleBooleans", "preservedDecember22RoleBooleans", ROLE_BOOLEANS_CHECKS_INDEX, ROLE_BOOLEANS_CHECKS_INDEX_SHA256,
         ROLE_BOOLEANS_CHECKS_REFERENCE, ROLE_BOOLEANS_CHECKS_REFERENCE_SHA256),
        ("sinceDecember22CursorCardinality", "preservedDecember22CursorCardinality", CURSOR_CARDINALITY_CHECKS_INDEX, CURSOR_CARDINALITY_CHECKS_INDEX_SHA256,
         CURSOR_CARDINALITY_CHECKS_REFERENCE, CURSOR_CARDINALITY_CHECKS_REFERENCE_SHA256),
        ("sinceDecember22FixedSettings", "preservedDecember22FixedSettings", FIXED_SETTINGS_CHECKS_INDEX, FIXED_SETTINGS_CHECKS_INDEX_SHA256,
         FIXED_SETTINGS_CHECKS_REFERENCE, FIXED_SETTINGS_CHECKS_REFERENCE_SHA256),
        ("sinceDecember22RoleEnums", "preservedDecember22RoleEnums", ROLE_ENUMS_CHECKS_INDEX, ROLE_ENUMS_CHECKS_INDEX_SHA256,
         ROLE_ENUMS_CHECKS_REFERENCE, ROLE_ENUMS_CHECKS_REFERENCE_SHA256),
        ("sinceDecember22ClientEncoding", "preservedDecember22ClientEncoding", CLIENT_ENCODING_CHECKS_INDEX, CLIENT_ENCODING_CHECKS_INDEX_SHA256,
         CLIENT_ENCODING_CHECKS_REFERENCE, CLIENT_ENCODING_CHECKS_REFERENCE_SHA256),
        ("sinceDecember22RoleNumbers", "preservedDecember22RoleNumbers", ROLE_NUMBERS_CHECKS_INDEX, ROLE_NUMBERS_CHECKS_INDEX_SHA256,
         ROLE_NUMBERS_CHECKS_REFERENCE, ROLE_NUMBERS_CHECKS_REFERENCE_SHA256),
        ("sinceDecember22MembershipIdentities", "preservedDecember22MembershipIdentities", MEMBERSHIP_IDENTITIES_CHECKS_INDEX, MEMBERSHIP_IDENTITIES_CHECKS_INDEX_SHA256,
         MEMBERSHIP_IDENTITIES_CHECKS_REFERENCE, MEMBERSHIP_IDENTITIES_CHECKS_REFERENCE_SHA256),
        ("sinceDecember22TimeZoneOffsets", "preservedDecember22TimeZoneOffsets", TIME_ZONE_OFFSETS_CHECKS_INDEX, TIME_ZONE_OFFSETS_CHECKS_INDEX_SHA256,
         TIME_ZONE_OFFSETS_CHECKS_REFERENCE, TIME_ZONE_OFFSETS_CHECKS_REFERENCE_SHA256),
        ("sinceDecember22RunningModes", "preservedDecember22RunningModes", RUNNING_MODES_CHECKS_INDEX, RUNNING_MODES_CHECKS_INDEX_SHA256,
         RUNNING_MODES_CHECKS_REFERENCE, RUNNING_MODES_CHECKS_REFERENCE_SHA256),
        ("sinceDecember22SettingHooks", "preservedDecember22SettingHooks", SETTING_HOOKS_CHECKS_INDEX, SETTING_HOOKS_CHECKS_INDEX_SHA256,
         SETTING_HOOKS_CHECKS_REFERENCE, SETTING_HOOKS_CHECKS_REFERENCE_SHA256),
    ):
        latest = definition_progress(index, reference=idx, reference_sha=idx_sha)
        bodies_progress[since] = select(latest, "priorIndexSha256", "transitions")
        static_progress[preserved] = preserve_static_cases(
            comparison_rows, reference=ref, reference_sha=ref_sha, family_contexts=family_contexts)
        old_keys = {r["sqlSha256"] for r in json.loads(ref.read_bytes())["rows"]}
        static_progress[since] = Counter(
            "/".join((r["node"], r["status"], r["sourceSqlstate"]))
            for r in progress["rows"] if r["sqlSha256"] not in old_keys)
    sessions = session_settings(source, settings)
    pending, pending_counts = open_obligations(source, sql, pl)
    supplied_bodies = catalog_bodies.validate(pl, catalog_body_report)
    conditions = conditional_bodies(pending, sql, pl)
    # Earlier reports kept every SQL family open. Conditional certificates
    # retain the unbound callers but no longer belong to the open body index.
    certified = sum("familyContext" in row for row in sql["definitions"])
    require(family_results["occurrences"] == family_results["symbolicBodies"] == registered_families
            and registered_families == certified + pending_counts["sql-body"]
            and conditions["stages"]["after-binding"] == pending_counts["sql-body"]
            and family_results["symbolicBodyCalls"] == family_results["validDecisions"],
            "incomplete polymorphic body value coverage")
    compiled = []
    for row in pl["definitions"]:
        key = row["source"], row["line"]
        if key in delayed.CASES:
            delayed.verify_row(key, row)
            compiled.append({**select(row, "source", "line", "sqlSha256"),
                             "canonicalSha256": row["nativeDefinition"]["canonicalSha256"],
                             "failure": row["initialBodyContract"]["source"]["compileFailure"]})
    require(len(compiled) == len(delayed.CASES)
            and supplied_bodies["independentBody"]["occurrences"] ==
                pending_counts["plpgsql-body"] + len(compiled) + len(signatures) + len(composites)
                + len(arguments) + len(installed)
            and pending_counts["plpgsql-body"] == sum(
                n for stage, n in conditions["stages"].items() if stage != "after-binding"),
            "incomplete PL/pgSQL compiler or entry evidence")
    if open_path is not None:
        open_path.write_bytes(pending)
    if index_path is not None:
        index_path.write_bytes(index)
    return {
        "definitionIndexSha256": hashlib.sha256(index).hexdigest(),
        "openObligations": {"sha256": hashlib.sha256(pending).hexdigest(), "populations": pending_counts,
                            "sinceDecember15Definitions": prior_obligations(pending, withdrawn=withdrawn),
                            "sinceDecember15Access": prior_obligations(
                                pending, ACCESS_OPEN, ACCESS_OPEN_SHA256, withdrawn=withdrawn),
                            "sinceDecember15Functions": prior_obligations(
                                pending, FUNCTIONS_OPEN, FUNCTIONS_OPEN_SHA256),
                            "sinceDecember15Administration": prior_obligations(
                                pending, ADMINISTRATION_OPEN, ADMINISTRATION_OPEN_SHA256),
                            "sinceDecember15Expressions": prior_obligations(
                                pending, EXPRESSIONS_OPEN, EXPRESSIONS_OPEN_SHA256),
                            "sinceDecember15Declarations": prior_obligations(
                                pending, DECLARATIONS_OPEN, DECLARATIONS_OPEN_SHA256),
                            "sinceDecember15Records": prior_obligations(
                                pending, RECORDS_OPEN, RECORDS_OPEN_SHA256),
                            "sinceDecember15CatalogTypes": prior_obligations(
                                pending, CATALOG_TYPES_OPEN, CATALOG_TYPES_OPEN_SHA256),
                            "sinceDecember16Projections": prior_obligations(
                                pending, PROJECTIONS_OPEN, PROJECTIONS_OPEN_SHA256),
                            "sinceDecember16Environments": prior_obligations(
                                pending, ENVIRONMENTS_OPEN, ENVIRONMENTS_OPEN_SHA256),
                            "sinceDecember16Conditional": prior_obligations(
                                pending, CONDITIONAL_OPEN, CONDITIONAL_OPEN_SHA256),
                            "sinceDecember16Witnesses": prior_obligations(
                                pending, WITNESSES_OPEN, WITNESSES_OPEN_SHA256),
                            "sinceDecember16Bindings": prior_obligations(
                                pending, BINDINGS_OPEN, BINDINGS_OPEN_SHA256),
                            "sinceDecember16Execution": prior_obligations(
                                pending, EXECUTION_OPEN, EXECUTION_OPEN_SHA256),
                            "sinceDecember16Sessions": prior_obligations(
                                pending, SESSIONS_OPEN, SESSIONS_OPEN_SHA256),
                            "sinceDecember16Scope": prior_obligations(
                                pending, SCOPE_OPEN, SCOPE_OPEN_SHA256),
                            "sinceDecember16Utilities": prior_obligations(
                                pending, UTILITIES_OPEN, UTILITIES_OPEN_SHA256),
                            "sinceDecember16Obligations": prior_obligations(
                                pending, OBLIGATIONS_OPEN, OBLIGATIONS_OPEN_SHA256),
                            "sinceDecember16Entries": prior_obligations(
                                pending, ENTRIES_OPEN, ENTRIES_OPEN_SHA256),
                            "sinceDecember16Fixtures": prior_obligations(
                                pending, FIXTURES_OPEN, FIXTURES_OPEN_SHA256),
                            "sinceDecember16Batches": prior_obligations(
                                pending, BATCHES_OPEN, BATCHES_OPEN_SHA256),
                            "sinceDecember16Calls": prior_obligations(
                                pending, CALLS_OPEN, CALLS_OPEN_SHA256),
                            "sinceDecember16Actuals": prior_obligations(
                                pending, ACTUALS_OPEN, ACTUALS_OPEN_SHA256),
                            "sinceDecember16Sessionsql": prior_obligations(
                                pending, SESSIONSQL_OPEN, SESSIONSQL_OPEN_SHA256),
                            "sinceDecember16Triggers": prior_obligations(
                                pending, TRIGGERS_OPEN, TRIGGERS_OPEN_SHA256),
                            "sinceDecember16Overloads": prior_obligations(
                                pending, OVERLOADS_OPEN, OVERLOADS_OPEN_SHA256),
                            "sinceDecember16Lookups": prior_obligations(
                                pending, ROUTINE_LOOKUPS_OPEN, ROUTINE_LOOKUPS_OPEN_SHA256),
                            "sinceDecember16Contexts": prior_obligations(
                                pending, CONTEXTS_OPEN, CONTEXTS_OPEN_SHA256),
                            "sinceDecember16Namespaces": prior_obligations(
                                pending, NAMESPACES_OPEN, NAMESPACES_OPEN_SHA256),
                            "sinceDecember19Domains": prior_obligations(
                                pending, DOMAINS_OPEN, DOMAINS_OPEN_SHA256),
                            "sinceDecember19Rows": prior_obligations(
                                pending, ROWS_OPEN, ROWS_OPEN_SHA256),
                            "sinceDecember19Locals": prior_obligations(
                                pending, LOCALS_OPEN, LOCALS_OPEN_SHA256),
                            "sinceDecember19Types": prior_obligations(
                                pending, TYPE_NAMES_OPEN, TYPE_NAMES_OPEN_SHA256),
                            "sinceDecember19Settings": prior_obligations(
                                pending, RELSET_OPEN, RELSET_OPEN_SHA256),
                            "sinceDecember19Renames": prior_obligations(
                                pending, RENAME_CHECKS_OPEN, RENAME_CHECKS_OPEN_SHA256),
                            "sinceDecember19Privileges": prior_obligations(
                                pending, PRIV_CHECKS_OPEN, PRIV_CHECKS_OPEN_SHA256),
                            "sinceDecember19Lookups": prior_obligations(
                                pending, LOOKUP_CHECKS_OPEN, LOOKUP_CHECKS_OPEN_SHA256),
                            "sinceDecember19Registrations": prior_obligations(
                                pending, REGISTRATION_CHECKS_OPEN, REGISTRATION_CHECKS_OPEN_SHA256),
                            "sinceDecember21RoutineInputs": prior_obligations(
                                pending, ROUTINE_INPUTS_OPEN, ROUTINE_INPUTS_OPEN_SHA256),
                            "sinceDecember21Bindings": prior_obligations(
                                pending, BINDINGS_CHECKS_OPEN, BINDINGS_CHECKS_OPEN_SHA256),
                            "sinceDecember21Transitions": prior_obligations(
                                pending, TRANSITIONS_CHECKS_OPEN, TRANSITIONS_CHECKS_OPEN_SHA256),
                            "sinceDecember21Identities": prior_obligations(
                                pending, IDENTITIES_CHECKS_OPEN, IDENTITIES_CHECKS_OPEN_SHA256),
                            "sinceDecember21Resolutions": prior_obligations(
                                pending, RESOLUTIONS_CHECKS_OPEN, RESOLUTIONS_CHECKS_OPEN_SHA256),
                            "sinceDecember21Attributes": prior_obligations(
                                pending, ATTRIBUTES_CHECKS_OPEN, ATTRIBUTES_CHECKS_OPEN_SHA256),
                            "sinceDecember21Portals": prior_obligations(
                                pending, PORTALS_CHECKS_OPEN, PORTALS_CHECKS_OPEN_SHA256),
                            "sinceDecember21Compilation": prior_obligations(
                                pending, COMPILATION_CHECKS_OPEN, COMPILATION_CHECKS_OPEN_SHA256),
                            "sinceDecember21Literals": prior_obligations(
                                pending, LITERALS_CHECKS_OPEN, LITERALS_CHECKS_OPEN_SHA256),
                            "sinceDecember21Destinations": prior_obligations(
                                pending, DESTINATIONS_CHECKS_OPEN, DESTINATIONS_CHECKS_OPEN_SHA256),
                            "sinceDecember21Registrations": prior_obligations(
                                pending, REGISTRATIONS_CHECKS_OPEN, REGISTRATIONS_CHECKS_OPEN_SHA256),
                            "sinceDecember21Execution": prior_obligations(
                                pending, EXECUTION_CHECKS_OPEN, EXECUTION_CHECKS_OPEN_SHA256),
                            "sinceDecember21TypePaths": prior_obligations(
                                pending, TYPE_PATHS_CHECKS_OPEN, TYPE_PATHS_CHECKS_OPEN_SHA256),
                            "sinceDecember21ObjectPaths": prior_obligations(
                                pending, OBJECT_PATHS_CHECKS_OPEN, OBJECT_PATHS_CHECKS_OPEN_SHA256),
                            "sinceDecember21Dependencies": prior_obligations(
                                pending, DEPENDENCIES_CHECKS_OPEN, DEPENDENCIES_CHECKS_OPEN_SHA256),
                            "sinceDecember21Relocations": prior_obligations(
                                pending, RELOCATIONS_CHECKS_OPEN, RELOCATIONS_CHECKS_OPEN_SHA256),
                            "sinceDecember21RoutineLookup": prior_obligations(
                                pending, ROUTINE_LOOKUP_CHECKS_OPEN, ROUTINE_LOOKUP_CHECKS_OPEN_SHA256),
                            "sinceDecember21SessionActions": prior_obligations(
                                pending, SESSION_ACTIONS_CHECKS_OPEN, SESSION_ACTIONS_CHECKS_OPEN_SHA256),
                            "sinceDecember21StockSettings": prior_obligations(
                                pending, STOCK_SETTINGS_CHECKS_OPEN, STOCK_SETTINGS_CHECKS_OPEN_SHA256),
                            "sinceDecember22StockValues": prior_obligations(
                                pending, STOCK_VALUES_CHECKS_OPEN, STOCK_VALUES_CHECKS_OPEN_SHA256),
                            "sinceDecember22TransactionModes": prior_obligations(
                                pending, TRANSACTION_MODES_CHECKS_OPEN, TRANSACTION_MODES_CHECKS_OPEN_SHA256),
                            "sinceDecember22IdentityActions": prior_obligations(
                                pending, IDENTITY_ACTIONS_CHECKS_OPEN, IDENTITY_ACTIONS_CHECKS_OPEN_SHA256),
                            "sinceDecember22TransactionControl": prior_obligations(
                                pending, TRANSACTION_CONTROL_CHECKS_OPEN, TRANSACTION_CONTROL_CHECKS_OPEN_SHA256),
                            "sinceDecember22CursorSessions": prior_obligations(
                                pending, CURSOR_SESSIONS_CHECKS_OPEN, CURSOR_SESSIONS_CHECKS_OPEN_SHA256),
                            "sinceDecember22SystemTypes": prior_obligations(
                                pending, SYSTEM_TYPES_CHECKS_OPEN, SYSTEM_TYPES_CHECKS_OPEN_SHA256),
                            "sinceDecember22RoleBooleans": prior_obligations(
                                pending, ROLE_BOOLEANS_CHECKS_OPEN, ROLE_BOOLEANS_CHECKS_OPEN_SHA256),
                            "sinceDecember22CursorCardinality": prior_obligations(
                                pending, CURSOR_CARDINALITY_CHECKS_OPEN, CURSOR_CARDINALITY_CHECKS_OPEN_SHA256),
                            "sinceDecember22FixedSettings": prior_obligations(
                                pending, FIXED_SETTINGS_CHECKS_OPEN, FIXED_SETTINGS_CHECKS_OPEN_SHA256),
                            "sinceDecember22RoleEnums": prior_obligations(
                                pending, ROLE_ENUMS_CHECKS_OPEN, ROLE_ENUMS_CHECKS_OPEN_SHA256),
                            "sinceDecember22ClientEncoding": prior_obligations(
                                pending, CLIENT_ENCODING_CHECKS_OPEN, CLIENT_ENCODING_CHECKS_OPEN_SHA256),
                            "sinceDecember22RoleNumbers": prior_obligations(
                                pending, ROLE_NUMBERS_CHECKS_OPEN, ROLE_NUMBERS_CHECKS_OPEN_SHA256),
                            "sinceDecember22MembershipIdentities": prior_obligations(
                                pending, MEMBERSHIP_IDENTITIES_CHECKS_OPEN, MEMBERSHIP_IDENTITIES_CHECKS_OPEN_SHA256),
                            "sinceDecember22TimeZoneOffsets": prior_obligations(
                                pending, TIME_ZONE_OFFSETS_CHECKS_OPEN, TIME_ZONE_OFFSETS_CHECKS_OPEN_SHA256),
                            "sinceDecember22RunningModes": prior_obligations(
                                pending, RUNNING_MODES_CHECKS_OPEN, RUNNING_MODES_CHECKS_OPEN_SHA256),
                            "sinceDecember22SettingHooks": prior_obligations(
                                pending, SETTING_HOOKS_CHECKS_OPEN, SETTING_HOOKS_CHECKS_OPEN_SHA256)},
        "bodyProgress": bodies_progress, "conditionalBodies": conditions,
        "postgresCommit": COMMIT, "serverVersion": 160015, "parserSha256": pairs["parserSha256"],
        "grammarSha256": pairs["grammarSha256"], "postgresSha256": pairs["postgresSha256"],
        "reportsSha256": hashes,
        "freshStaticReplay": fresh,
        "extendedSqlInvocations": extended.validate_report(
            read("sql-extended-invocations.json"), pairs["parserSha256"], pairs["postgresSha256"]),
        "rawActions": select(raw, "statement_inputs", "distinct_inputs", "outcomes",
                             "positive_contract_disagreements", "source_canonical_sqlstate_differences",
                             "unmatched_contract_rejections", "unrepresented_native_rejection_stages"),
        "typedScripts": script,
        "pairBoundary": boundary,
        "productionPairs": select(pairs, "inputs", "contextualInputs", "targetEdges", "observedEdges",
                                  "observedInTargetContext", "nativeAcceptedEdges", "nativeAcceptedCanonical",
                                  "initialStatic", "acceptedStatic", "initialContext", "initialOutcomesSha256",
                                  "prerequisiteKinds"),
        "incidence": {**select(incidence, "sourceProductions", "sourceReachableProductions",
                               "witnessCount", "productionCounts", "tokenOnlyProduction"),
                      "augmented": select(incidence["augmented"], "vendoredAdditionalProductions",
                                          "adjacentPositiveControls", "nativeAcceptedTypedProductions",
                                          "nativeRejectedProductions")},
        "wholeSource": {"fileCount": len(source["files"]),
                        "initialRelationAudit": relation_audit,
                        "earlierSelects": earlier_selects,
                        "previouslyOpenSelects": bindings.validate_queries(source, relation_report),
                        "emptyCatalogComparison": comparison,
                        "staticProgress": static_progress,
                        "treeEditCategories": source["canonicalTreeEdits"]["categories"],
                        "unsupportedDiagnostics": source["unsupportedDiagnostics"],
                        **select(source, "distinctSql", "sqlOccurrences", "outcomes", "canonicalDifferences",
                                 "equalCanonicalRawTrees", "comparedCanonicalRawTrees",
                                 "nativeAcceptedEmptyCatalogContracts", "checkedRawRejectionContracts",
                                 "unclassifiedRawRejections", "unmatchedRawRejectionContracts")},
        "moduleFunctions": select(modules, "inputs", "emptyCatalog", "descriptorMatches", "sources"),
        "polymorphicCalls": concrete,
        "additionalPolymorphicCalls": additional_calls(extra_calls, calls),
        "polymorphicFamilies": family_results,
        "initialPolymorphicSqlCreations": registered_families,
        **({"initialFamilyContexts": sql["initialFamilyContexts"]} if "initialFamilyContexts" in sql else {}),
        "initialInlineCompilerRejections": inline_failures,
        "sessionSettings": sessions,
        "createTable": select(table, "scenario", "catalogInputs", "preservedDecisions", "dispositions",
                              "generatedIntegerExpressions", "newPartitionCatalogComparisons", "partitionControls",
                              "partitionIndexControls", "partitionIndexSources", "newOrdinaryCatalogComparisons"),
        "selectLiteralInputs": {"registrySha256": literals["registrySha256"], "outcomes": conversions},
        "sql": {**select(sql, "bodies", "emptyCatalogContracts"),
                **select(sql_replay, "sourceSqlstates", "canonicalSqlstates", "differences",
                         "registrationCounts", "registrationControls", "staticComparison", "contractAndNativeCreate")},
        "plpgsql": {"stockRelationCorrections": stock.validate(pl["definitions"]),
                    "bodies": bodies, "emptyCatalogContracts": execution,
                    "explicitCatalogBodies": supplied_bodies,
                    "emptySchemaConditions": empty_schema_conditions(pl),
                    "initialDirectBodyContracts": initial, "initialInvocations": invocations,
                    "preservedDecember15ForeignInvocations": preserve_invocations(invocations),
                    "preservedDecember15DefinitionsInvocations": preserve_invocations(
                        invocations, DEFINITIONS_CHECKPOINT, DEFINITIONS_CHECKPOINT_SHA256),
                    "preservedDecember15AccessInvocations": preserve_invocations(
                        invocations, ACCESS_CHECKPOINT, ACCESS_CHECKPOINT_SHA256),
                    "preservedDecember15FunctionsInvocations": preserve_invocations(
                        invocations, FUNCTIONS_CHECKPOINT, FUNCTIONS_CHECKPOINT_SHA256),
                    "preservedDecember15AdministrationInvocations": preserve_invocations(
                        invocations, ADMINISTRATION_CHECKPOINT, ADMINISTRATION_CHECKPOINT_SHA256),
                    "preservedDecember15ExpressionsInvocations": preserve_invocations(
                        invocations, EXPRESSIONS_CHECKPOINT, EXPRESSIONS_CHECKPOINT_SHA256),
                    "preservedDecember15DeclarationsInvocations": preserve_invocations(
                        invocations, DECLARATIONS_CHECKPOINT, DECLARATIONS_CHECKPOINT_SHA256),
                    "preservedDecember15RecordsInvocations": preserve_invocations(
                        invocations, RECORDS_CHECKPOINT, RECORDS_CHECKPOINT_SHA256),
                    "preservedDecember15CatalogTypesInvocations": preserve_invocations(
                        invocations, CATALOG_TYPES_CHECKPOINT, CATALOG_TYPES_CHECKPOINT_SHA256),
                    "preservedDecember16ProjectionsInvocations": preserve_invocations(
                        invocations, PROJECTIONS_CHECKPOINT, PROJECTIONS_CHECKPOINT_SHA256),
                    "preservedDecember16EnvironmentsInvocations": preserve_invocations(
                        invocations, ENVIRONMENTS_CHECKPOINT, ENVIRONMENTS_CHECKPOINT_SHA256),
                    "preservedDecember16ConditionalInvocations": preserve_invocations(
                        invocations, CONDITIONAL_CHECKPOINT, CONDITIONAL_CHECKPOINT_SHA256),
                    "preservedDecember16WitnessesInvocations": preserve_invocations(
                        invocations, WITNESSES_CHECKPOINT, WITNESSES_CHECKPOINT_SHA256),
                    "preservedDecember16BindingsInvocations": preserve_invocations(
                        invocations, BINDINGS_CHECKPOINT, BINDINGS_CHECKPOINT_SHA256),
                    "preservedDecember16ExecutionInvocations": preserve_invocations(
                        invocations, EXECUTION_CHECKPOINT, EXECUTION_CHECKPOINT_SHA256),
                    "preservedDecember16SessionsInvocations": preserve_invocations(
                        invocations, SESSIONS_CHECKPOINT, SESSIONS_CHECKPOINT_SHA256),
                    "preservedDecember16ScopeInvocations": preserve_invocations(
                        invocations, SCOPE_CHECKPOINT, SCOPE_CHECKPOINT_SHA256),
                    "preservedDecember16UtilitiesInvocations": preserve_invocations(
                        invocations, UTILITIES_CHECKPOINT, UTILITIES_CHECKPOINT_SHA256),
                    "preservedDecember16ObligationsInvocations": preserve_invocations(
                        invocations, OBLIGATIONS_CHECKPOINT, OBLIGATIONS_CHECKPOINT_SHA256),
                    "preservedDecember16EntriesInvocations": preserve_invocations(
                        invocations, ENTRIES_CHECKPOINT, ENTRIES_CHECKPOINT_SHA256),
                    "preservedDecember16FixturesInvocations": preserve_invocations(
                        invocations, FIXTURES_CHECKPOINT, FIXTURES_CHECKPOINT_SHA256),
                    "preservedDecember16BatchesInvocations": preserve_invocations(
                        invocations, BATCHES_CHECKPOINT, BATCHES_CHECKPOINT_SHA256),
                    "preservedDecember16CallsInvocations": preserve_invocations(
                        invocations, CALLS_CHECKPOINT, CALLS_CHECKPOINT_SHA256),
                    "preservedDecember16ActualsInvocations": preserve_invocations(
                        invocations, ACTUALS_CHECKPOINT, ACTUALS_CHECKPOINT_SHA256),
                    "preservedDecember16SessionsqlInvocations": preserve_invocations(
                        invocations, SESSIONSQL_CHECKPOINT, SESSIONSQL_CHECKPOINT_SHA256),
                    "preservedDecember16TriggersInvocations": preserve_invocations(
                        invocations, TRIGGERS_CHECKPOINT, TRIGGERS_CHECKPOINT_SHA256),
                    "preservedDecember16OverloadsInvocations": preserve_invocations(
                        invocations, OVERLOADS_CHECKPOINT, OVERLOADS_CHECKPOINT_SHA256),
                    "preservedDecember16LookupsInvocations": preserve_invocations(
                        invocations, ROUTINE_LOOKUPS_CHECKPOINT, ROUTINE_LOOKUPS_CHECKPOINT_SHA256),
                    "preservedDecember16ContextsInvocations": preserve_invocations(
                        invocations, CONTEXTS_CHECKPOINT, CONTEXTS_CHECKPOINT_SHA256),
                    "preservedDecember16NamespacesInvocations": preserve_invocations(
                        invocations, NAMESPACES_CHECKPOINT, NAMESPACES_CHECKPOINT_SHA256),
                    "preservedDecember19DomainsInvocations": preserve_invocations(
                        invocations, DOMAINS_CHECKPOINT, DOMAINS_CHECKPOINT_SHA256),
                    "preservedDecember19RowsInvocations": preserve_invocations(
                        invocations, ROWS_CHECKPOINT, ROWS_CHECKPOINT_SHA256),
                    "preservedDecember19LocalsInvocations": preserve_invocations(
                        invocations, LOCALS_CHECKPOINT, LOCALS_CHECKPOINT_SHA256),
                    "preservedDecember19TypesInvocations": preserve_invocations(
                        invocations, TYPE_NAMES_CHECKPOINT, TYPE_NAMES_CHECKPOINT_SHA256),
                    "preservedDecember19SettingsInvocations": preserve_invocations(
                        invocations, RELSET_CHECKPOINT, RELSET_CHECKPOINT_SHA256),
                    "preservedDecember19RenamesInvocations": preserve_invocations(
                        invocations, RENAME_CHECKS_CHECKPOINT, RENAME_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember19PrivilegesInvocations": preserve_invocations(
                        invocations, PRIV_CHECKS_CHECKPOINT, PRIV_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember19LookupsInvocations": preserve_invocations(
                        invocations, LOOKUP_CHECKS_CHECKPOINT, LOOKUP_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember19RegistrationsInvocations": preserve_invocations(
                        invocations, REGISTRATION_CHECKS_CHECKPOINT, REGISTRATION_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember21RoutineInputsInvocations": preserve_invocations(
                        invocations, ROUTINE_INPUTS_CHECKPOINT, ROUTINE_INPUTS_CHECKPOINT_SHA256),
                    "preservedDecember21BindingsInvocations": preserve_invocations(
                        invocations, BINDINGS_CHECKS_CHECKPOINT, BINDINGS_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember21TransitionsInvocations": preserve_invocations(
                        invocations, TRANSITIONS_CHECKS_CHECKPOINT, TRANSITIONS_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember21IdentitiesInvocations": preserve_invocations(
                        invocations, IDENTITIES_CHECKS_CHECKPOINT, IDENTITIES_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember21ResolutionsInvocations": preserve_invocations(
                        invocations, RESOLUTIONS_CHECKS_CHECKPOINT, RESOLUTIONS_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember21AttributesInvocations": preserve_invocations(
                        invocations, ATTRIBUTES_CHECKS_CHECKPOINT, ATTRIBUTES_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember21PortalsInvocations": preserve_invocations(
                        invocations, PORTALS_CHECKS_CHECKPOINT, PORTALS_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember21CompilationInvocations": preserve_invocations(
                        invocations, COMPILATION_CHECKS_CHECKPOINT, COMPILATION_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember21LiteralsInvocations": preserve_invocations(
                        invocations, LITERALS_CHECKS_CHECKPOINT, LITERALS_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember21DestinationsInvocations": preserve_invocations(
                        invocations, DESTINATIONS_CHECKS_CHECKPOINT, DESTINATIONS_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember21RegistrationsInvocations": preserve_invocations(
                        invocations, REGISTRATIONS_CHECKS_CHECKPOINT, REGISTRATIONS_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember21ExecutionInvocations": preserve_invocations(
                        invocations, EXECUTION_CHECKS_CHECKPOINT, EXECUTION_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember21TypePathsInvocations": preserve_invocations(
                        invocations, TYPE_PATHS_CHECKS_CHECKPOINT, TYPE_PATHS_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember21ObjectPathsInvocations": preserve_invocations(
                        invocations, OBJECT_PATHS_CHECKS_CHECKPOINT, OBJECT_PATHS_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember21DependenciesInvocations": preserve_invocations(
                        invocations, DEPENDENCIES_CHECKS_CHECKPOINT, DEPENDENCIES_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember21RelocationsInvocations": preserve_invocations(
                        invocations, RELOCATIONS_CHECKS_CHECKPOINT, RELOCATIONS_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember21RoutineLookupInvocations": preserve_invocations(
                        invocations, ROUTINE_LOOKUP_CHECKS_CHECKPOINT, ROUTINE_LOOKUP_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember21SessionActionsInvocations": preserve_invocations(
                        invocations, SESSION_ACTIONS_CHECKS_CHECKPOINT, SESSION_ACTIONS_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember21StockSettingsInvocations": preserve_invocations(
                        invocations, STOCK_SETTINGS_CHECKS_CHECKPOINT, STOCK_SETTINGS_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember22StockValuesInvocations": preserve_invocations(
                        invocations, STOCK_VALUES_CHECKS_CHECKPOINT, STOCK_VALUES_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember22TransactionModesInvocations": preserve_invocations(
                        invocations, TRANSACTION_MODES_CHECKS_CHECKPOINT, TRANSACTION_MODES_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember22IdentityActionsInvocations": preserve_invocations(
                        invocations, IDENTITY_ACTIONS_CHECKS_CHECKPOINT, IDENTITY_ACTIONS_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember22TransactionControlInvocations": preserve_invocations(
                        invocations, TRANSACTION_CONTROL_CHECKS_CHECKPOINT, TRANSACTION_CONTROL_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember22CursorSessionsInvocations": preserve_invocations(
                        invocations, CURSOR_SESSIONS_CHECKS_CHECKPOINT, CURSOR_SESSIONS_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember22SystemTypesInvocations": preserve_invocations(
                        invocations, SYSTEM_TYPES_CHECKS_CHECKPOINT, SYSTEM_TYPES_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember22RoleBooleansInvocations": preserve_invocations(
                        invocations, ROLE_BOOLEANS_CHECKS_CHECKPOINT, ROLE_BOOLEANS_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember22CursorCardinalityInvocations": preserve_invocations(
                        invocations, CURSOR_CARDINALITY_CHECKS_CHECKPOINT, CURSOR_CARDINALITY_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember22FixedSettingsInvocations": preserve_invocations(
                        invocations, FIXED_SETTINGS_CHECKS_CHECKPOINT, FIXED_SETTINGS_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember22RoleEnumsInvocations": preserve_invocations(
                        invocations, ROLE_ENUMS_CHECKS_CHECKPOINT, ROLE_ENUMS_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember22ClientEncodingInvocations": preserve_invocations(
                        invocations, CLIENT_ENCODING_CHECKS_CHECKPOINT, CLIENT_ENCODING_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember22RoleNumbersInvocations": preserve_invocations(
                        invocations, ROLE_NUMBERS_CHECKS_CHECKPOINT, ROLE_NUMBERS_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember22MembershipIdentitiesInvocations": preserve_invocations(
                        invocations, MEMBERSHIP_IDENTITIES_CHECKS_CHECKPOINT, MEMBERSHIP_IDENTITIES_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember22TimeZoneOffsetsInvocations": preserve_invocations(
                        invocations, TIME_ZONE_OFFSETS_CHECKS_CHECKPOINT, TIME_ZONE_OFFSETS_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember22RunningModesInvocations": preserve_invocations(
                        invocations, RUNNING_MODES_CHECKS_CHECKPOINT, RUNNING_MODES_CHECKS_CHECKPOINT_SHA256),
                    "preservedDecember22SettingHooksInvocations": preserve_invocations(
                        invocations, SETTING_HOOKS_CHECKS_CHECKPOINT, SETTING_HOOKS_CHECKS_CHECKPOINT_SHA256),
                    "delayedCompilationFailures": compiled,
                    "signatureEntries": signatures,
                    "compositeReturns": composites,
                    "argumentEntries": arguments,
                    "installedBodies": installed,
                    "pendingInitialBodies": pending_initial_bodies(pl["definitions"]),
                    **select(pl_replay, "sourceSqlstates", "canonicalSqlstates", "differences",
                             "registrationCounts", "registrationComparison", "inlineCompilationCounts",
                             "bodyVsRegistration", "emptyBodyAndNativeCreation", "emptyInlineAndNativeCompilation")},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reports", type=Path, default=Path(".lake"))
    parser.add_argument("--definition-index", type=Path)
    parser.add_argument("--open-index", type=Path)
    args = parser.parse_args()
    print(json.dumps(summarize(args.reports, args.definition_index, args.open_index), indent=2, sort_keys=True))
