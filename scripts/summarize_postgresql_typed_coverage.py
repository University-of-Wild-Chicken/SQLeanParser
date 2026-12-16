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

from check_postgresql_grammar_cli import COMMIT, require
from check_fresh_static_replay import validate_report as validate_fresh_replay
import check_sql_additional_invocations_cli as additional
import check_sql_extended_invocations_cli as extended
import check_sql_polymorphic_families_cli as families
import check_plpgsql_catalog_bodies_cli as catalog_bodies
import check_initial_relation_audit_cli as bindings
import check_initial_pl_stock_relations_cli as stock
from check_polymorphic_source_calls import comparison as compare_polymorphic_calls
from check_initial_pl_bodies_cli import check_replay as check_initial_bodies
from check_initial_pl_inline_cli import check_replay as check_inline_failures
from check_postgresql_static_progress import population, validate as validate_progress
from check_vendored_guc_contracts import (COHORT as SETTINGS_COHORT, CONTROLS as SETTINGS_CONTROLS,
                                          ROLES, baseline as compare_settings, initial_cohort,
                                          supplied_comparison, targets)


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
                     "previousSessionCatalog", "controls", "previousProjection", "hookCatalog"),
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
    """Require one result per deferred polymorphic declaration and both call receipts."""
    expected = {(lang, r["source"], r["line"], r["sqlSha256"])
                for lang, rows in (("sql", declarations), ("plpgsql", programs))
                for r in rows if body_diagnostic(r) == "routine_polymorphic_invocation"}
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


def preserve_static_cases(rows, *, reference=STATIC_REFERENCE, reference_sha=STATIC_REFERENCE_SHA256):
    """Preserve both spellings, native results, descriptors and any invocation receipts."""
    raw = reference.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == reference_sha, "static reference changed")
    current = {r["sqlSha256"]: r for r in rows}
    require(len(current) == len(rows), "duplicate static result")
    prior = json.loads(raw)["rows"]
    for old in prior:
        key = old["sqlSha256"]
        require(key in current and all(current[key].get(k) == v for k, v in old.items()),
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
    deferred_creations = [r for r in sql["definitions"] if "initialCreationContract" in r]
    require(len(deferred_creations) == 90 and all(
        r["contract"] == "unsupported" and r.get("diagnostic") == "routine_polymorphic_invocation" and
        all(r["initialCreationContract"][form]["status"] == "valid" for form in ("source", "canonical"))
        for r in deferred_creations), "changed deferred SQL registration observations")
    require(initial == pl["initialBodyCounts"], "changed initial PL/pgSQL invocation totals")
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
    ):
        latest = definition_progress(index, reference=idx, reference_sha=idx_sha)
        bodies_progress[since] = select(latest, "priorIndexSha256", "transitions")
        static_progress[preserved] = preserve_static_cases(progress["rows"], reference=ref, reference_sha=ref_sha)
        old_keys = {r["sqlSha256"] for r in json.loads(ref.read_bytes())["rows"]}
        static_progress[since] = Counter(
            "/".join((r["node"], r["status"], r["sourceSqlstate"]))
            for r in progress["rows"] if r["sqlSha256"] not in old_keys)
    sessions = session_settings(source, settings)
    pending, pending_counts = open_obligations(source, sql, pl)
    supplied_bodies = catalog_bodies.validate(pl, catalog_body_report)
    conditions = conditional_bodies(pending, sql, pl)
    require(family_results["occurrences"] == family_results["symbolicBodies"] ==
            conditions["stages"]["after-binding"] == pending_counts["sql-body"]
            and family_results["symbolicBodyCalls"] == family_results["validDecisions"],
            "incomplete polymorphic body value coverage")
    require(supplied_bodies["independentBody"]["occurrences"] == pending_counts["plpgsql-body"] ==
            sum(n for stage, n in conditions["stages"].items() if stage != "after-binding"),
            "incomplete PL/pgSQL body conditions")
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
                                pending, CONTEXTS_OPEN, CONTEXTS_OPEN_SHA256)},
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
        "productionPairs": select(pairs, "inputs", "contextualInputs", "targetEdges", "observedEdges",
                                  "observedInTargetContext", "nativeAcceptedEdges", "nativeAcceptedCanonical",
                                  "initialStatic", "acceptedStatic", "initialContext", "initialOutcomesSha256"),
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
        "initialPolymorphicSqlCreations": len(deferred_creations),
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
