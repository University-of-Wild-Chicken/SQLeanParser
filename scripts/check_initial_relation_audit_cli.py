#!/usr/bin/env python3
"""Replay the frozen generic relation-binding cohort with Parse and Describe only.

Each character in acceptedBySourceHash denotes an accepted query, sorted by
the SHA256 of its exact source text. Dots are out of scope. The other symbols
select the prior profile. observationIds indexes the deduplicated PostgreSQL
results in selected order. Both spellings gave the same native observation in
the original audit. Bind the rendering separately before contacting PostgreSQL.
"""
import argparse
import csv
import io
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import subprocess

from audit_application_contracts import observe, same_type
from check_assurance_cli import ASSURANCE, EXE, EXIT_CODES, ROOT
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import COMMIT, require, strict_json
from check_postgresql_raw_actions_cli import digest

REGISTRY = ROOT / "fixtures/statement_families/postgresql-2026-12-15-bindings.json"
REFERENCE = "dacbdad7ffcd00b3368a980156c9344e9ee2c1ba82170498c8df380c8d4722d7"
NATIVE = {"42P01": 3625, "00000": 313, "42704": 19, "42883": 12, "42703": 5}
EARLIER = REGISTRY.with_name("postgresql-2026-12-15-earlier-selects.json")
EARLIER_SHA = "edc6265ce239a6e9a5974fc6d96d5d9240b83d1da9141d02eebc581d10fb83aa"

# The frozen inventories predate comma-list rendering. Pin the complete
# ordered source/rendering pairs before live replay, including the unchanged
# pairs. Archived receipts can match only a complete earlier inventory.
BINDING_PAIRS = "333a6b805e091c62233ceeb44f2d08c9e2a02447ba73c1d84caa0c7e518bc8aa"
EARLIER_PAIRS = "2c329b61d120323de4c7e6a3edf1ecca794346222ed8b7e465a94918cef42ed8"


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def snapshot(value):
    return sha(json.dumps(value, sort_keys=True, separators=(",", ":")))


OPEN_INDEX = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-15-functions/open-obligations.tsv"
OPEN_SHA = "6a0fcd157308601e8cfefba83789a25f7d24df970ff7926709e5d59400f8f3c6"
OPEN_NATIVE = "ad44b0df9b398f17faabd70640e400d7fb8d6a14adec323d85091d4e4e36a9d8"
OPEN_LIST_PAIRS = "2cbb94a0333a5185378f35f4f5debbf766c978a8a98562145ef5f721ee6a6b5e"
OPEN_LIST_NATIVE = "8423694b8332813cf1b1363978bc9f04d4e94593d7f8bc5043386fc8ed02b687"


def pair_hash(entries):
    return sha("".join(key + sha(row["canonical"]) for key, row in entries))


def previous_queries(source, *, allow_archived=False):
    """Freeze the last open SELECT cohort independently of current statuses."""
    data = OPEN_INDEX.read_bytes()
    require(hashlib.sha256(data).hexdigest() == OPEN_SHA, "changed previous open index")
    expected = {r["sqlSha256"]: r["canonicalSha256"]
                for r in csv.DictReader(io.StringIO(data.decode()), delimiter="\t")
                if r["population"] == "statement" and r["nodeOrStage"] == "SelectStmt"}
    selected = sorted(((sha(r["sql"]), r) for r in source["rows"]
                       if r["native"] == "accepted" and r["nativeNodeOrState"] == "SelectStmt"
                       and sha(r["sql"]) in expected), key=lambda pair: pair[0])
    require(len(selected) == len(expected) == 1088 and {k for k, _ in selected} == expected.keys() and
            (pair_hash(selected) == OPEN_LIST_PAIRS or
             (allow_archived and {k: sha(r["canonical"]) for k, r in selected} == expected)),
            "changed prior SELECT inputs")
    return selected


def validate_queries(source, report):
    """Keep native outcomes even while the contract defers a query.
    This cohort overlaps the binding audit. Never add its size to coverage.
    """
    entries = previous_queries(source, allow_archived=True)
    native_pin = OPEN_LIST_NATIVE if pair_hash(entries) == OPEN_LIST_PAIRS else OPEN_NATIVE
    results = report["previouslyOpenSelects"]
    require(len(entries) == len(results) and snapshot(results) == native_pin, "changed paired SELECT observations")
    resolved = report.get("resolvedSelects")
    require(isinstance(resolved, dict) and set(resolved) == {
        k for k, r in entries if r["emptyCatalogContract"]["status"] != "unsupported"
    }, "missing or extra public SELECT decisions")
    statuses, pending = Counter(), Counter()
    for (key, row), record in zip(entries, results, strict=True):
        native = record["sourceNative"]
        require(record["sqlSha256"] == key and record["canonicalSha256"] == sha(row["canonical"])
                and native == record["canonicalNative"], ("wrong prior SELECT pair", key))
        contract = row["emptyCatalogContract"]
        check_decision(contract, native, key)
        statuses[contract["status"]] += 1
        if contract["status"] == "unsupported":
            pending[state(native)] += 1
        else:
            forms = resolved[key]
            require(isinstance(forms, dict) and set(forms) == {"source", "canonical"} and
                    forms["source"] == forms["canonical"], ("different public SELECT decisions", key))
            check_tiers(forms["source"], contract, native, True, key)
    return {"resolvedPairs": len(resolved), "priorIndexSha256": OPEN_SHA, "pairsSha256": native_pin, "inputs": len(entries),
            "contracts": statuses, "remainingByNativeSqlstate": pending}


def registry(rows, *, allow_archived=False):
    raw = REGISTRY.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == REFERENCE, "changed prior binding inventory")
    baseline = strict_json(raw)
    records = sorted(((sha(r["sql"]), r) for r in rows if r["native"] == "accepted"), key=lambda p: p[0])
    keys = [k for k, _ in records]
    require(len(keys) == len(set(keys)) and sha("".join(keys)) == baseline["sortedInputHashesSha256"],
            "changed accepted source population")
    ids = iter(i for group in baseline["observationIds"] for i in group)
    selected = {}
    for (key, r), symbol in zip(records, "".join(baseline["acceptedBySourceHash"]), strict=True):
        if symbol == ".":
            continue
        require(r["nativeNodeOrState"] == "SelectStmt" and r["status"] == "typed", ("lost typed query", key))
        prior = {"status": baseline["priorStatus"], "profile": baseline["profiles"][symbol],
                 "code": baseline["priorCode"]}
        selected[key] = (r, prior, baseline["observations"][next(ids)])
    pairs = pair_hash((key, r) for key, (r, _, _) in selected.items())
    require(len(selected) == sum(NATIVE.values()) and next(ids, None) is None and
            (pairs == BINDING_PAIRS or (allow_archived and pairs == baseline["pairHashesSha256"])),
            "changed relation-binding cohort or canonical rendering")
    require(Counter(state(o) for _, _, o in selected.values()) == NATIVE, "changed prior native states")
    return selected


def state(observation):
    return "00000" if observation["status"] == "described" else observation["sqlstate"]


def earlier_selects(rows, *, allow_archived=False):
    """Other previously decided SELECTs outside the December 11 progress replay.

    Reconstruct the eight audited replacements and one refined diagnostic.
    The digest binds the unchanged answers as well as the previous failures.
    """
    raw = EARLIER.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == EARLIER_SHA, "changed earlier SELECT inventory")
    baseline = strict_json(raw)
    records = sorted(((sha(r["sql"]), r) for r in rows if r["native"] == "accepted"), key=lambda p: p[0])
    require(sha("".join(k for k, _ in records)) == baseline["sortedInputHashesSha256"],
            "changed earlier SELECT inputs")
    review, selected = baseline["review"], {}
    for (key, row), symbol in zip(records, "".join(baseline["acceptedBySourceHash"]), strict=True):
        if symbol == ".":
            continue
        require(symbol == "Q" and row["nativeNodeOrState"] == "SelectStmt" and row["status"] == "typed",
                ("lost earlier SELECT", key))
        contract = row["emptyCatalogContract"]
        if key in review:
            native = review[key]["native"]
            check_decision(contract, native, key)
            require(contract["status"] != "unsupported", ("lost corrected SELECT", key))
        prior = review[key]["prior"] if key in review else contract
        if row["sql"] == "select length(42);":
            require(row["canonical"] == 'SELECT "length"(42);' and key not in review and
                    contract == dict(status="invalid", profile="sqlean-basic-select-v0.37",
                                     code="postgresql.42883"), ("length diagnostic drift", key))
            prior = dict(contract, code="function_signature")
        selected[key] = (row, prior)
    pairs = pair_hash((key, r) for key, (r, _) in selected.items())
    require(len(selected) == 2532 and len(review) == 8 and review.keys() <= selected.keys()
            and (pairs == EARLIER_PAIRS or (allow_archived and pairs == baseline["pairHashesSha256"]))
            and snapshot({k: old for k, (_, old) in selected.items()}) == baseline["priorContractsSha256"],
            "changed earlier SELECT population, rendering or prior decision")
    return selected, baseline


def validate_earlier(source, report):
    selected, baseline = earlier_selects(source["rows"], allow_archived=True)
    require(report["earlierRegistrySha256"] == EARLIER_SHA, "mixed earlier SELECT registry")
    observations, counts = {}, Counter()
    for (key, (row, prior)), receipt in zip(selected.items(), report["earlierSelects"], strict=True):
        contract, native = row["emptyCatalogContract"], receipt["sourceNative"]
        require(receipt["sqlSha256"] == key and receipt["canonicalSha256"] == sha(row["canonical"])
                and receipt["canonicalNative"] == native and receipt["contract"] == contract,
                ("changed earlier SELECT receipt", key))
        observations[key] = native
        if key in baseline["review"]:
            require(native == baseline["review"][key]["native"], ("changed corrected result", key))
        if native.get("parameters"):
            # PQprepare infers unspecified parameters. The default contract
            # instead checks the supplied parameter environment, here empty.
            require(contract["status"] == "invalid" and contract["code"] == "parameter_binding",
                    ("unexpected inference context", key))
            counts["needsParameterEnvironment"] += 1
        elif contract["status"] == "valid" or contract.get("code", "").startswith("postgresql."):
            check_decision(contract, native, key)
            counts[contract["status"]] += 1
        else:
            require(contract["status"] == "invalid" and native["status"] == "prepare_error",
                    ("wrong rejection", key))
            counts["genericRejection"] += 1
        check_tiers(receipt["tiers"], contract, native, contract != prior, key)
    require(snapshot(observations) == baseline["nativeResultsSha256"], "changed native SELECT observations")
    return {"reviewed": len(selected), "corrected": len(baseline["review"]), "counts": counts,
            "registrySha256": EARLIER_SHA, "receiptsSha256": snapshot(report["earlierSelects"])}


def cohort(source):
    rows = source["rows"] if isinstance(source, dict) else source
    return {key: r for key, (r, _, _) in registry(rows, allow_archived=True).items()}


def mismatches(rows):
    return {key: obs for key, (_, _, obs) in registry(rows, allow_archived=True).items() if state(obs) != "42P01"}


def check_decision(contract, native, key):
    status = contract["status"]
    code = contract.get("code")
    if status == "unsupported":
        require(code and code != "relation_binding", ("unsupported without an explicit boundary", key, contract))
        return
    if status == "valid":
        require(code is None and native["status"] == "described" and native["parameters"] == [],
                ("false acceptance", key, contract, native))
        return
    require(status == "invalid" and native["status"] == "prepare_error" and
            (code == "postgresql." + native["sqlstate"] or (code == "relation_binding" and state(native) == "42P01")),
            ("wrong relation verdict", key, contract, native))


def tier_result(result):
    return {"status": result["status"], "profile": result["profile"], "assurance": result["assurance"],
            "code": result.get("diagnostic", {}).get("code"), "evidence": result["evidence"],
            "columns": [[col["name"], col["type"]] for col in result.get("outputColumns", [])]}


def check_tiers(tiers, contract, native, changed, key):
    required = {"typed", "contract", "checked"} if changed else {"typed"}
    require(set(tiers) == required, ("missing tier comparison", key))
    status = contract["status"]
    for tier, result in tiers.items():
        checked = tier == "checked"
        expected = {"valid": "checked", "invalid": "rejected"}.get(status, status) if checked else status
        evidence = "checker-acceptance" if checked else "declarative-derivation"
        require(result["assurance"] == ASSURANCE["checked" if checked else "contract"] and
                result["status"] == expected and result["profile"] == contract["profile"] and
                result["code"] == contract.get("code") and
                result["evidence"] == (evidence if status == "valid" else "none"),
                ("inconsistent public assurance", key, tier, result, contract))
        columns = result["columns"]
        expected_cols = native["columns"] if status == "valid" else []
        require(len(columns) == len(expected_cols) and
                all(name == label and (same_type(actual, ty) or (actual, ty) == ("bit", '"bit"'))
                    for (name, actual), (label, ty) in zip(columns, expected_cols, strict=True)),
                ("wrong catalog descriptor", key, tier, columns, expected_cols))


def public(binary, query, canonical, changed):
    def invoke(*flags):
        proc = subprocess.run([binary, *flags], input=query, capture_output=True, text=True, timeout=60)
        result = strict_json(proc.stdout)
        expected = 0 if flags[0] == "--postgres-typed" else EXIT_CODES[result["status"]]
        require(proc.returncode == expected and not proc.stderr, (query, flags, proc.stderr))
        return result

    doc = invoke("--postgres-typed")
    item, = doc["statements"]
    require(doc["status"] == "typed" and item["canonical"] == canonical, ("changed typed rendering", query))
    results = {"typed": tier_result(item["static"])}
    if changed:
        for tier in ("contract", "checked"):
            results[tier] = tier_result(invoke("--assurance", tier))
    return results


def public_pair(binary, entry):
    row, prior, _ = entry
    changed = row["emptyCatalogContract"] != prior
    return [public(binary, row[k], row["canonical"], changed) for k in ("sql", "canonical")]


def replay(conn, cache, key, entry, forms):
    row, prior, native = entry
    contract = row["emptyCatalogContract"]
    check_decision(contract, native, key)
    readings = [observe(conn, row[k], cache) for k in ("sql", "canonical")]
    require(readings == [native, native], ("PostgreSQL observation changed", key, readings, native))
    for tiers in forms:
        check_tiers(tiers, contract, native, contract != prior, key)
    require(forms[0] == forms[1], ("source/canonical public tiers disagree", key))
    return {"sqlSha256": key, "canonicalSha256": sha(row["canonical"]), "sourceNative": readings[0],
            "canonicalNative": readings[1], "contract": contract, "tiers": forms[0]}


def validate(source, report, vendored_sha256=None):
    require(source["sourceCommit"] == report["postgresCommit"] == COMMIT and
            report["registrySha256"] == REFERENCE and report["serverVersion"] == 160015 and
            source["nativeVersion"].startswith("160015|16.15 ") and
            source["sha256"]["binary"] == report["parserSha256"] and
            source["sha256"]["postgres"] == report["postgresSha256"] and
            report["sourceJsonSha256"] == snapshot(source) and
            re.fullmatch("[0-9a-f]{64}", report["vendoredReportSha256"]) and
            (vendored_sha256 is None or report["vendoredReportSha256"] == vendored_sha256),
            "wrong source report, parser, or PostgreSQL version in relation audit")
    selected = registry(source["rows"], allow_archived=True)
    require(len(report["rows"]) == len(selected), "wrong relation audit receipt count")
    statuses, corrected, changed = Counter(), 0, 0
    for (key, (row, prior, native)), receipt in zip(selected.items(), report["rows"], strict=True):
        contract = row["emptyCatalogContract"]
        require(receipt["sqlSha256"] == key and receipt["canonicalSha256"] == sha(row["canonical"]) and
                receipt["sourceNative"] == receipt["canonicalNative"] == native and receipt["contract"] == contract,
                ("wrong relation audit receipt", key))
        check_decision(contract, native, key)
        check_tiers(receipt["tiers"], contract, native, contract != prior, key)
        statuses[contract["status"]] += 1
        corrected += int(state(native) != "42P01" and contract["status"] != "unsupported")
        changed += int(contract != prior)
    return {"reviewed": len(selected), "matched": statuses["valid"] + statuses["invalid"],
            "valid": statuses["valid"], "invalid": statuses["invalid"], "unsupported": statuses["unsupported"],
            "priorMismatches": len(selected) - NATIVE["42P01"], "corrected": corrected, "changed": changed,
            "nativeSqlstates": NATIVE, "registrySha256": REFERENCE, "receiptsSha256": snapshot(report["rows"])}


def main():
    import psycopg

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--vendored-report", type=Path, required=True)
    parser.add_argument("--report-json", type=Path, required=True)
    args = parser.parse_args()

    def fingerprints():
        return {"parserSha256": digest(args.binary), "postgresSha256": digest(args.local_bin / "postgres"),
                "vendoredReportSha256": digest(args.vendored_report), "registrySha256": digest(REGISTRY),
                "earlierRegistrySha256": digest(EARLIER)}

    identities = fingerprints()
    raw = args.vendored_report.read_bytes()
    source = strict_json(raw)
    require(source["sourceCommit"] == COMMIT and hashlib.sha256(raw).hexdigest() == identities["vendoredReportSha256"]
            and source["sha256"]["binary"] == identities["parserSha256"]
            and source["sha256"]["postgres"] == identities["postgresSha256"], "stale relation audit inputs")
    tasks = list(registry(source["rows"]).items())
    earlier, _ = earlier_selects(source["rows"])
    cohort_queries = previous_queries(source)
    require(earlier.keys().isdisjoint(k for k, _ in tasks), "overlapping SELECT audit")
    rows, cache = [], {}
    with connection(args) as pg, psycopg.connect(
        host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres", autocommit=True,
        options="-c default_transaction_read_only=on -c statement_timeout=3000",
    ) as conn, ThreadPoolExecutor(max_workers=3) as pool:
        require(conn.info.server_version == 160015, "expected PostgreSQL 16.15")
        for i in range(0, len(tasks), 96):
            batch = tasks[i:i+96]
            pairs = pool.map(lambda item: public_pair(args.binary, item[1]), batch)
            for (key, entry), forms in zip(batch, pairs, strict=True):
                rows.append(replay(conn, cache, key, entry, forms))
        extra = []
        for i in range(0, len(earlier), 96):
            batch = list(earlier.items())[i:i+96]
            pairs = pool.map(lambda item: public_pair(args.binary, (*item[1], None)), batch)
            for (key, (row, _)), (a, b) in zip(batch, pairs, strict=True):
                require(a == b, ("earlier SELECT tiers disagree", key))
                extra.append({"sqlSha256": key, "canonicalSha256": sha(row["canonical"]),
                              "contract": row["emptyCatalogContract"], "tiers": a,
                              "sourceNative": observe(conn, row["sql"], cache),
                              "canonicalNative": observe(conn, row["canonical"], cache)})
        # Freeze Parse/Describe for the full previous cohort. Independently
        # compare both public spellings of every decision since that snapshot.
        decided = [(k, r) for k, r in cohort_queries if r["emptyCatalogContract"]["status"] != "unsupported"]
        pairs = pool.map(lambda entry: public_pair(args.binary, (entry[1], None, None)), decided)
        resolved = {k: {"source": a, "canonical": b} for (k, _), (a, b) in zip(decided, pairs, strict=True)}
        previous = [{"sqlSha256": key, "canonicalSha256": sha(row["canonical"]),
                     "sourceNative": observe(conn, row["sql"], cache),
                     "canonicalNative": observe(conn, row["canonical"], cache)}
                    for key, row in cohort_queries]
    report = {"postgresCommit": COMMIT, "serverVersion": 160015, "sourceJsonSha256": snapshot(source),
              **identities, "rows": rows, "earlierSelects": extra, "previouslyOpenSelects": previous,
              "resolvedSelects": resolved}
    summary = validate(source, report, identities["vendoredReportSha256"])
    summary["earlierSelects"] = validate_earlier(source, report)
    summary["previouslyOpenSelects"] = validate_queries(source, report)
    require(fingerprints() == identities, "relation audit inputs changed during replay")
    args.report_json.write_text(json.dumps(report, sort_keys=True, separators=(",", ":")) + "\n")
    print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
