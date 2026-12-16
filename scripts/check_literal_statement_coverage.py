#!/usr/bin/env python3
"""Replay a frozen cohort of SQL string literals in the Python CLI checks.

Only the raw parser sees the literals in PostgreSQL. Each accepted script is
also passed separately to SQLean, preserving statement order and the distinction
between an outer declaration and a nested body. No input SQL is executed.
"""
import argparse
import ast
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_postgresql_grammar_cli import ROOT, require
from check_postgresql_production_coverage import digest
from check_typed_production_incidence_cli import native_observations
from summarize_literal_bodies import body_evidence

INDEX = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-16-execution/literal-statements.tsv"
INDEX_SHA256 = "1a9635625dbe992c4981e1aacee1abc03a4a1210171312bd24dce1a3f1abfd66"
PRIOR = "5612a662fc2b60bb594df40166080cc5fd9da688398c4f4ba5fc420acfb93263"


def literals(tree):
    if isinstance(tree, (ast.JoinedStr, ast.FormattedValue)):
        return
    if isinstance(tree, ast.Constant) and isinstance(tree.value, str):
        yield tree.value.strip()
    for child in ast.iter_child_nodes(tree):
        yield from literals(child)


def inputs(index=INDEX, expected_digest=INDEX_SHA256, count=9067):
    require(digest(index) == expected_digest, "literal SQL baseline drift")
    header, *lines = index.read_text().splitlines()
    require(header.split("\t") == ["sqlSha256", "rawResult", "statements"], header)
    expected = {}
    for line in lines:
        key, native, statements = line.split("\t")
        require(key not in expected, key)
        expected[key] = (native, json.loads(statements))
    require(len(expected) == count, len(expected))
    found = {}
    for path in sorted((ROOT / "scripts").glob("check_*.py")):
        for sql in literals(ast.parse(path.read_text())):
            key = hashlib.sha256(sql.encode()).hexdigest()
            if key in expected:
                found[key] = sql
    require(found.keys() == expected.keys(), ("missing SQL literals", expected.keys() - found.keys()))
    return [dict(id=k, sql=found[k], mode="default", raw=n, previous=p) for k, (n, p) in expected.items()]


def decision(report):
    status = report["status"]
    require(status in ("valid", "invalid", "unsupported"), status)
    diagnostic = report.get("diagnostic", {}).get("code")
    require((diagnostic is None) == (status == "valid"), (status, diagnostic))
    return [status, diagnostic]


def compare(previous, current, location):
    if previous is None:
        return
    require(current is not None, (location, "lost judgment"))
    # PostgreSQL rejects incompatible policy clauses before opening the
    # target. check_policy_production_pairs_cli checks these exact texts.
    if (location[1] == 0 and location[2] in ("outer", "prior outer") and
            location[0] in POLICY_CLAUSES and previous == ["invalid", "postgresql.42P01"]):
        require(current == ["invalid", "postgresql.42601"], (location, previous, current))
        return
    if previous[0] != "unsupported":
        require(previous == current, (location, previous, current))


POLICY_CLAUSES = {
    "986cdb2e49378232ed80d2582fb4e2770af979814ab5d7cae60084f0b824553f",
    "1431426d139551f702bfa526c990f839e034cfacdc9874a2ead28293f4c605b7",
    "9390e3be6886f86659148f2afe62c7c59fd2d4591e688d06aef3caa7f1bfa618",
}


def observe(binary, row, compare_outer=compare):
    key, raw, previous = row["id"], row["raw"], row["previous"]
    report = subprocess.run([binary, "--postgres-typed"], input=row["sql"], text=True,
                            capture_output=True, timeout=60, check=True)
    script = json.loads(report.stdout)
    require(script["status"] == "typed" and len(script["statements"]) == int(raw.split("|")[1]), key)
    items = []
    for i, (stmt, (old_kind, old_outer, old_body)) in enumerate(zip(script["statements"], previous, strict=True)):
        kind, = stmt["ast"]
        require(kind == old_kind, (key, i, old_kind, kind))
        static = stmt["static"]
        outer = decision(static)
        body = decision(static["bodyAssurance"]) if "bodyAssurance" in static else None
        compare_outer(old_outer, outer, (key, i, "outer"))
        compare(old_body, body, (key, i, "body"))
        items.append([kind, outer, body])
    return {"sqlSha256": key, "statements": items}


def summary(observations, accepted, column):
    before, after, resolved, added = Counter(), Counter(), Counter(), Counter()
    for result, row in zip(observations, accepted, strict=True):
        require(result["sqlSha256"] == row["id"], row["id"])
        for old, new in zip(row["previous"], result["statements"], strict=True):
            a, b = old[column], new[column]
            if a:
                before[a[0]] += 1
            if b:
                after[b[0]] += 1
                if not a:
                    added[b[0]] += 1
                elif a[0] == "unsupported" and b[0] != "unsupported":
                    resolved[b[0]] += 1
    return dict(before=before, after=after, resolved=resolved, added=added)


def preserve(accepted, results, phase, expected_digest, filename="literal-statement-coverage.json", compare_outer=compare):
    """Keep decided outcomes, checking recorded diagnostic corrections separately."""
    prior = INDEX.parent.parent / phase / filename
    checksum = digest(prior)
    require(checksum == expected_digest, ("prior literal report drift", phase))
    old = json.loads(prior.read_bytes())
    previous = []
    for row, before, after in zip(accepted, old["rows"], results, strict=True):
        key = row["id"]
        require(before["sqlSha256"] == after["sqlSha256"] == key, key)
        previous.append(dict(id=key, previous=before["statements"]))
        for i, (a, b) in enumerate(zip(before["statements"], after["statements"], strict=True)):
            require(a[0] == b[0], (key, i))
            compare_outer(a[1], b[1], (key, i, "prior outer"))
            compare(a[2], b[2], (key, i, "prior body"))
    return dict(reportSha256=checksum, parserSha256=old["parserSha256"] if "parserSha256" in old else old["sha256"]["binary"],
                statements=summary(results, previous, 1), bodies=summary(results, previous, 2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--report-json", type=Path, default=ROOT / ".lake/literal-statement-coverage.json")
    args = parser.parse_args()
    start = digest(args.binary)
    rows = inputs()
    with TemporaryDirectory() as tmp:
        raw, version = native_observations(args.local_bin.resolve(), rows, Path(tmp))
    for row in rows:
        require(raw[row["id"]] == row["raw"], (row["id"], raw[row["id"]], row["raw"]))
    accepted = [r for r in rows if r["raw"].startswith("00000|")]
    require(len(accepted) == 7828, len(accepted))
    with ThreadPoolExecutor(4) as pool:
        results = list(pool.map(lambda row: observe(args.binary, row), accepted))
    statements = summary(results, accepted, 1)
    bodies = summary(results, accepted, 2)
    require(statements["before"] == {"valid": 2945, "invalid": 5493, "unsupported": 515}, statements)
    require(bodies["before"] == {"valid": 75, "invalid": 36, "unsupported": 51}, bodies)
    sessions = preserve(accepted, results, "2026-12-16-sessions",
                        "6af266dd336072cd8548f7f8ba41e067feb18937bccd0117545da4482320f8c8")
    scope = preserve(accepted, results, "2026-12-16-scope",
                     "29f53a43033b990e9e3eaf75772237b3bd84b10bed0dfde0c63bbe5f6fe12f79")
    utilities = preserve(accepted, results, "2026-12-16-utilities",
                         "def3122817f53cec17c9a77e415e21509b115c2a4a97bd41c4df956c7cc43ccb")
    obligations = preserve(accepted, results, "2026-12-16-obligations",
                           "e3bd59bbd916fe7cac3058509ee79927d2e36b271f8be79bdf4366584635a770")
    entries = preserve(accepted, results, "2026-12-16-entries",
                       "93f2887c2dee4ec2f83a83b0b1072e195bcddf81eaddadeb7ce7ad1373eb693d")
    fixtures = preserve(accepted, results, "2026-12-16-fixtures",
                        "4b5f902719f9c8eeb6303b95f4021ff7de640f980f35064368e5b29a17398560")
    batches = preserve(accepted, results, "2026-12-16-batches",
                        "1384f842357a58fbe78b0c2434bc8d50601571d90a39f380529781f08abaa492")
    calls = preserve(accepted, results, "2026-12-16-calls",
                        "af42ab7aa5ad1390f288c9150b52e579375ae58fddcbb709354f238e1e2c79ae")
    actuals = preserve(accepted, results, "2026-12-16-actuals",
                        "d3410206b40c93173ee9b11548eadb09dfa65e37b7384a7f22f391eb72ab49d2")
    sessionsql = preserve(accepted, results, "2026-12-16-sessionsql",
                        "c6829d5a816baaf9ebaf89c70bf926ce21590e77d26c896b2cadb22e56be493c")
    triggers = preserve(accepted, results, "2026-12-16-triggers",
                        "8db5f3edd85e219d5ec014bf915688e8108ba1a596312f597c81863483fa6b12")
    overloads = preserve(accepted, results, "2026-12-16-overloads",
                        "996b1316b4f50bb216acf33782cc47f0aa028c35271be049da9b25594bd77c40")
    lookups = preserve(accepted, results, "2026-12-16-lookups",
                        "c276952fe556bd9b02ff09310c92f6c2f1782c3ea1e4404546bbbe54923fbcf6")
    contexts = preserve(accepted, results, "2026-12-16-contexts",
                        "f43f1baf576875649aab69555950c3dc59f4eacb4fe465bb752ee5e130dcd739")
    evidence = body_evidence(args.binary, accepted)
    require(start == digest(args.binary) and digest(INDEX) == INDEX_SHA256, "inputs changed during replay")
    report = dict(parserSha256=start, referenceParserSha256=PRIOR, indexSha256=INDEX_SHA256,
                  serverVersion=version, rawInputs=len(rows), rawAccepted=len(results),
                  statements=statements, bodies=bodies, sinceSessions=sessions, sinceScope=scope,
                  sinceUtilities=utilities, sinceObligations=obligations, sinceEntries=entries, sinceFixtures=fixtures, sinceBatches=batches, sinceCalls=calls, sinceActuals=actuals, sinceSessionsql=sessionsql, sinceTriggers=triggers, sinceOverloads=overloads, sinceLookups=lookups, sinceContexts=contexts)
    args.report_json.write_text(json.dumps(dict(**report, rows=results, conditionalBodies=evidence), sort_keys=True) + "\n")
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
