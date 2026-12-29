#!/usr/bin/env python3
"""Compare two parsers on the union of three PostgreSQL 16.15 replays.

The three drivers check each form independently on PostgreSQL. Count a
source once even when it is also part of the original 424-program probe.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import audit_array_json_bodies as original
import check_array_transform_bodies_cli as arrays
import check_json_transform_bodies_cli as conversions
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

PRIOR = "916f4c61d8927fe8322fb5ba1f0b6b5ecd6cd903f3f2afe2f6716305f6a58cff"
SOURCES = "90d965206dbbae27013f656aa3c549b03edc331e0963f564b01b235ab83881b6"
SYNTAX = "f94b830592c7b44061a8c1bc853016d929ad1a06d9e77f14386625e6fdd899f0"
PENDING = "f90c5e0d2d3e6b454cdb4f69406643593bdb8641f42c6629eb2a9ce52ebadca2"
BEFORE = {
    "fresh": {
        "source": "ff0f051662aae6ce41a611052912c141c3764dc7149da5ae6b879336ff974f1b",
        "canonical": "9d7f5b90b2918cd23ef409048fc06886dbd88e6e32147699396d15ad838c5434",
    },
    "explicit": {
        "source": "fd67d55c4437bf52ae8e1bd8385a1627e53c6a702ed823c423a63215a055e330",
        "canonical": "5150e199795f12af97fdeb7ac30e7725408320fc08cee421f122567b8b3ddd50",
    },
}


def population():
    kinds, counts, shared = {}, {}, {}
    for key, driver in (("probe", original), ("array", arrays), ("json", conversions)):
        items = list(driver.cases())
        cases = {sql: kind for *_, kind, sql in items}
        require(len(cases) == len(items), ("duplicate program", key))
        overlap = kinds.keys() & cases.keys()
        require(all(kinds[t] == cases[t] for t in overlap), ("inconsistent stage", key))
        counts[key], shared[key] = len(cases), len(overlap)
        kinds.update(cases)
    require(counts == dict(probe=424, array=1096, json=1384) and shared == dict(probe=0, array=80, json=0),
            (counts, shared))
    require(fingerprint(sorted(kinds)) == SOURCES and len(kinds) == 2824, "changed program union")
    return kinds, counts, shared


def compare(kind, sql, before, after):
    stage = "statement"
    if kind.startswith("plpgsql"):
        stage = "body"
        require(before["status"] == after["status"] == "valid", (sql, before, after))
        require({k: v for k, v in before.items() if k != "bodyAssurance"} ==
                {k: v for k, v in after.items() if k != "bodyAssurance"}, ("registration changed", sql))
        before, after = before["bodyAssurance"], after["bodyAssurance"]
    if kind == "do":
        require(before["inlineCompilation"] == after["inlineCompilation"], ("inline compilation changed", sql))
    require(after["status"] in ("valid", "invalid"), (sql, after))
    status, reason = after["status"], after.get("diagnostic", {}).get("code")
    if before["status"] == "unsupported":
        require(before["diagnostic"]["code"] == "function_signature", (sql, before))
        require(status == "valid" or reason.startswith("postgresql."), (sql, after))
        return stage + "/unsupported/" + status, reason or "00000"
    require(before["status"] == status and before.get("diagnostic", {}).get("code") == reason
            and before.get("outputColumns") == after.get("outputColumns"), (sql, before, after))
    if before == after:
        return "unchanged", reason or "00000"
    require(kind == "select" and before.get("externalConditions"), ("unreviewed change", sql, before, after))
    return "evidence/" + status, reason or "00000"


def run(binary, prior, path):
    start = digest(binary)
    require(digest(prior) == PRIOR, "wrong prior parser")
    kinds, counts, shared = population()
    texts = sorted(kinds)
    profiles = {}
    for mode, schema in (("fresh", None), ("explicit", dict(tables=[]))):
        profiles[mode] = {}
        forms = texts
        first = None
        for spelling in ("source", "canonical"):
            old = typed(prior, path, forms, schema)
            new = typed(binary, path, forms, schema)
            for rows in (old, new):
                require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX, (mode, spelling))
            previous = fingerprint([a["static"] for a in old])
            require(previous == BEFORE[mode][spelling], ("prior drift", mode, spelling))
            changes, states, deferred = Counter(), Counter(), []
            outcomes = []
            for sql, a, b in zip(texts, old, new, strict=True):
                transition, state = compare(kinds[sql], sql, a["static"], b["static"])
                outcomes.append((transition, state))
                changes[transition] += 1
                if "/unsupported/" in transition:
                    states[state] += 1
                    deferred.append(sql)
            require(fingerprint(deferred) == PENDING and len(deferred) == 2247, ("prior obligations", mode))
            if first is not None:
                require(outcomes == first, ("spelling changed decisions", mode))
            first = outcomes
            forms = [a["canonical"] for a in old]
            profiles[mode][spelling] = dict(transitions=changes, newDecisions=states, priorReportsSha256=previous,
                                             reportsSha256=fingerprint([b["static"] for b in new]),
                                             outcomesSha256=fingerprint(outcomes))
    require(start == digest(binary) and digest(prior) == PRIOR, "parser changed during replay")
    return dict(binarySha256=start, priorBinarySha256=PRIOR, driverSha256=digest(Path(__file__)),
                programs=counts, sharedWithEarlierSuites=shared, uniqueSources=len(texts), sourcesSha256=SOURCES,
                syntaxSha256=SYNTAX, priorPendingSha256=PENDING, profiles=profiles,
                helpers={Path(m.__file__).name: digest(Path(m.__file__)) for m in (original, arrays, conversions)})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path, required=True)
    parser.add_argument("--report-json", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(args.binary.resolve(), args.prior_binary.resolve(), Path(tmp) / "schema.json")
    args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    for mode, forms in report["profiles"].items():
        print(mode, report["uniqueSources"], forms["source"]["transitions"])
