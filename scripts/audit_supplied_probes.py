#!/usr/bin/env python3
"""Compare static answers on distinct raw fixtures and production witnesses.

PostgreSQL supplies raw acceptance, statement counts and fragment tags. The
catalog used for the static decisions is supplied to both SQLean executables.
This audit does not execute fixture SQL or assume it will run successfully.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_fresh_static_replay import (ACCEPTED_SHA, EMPTY as EMPTY_SCRIPTS, SOURCE_SHA, accepted,
                                       file_hashes, populations, snapshot)
from check_postgresql_grammar_cli import COMMIT, require
from check_typed_production_incidence_cli import EMPTY, classify, digest, native_observations
from check_typed_raw_modes_cli import typed


def inspect(binary, row, schema, native):
    response = typed(binary, row["mode"], row["sql"], "--schema", schema)
    stage, status = classify(row, native, response)
    require(stage == "nativeAcceptedTyped" and status != "mixed", (row["id"], stage, status))
    if row["id"] in EMPTY_SCRIPTS:
        require(status == "emptyScript" and row["sql"] == EMPTY_SCRIPTS[row["id"]], row["id"])
        return {"status": status}, snapshot(response)
    require(status in ("valid", "invalid", "unsupported", "inconclusive"), (row["id"], status))
    if row["mode"] == "default":
        item, = response["statements"]
        node = item["ast"]
    else:
        item = response
        node = item["node"]
    answer = item["static"]
    return dict(status=status, diagnostic=answer.get("diagnostic", {}).get("code", answer.get("code")),
                prerequisite=answer.get("staticContract", {}).get("kind"),
                descriptorSha256=snapshot([answer.get("outputColumns"), answer.get("outputCollations"),
                                           answer.get("result")]),
                staticSha256=snapshot(answer)), snapshot([node, item["canonical"]])


def compare(prior, binary, bins, jobs):
    def hashes():
        inputs = dict(file_hashes(binary, bins), audit=digest(Path(__file__)))
        if prior is not None:
            inputs["prior"] = digest(prior)
        return inputs

    originals = hashes()
    population, raw_hash = populations()
    with TemporaryDirectory() as tmp:
        temp = Path(tmp)
        observations, version = native_observations(bins, population, temp)
        rows = accepted(population, observations)
        schema = temp / "context.json"
        schema.write_text(json.dumps(EMPTY))

        def paired(row):
            label = row["id"]
            current, syntax = inspect(binary, row, schema, observations[label])
            receipt = dict(id=label, origin=row["origin"], mode=row["mode"], native=observations[label],
                           sqlSha256=hashlib.sha256(row["sql"].encode()).hexdigest(),
                           syntaxSha256=syntax, current=current)
            if prior is not None:
                earlier, before = inspect(prior, row, schema, observations[label])
                require(before == syntax, ("typed tree or canonical form changed", label))
                receipt["prior"] = earlier
            return receipt

        with ThreadPoolExecutor(jobs) as pool:
            records = list(pool.map(paired, rows))
        require(json.loads(schema.read_text()) == EMPTY, "schema changed")
    require(originals == hashes() and populations() == (population, raw_hash), "inputs changed")
    groups = {}
    keys = ("current",) if prior is None else ("prior", "current")
    for origin in ("raw", "witness"):
        subset = [r for r in records if r["origin"] == origin]
        groups[origin] = {key: Counter(r[key]["status"] for r in subset) for key in keys}
    changed = [r for r in records if prior is not None and r["prior"] != r["current"]]
    pending = [r for r in records if r["current"]["status"] in ("unsupported", "inconclusive")]
    for entry in changed:
        require(entry["prior"]["status"] == "unsupported" and
                entry["current"]["status"] in ("valid", "invalid"), ("changed decision", entry))
    require(len(rows) == len(records) == 14925, "incomplete comparison")
    current_hash = snapshot([{k: v for k, v in r.items() if k != "prior"} for r in records])
    return dict(postgresCommit=COMMIT, serverVersion=version, context=EMPTY, sha256=originals,
                sourceSha256=SOURCE_SHA, acceptedSha256=ACCEPTED_SHA, rawCorpusSha256=raw_hash,
                inputs=len(population), accepted=len(records), groups=groups,
                unchanged=None if prior is None else len(records) - len(changed),
                decisionsSha256=snapshot([[r["id"], r["current"]["status"]] for r in records]),
                receiptsSha256=snapshot(records), currentSha256=current_hash,
                transitions=changed, remaining=pending)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--workers", type=int, default=3)
    parser.add_argument("--report-json", type=Path, required=True)
    args = parser.parse_args()
    report = compare(args.baseline.resolve(), args.binary.resolve(), args.local_bin.resolve(), args.workers)
    args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["groups"], "changed", len(report["transitions"]), "remaining", len(report["remaining"]))


if __name__ == "__main__":
    main()
