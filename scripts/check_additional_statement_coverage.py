#!/usr/bin/env python3
"""Check separately frozen SQL literals found after the first diagnostic.

The PostgreSQL backend receives raw parser inputs only. Verify that the two
previously untyped scripts now have real typed nodes and that every decision
already made at this baseline survives, including nested diagnostics.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import check_literal_statement_coverage as replay
from check_assurance_cli import EXE
from check_postgresql_grammar_cli import ROOT, require
from check_postgresql_production_coverage import digest
from check_typed_production_incidence_cli import native_observations

INDEX = replay.INDEX.parent.parent / "2026-12-16-utilities/additional-literals.tsv"
CHECKSUM = "632e675867f142506f4ef326eef0db4230dbd27c84df20ee9c24334e37d581d1"
PRIOR = "08413ee242c15bc53f282a33fc59b707c5c3a4cfc8a47400cc3c335094873eb6"
UNTYPED = {
    "cfa5836db586078db4b07b5d17c9528be12f663d1a8d69c2cea5578ae0de530a": "routine",
    "30fc660da823a0f69b0969c8fd8762cab797a32f11fd314648da2bae5d63dcf2": "query",
}


def nested(binary, row, current):
    """An unresolved invocation needs a contract in both spellings."""
    contracts = []
    for i, (_, _, body) in enumerate(current["statements"]):
        if not body or body[0] != "unsupported":
            continue
        def parse(text):
            data = subprocess.check_output([binary, "--postgres-typed"], input=text, text=True, timeout=60)
            return json.loads(data)["statements"]
        first = parse(row["sql"])[i]
        second, = parse(first["canonical"])
        a, b = [item["static"]["bodyAssurance"] for item in (first, second)]
        proof = a["staticContract"]
        require(a["diagnostic"] == b["diagnostic"] and proof == b["staticContract"]
                and replay.decision(a) == replay.decision(b) == body
                and proof["stage"] and proof["obligations"] and proof["conditions"], (row["id"], i))
        contracts.append(dict(sqlSha256=row["id"], ordinal=i, contract=proof))
    return contracts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--report-json", type=Path, default=ROOT / ".lake/additional-statement-coverage.json")
    args = parser.parse_args()
    start = digest(args.binary)
    rows = replay.inputs(INDEX, CHECKSUM, 1029)
    earlier = {line.split("\t")[0] for line in replay.INDEX.read_text().splitlines()[1:]}
    require(digest(replay.INDEX) == replay.INDEX_SHA256 and
            earlier.isdisjoint(row["id"] for row in rows), "diagnostic inputs overlap")
    with TemporaryDirectory() as tmp:
        raw, version = native_observations(args.local_bin.resolve(), rows, Path(tmp))
    require(raw == {row["id"]: row["raw"] for row in rows}, "additional raw outcomes changed")
    accepted = [row for row in rows if row["raw"].startswith("00000|")]
    require(len(accepted) == 869 and {r["id"] for r in accepted if not r["previous"]} == UNTYPED.keys(),
            "changed typed baseline")
    for row in accepted:
        if not row["previous"]:
            row["previous"] = [[UNTYPED[row["id"]], None, None]]
    with ThreadPoolExecutor(4) as pool:
        results = list(pool.map(lambda row: replay.observe(args.binary, row), accepted))
    obligations = replay.preserve(accepted, results, "2026-12-16-obligations",
                                  "6f15f61ae387526590a15f0d0c5eea7ebc002b32304f45120e736cba59d916e9",
                                  filename="additional-statement-coverage.json")
    require(obligations["statements"]["before"] == {"valid": 449, "invalid": 450, "unsupported": 41}
            and "unsupported" not in obligations["statements"]["after"], obligations)
    entries = replay.preserve(accepted, results, "2026-12-16-entries",
                              "ce20fbf76677f94b0701ed55702947624cad843b2ba922e4fa8a468de4030353",
                              filename="additional-statement-coverage.json")
    fixtures = replay.preserve(accepted, results, "2026-12-16-fixtures",
                               "2eaf8133a3bb9dfa78eedf7ab19707d0b812495931435d6280a7eda456d02e42",
                               filename="additional-statement-coverage.json")
    batches = replay.preserve(accepted, results, "2026-12-16-batches",
                               "340934de3753528ce2f756ddf1c16154faa10a265bb680ae5dc24a348ea16a80",
                               filename="additional-statement-coverage.json")
    calls = replay.preserve(accepted, results, "2026-12-16-calls",
                               "d44eb88f2dc666aeb27c566dbec21200a3ab7356e6e722cf3e25e27e643d1233",
                               filename="additional-statement-coverage.json")
    actuals = replay.preserve(accepted, results, "2026-12-16-actuals",
                               "a801a4640548d9f2c94ce92c868ed6b0c896bc3794cc63e9f7ca72e4c34cbfb9",
                               filename="additional-statement-coverage.json")
    sessionsql = replay.preserve(accepted, results, "2026-12-16-sessionsql",
                               "521bbb57d4aa3d63414797830aec370e4e1862d579151a863cdcb96409d0352d",
                               filename="additional-statement-coverage.json")
    triggers = replay.preserve(accepted, results, "2026-12-16-triggers",
                               "b72731379220efd20d0f92674209aa6c4ff077f6e0a81b5ccfd3ce931d8d3f65",
                               filename="additional-statement-coverage.json")
    overloads = replay.preserve(accepted, results, "2026-12-16-overloads",
                               "d70cf22cf9e83f45cfda2686c501372069e074da8844fc68b020d835907d219e",
                               filename="additional-statement-coverage.json")
    lookups = replay.preserve(accepted, results, "2026-12-16-lookups",
                               "4096e1043c5fa668a03cb19a2d5ac170f21191ece30a4595bbc3f5d5a72222ca",
                               filename="additional-statement-coverage.json")
    contexts = replay.preserve(accepted, results, "2026-12-16-contexts",
                               "182f26b7255c2c39f4e03cf090266135d9f53cfaac3603bc179f45d3611daefd",
                               filename="additional-statement-coverage.json")
    statements = replay.summary(results, accepted, 1)
    bodies = replay.summary(results, accepted, 2)
    contracts = [entry for row, current in zip(accepted, results, strict=True)
                 for entry in nested(args.binary, row, current)]
    require(statements["before"] == {"valid": 395, "invalid": 386, "unsupported": 157}
            and sum(statements["after"].values()) == 940 and "unsupported" not in statements["added"], statements)
    require(bodies["before"] == {"unsupported": 3}
            and len(contracts) == bodies["after"].get("unsupported", 0), bodies)
    require(start == digest(args.binary) and digest(INDEX) == CHECKSUM, "inputs changed during replay")
    report = dict(parserSha256=start, referenceParserSha256=PRIOR, indexSha256=CHECKSUM,
                  serverVersion=version, rawInputs=len(rows), rawAccepted=len(results),
                  newlyTyped=sorted(UNTYPED), statements=statements, bodies=bodies, sinceObligations=obligations, sinceEntries=entries, sinceFixtures=fixtures, sinceBatches=batches, sinceCalls=calls, sinceActuals=actuals, sinceSessionsql=sessionsql, sinceTriggers=triggers, sinceOverloads=overloads, sinceLookups=lookups, sinceContexts=contexts)
    args.report_json.write_text(json.dumps(dict(**report, rows=results, conditionalBodies=contracts),
                                           sort_keys=True) + "\n")
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
