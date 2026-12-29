#!/usr/bin/env python3
"""Compare two public parsers on the three focused literal suites.

The PostgreSQL drivers check the native observations. This audit independently
replays the prior executable, verifies all prior report digests and identifies
which stage changed. It also checks disjointness from the generated range audit.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import audit_range_formats as stress
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
import check_numeric_range_formats_cli as numbers
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
import check_range_literal_bodies_cli as bodies
import check_temporal_range_formats_cli as times


def replay(binary, path, texts, schema):
    rows = typed(binary, path, texts, schema)
    rendered = typed(binary, path, [row["canonical"] for row in rows], schema)
    for sql, a, b in zip(texts, rows, rendered, strict=True):
        require(sql == a["source"] and a["ast"] == b["ast"] and a["canonical"] == b["canonical"], sql)
    return rows


def transition(suite, item, old, new):
    if suite is bodies and item[0].startswith("plpgsql"):
        # Registration precedes expression preparation in these functions and procedures.
        require(old["status"] == new["status"] == "valid", item)
        require({k: v for k, v in old.items() if k != "bodyAssurance"} ==
                {k: v for k, v in new.items() if k != "bodyAssurance"}, ("registration changed", item))
        old, new = old["bodyAssurance"], new["bodyAssurance"]
    if old == new:
        require(new["status"] in ("valid", "invalid"), item)
        return "unchanged"
    require(new["status"] in ("valid", "invalid"), item)
    if suite is numbers and item[1] == "correction":
        require(old["status"] == "invalid" and old["diagnostic"]["code"] == "postgresql.22P02", item)
        code = "00000" if new["status"] == "valid" else new["diagnostic"]["code"].removeprefix("postgresql.")
        require(code in ("00000", "22003"), item)
        return "22P02/" + code
    require(old["status"] == "unsupported" and old["diagnostic"]["code"] == "literal_input", item)
    return "unsupported/" + new["status"]


def run(binary, prior, path):
    current_hash, old_hash = digest(binary), digest(prior)
    require(old_hash == numbers.PRIOR == times.PRIOR == bodies.PRIOR, "wrong prior executable")
    profiles, counts, seen = {"fresh": {}, "explicit": {}}, {}, set()
    for suite, key in ((numbers, "numeric-range-formats"), (times, "temporal-range-formats"),
                       (bodies, "range-literal-bodies")):
        items = list(suite.cases())
        require(fingerprint(items) == suite.SOURCES, ("source population changed", key))
        texts = [item[1 if suite is bodies else 2] for item in items]
        require(len(set(texts)) == len(texts) and seen.isdisjoint(texts), "duplicate source")
        seen.update(texts)
        counts[key] = len(items)
        for mode, schema in (("fresh", None), ("explicit", dict(tables=[]))):
            before = replay(prior, path, texts, schema)
            after = replay(binary, path, texts, schema)
            old = fingerprint([row["static"] for row in before])
            require(old == (suite.BEFORE[mode] if suite is bodies else suite.BEFORE), ("prior drift", mode, key))
            changes = Counter()
            for item, a, b in zip(items, before, after, strict=True):
                require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"], ("syntax changed", item))
                changes[transition(suite, item, a["static"], b["static"])] += 1
            syntax = [(row["source"], row["ast"], row["canonical"]) for row in after]
            profiles[mode][key] = dict(syntaxSha256=fingerprint(syntax), priorReportsSha256=old,
                                       reportsSha256=fingerprint([r["static"] for r in after]), transitions=changes)
    cases = stress.generate()
    require(fingerprint(cases) == stress.SAMPLE, "changed stress population")
    others = set(stress.queries(cases))
    require(len(others) == len(cases) and seen.isdisjoint(others), "overlap with range stress audit")
    require(digest(binary) == current_hash and digest(prior) == old_hash, "parser changed during replay")
    return dict(binarySha256=current_hash, priorBinarySha256=old_hash, driverSha256=digest(Path(__file__)),
                pairs=counts, profiles=profiles, uniqueSources=len(seen), stressSources=len(others),
                stressSampleSha256=stress.SAMPLE, combinedUniqueSources=len(others | seen))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path, required=True)
    parser.add_argument("--report-json", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(args.binary, args.prior_binary, Path(tmp) / "schema.json")
    args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["uniqueSources"], "distinct programs outside", report["stressSources"], "range inputs")
