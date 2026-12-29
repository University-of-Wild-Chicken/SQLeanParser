#!/usr/bin/env python3
"""Verify the scalar input regressions with two actual parser executables.

The PostgreSQL drivers pin the native results. Here the original
and canonical statements are run on both binaries, including the two
different registration records retained for each routine body.
"""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory

import check_array_dimensions_cli as arrays
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
import check_float_input_cli as floats
from check_initial_database_transitions_cli import local_cluster
import check_ordinal_dates_cli as ordinals
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
import check_scalar_literal_bodies_cli as bodies
import check_temporal_scalar_cli as times
import check_zone_julian_ranges_cli as zones


def measure(binary, path, texts, schema):
    rows = typed(binary, path, texts, schema)
    canonical = typed(binary, path, [x["canonical"] for x in rows], schema)
    for sql, a, b in zip(texts, rows, canonical, strict=True):
        require(a["source"] == sql and a["canonical"] == b["canonical"] and a["ast"] == b["ast"], sql)
    return (fingerprint([(x["source"], x["ast"], x["canonical"]) for x in rows]),
            [a["static"] for a in rows], [b["static"] for b in canonical])


def transition(suite, item, old, new):
    if suite is bodies:
        require(old == bodies.earlier(item[0], new), ("changed registration or compilation", item))
        if item[0].startswith("plpgsql"):
            require(old["status"] == new["status"] == "valid", item)
            old, new = old["bodyAssurance"], new["bodyAssurance"]
    require(new["status"] in ("valid", "invalid"), item)
    if old == new:
        return "unchanged"
    if old["status"] == "unsupported":
        require(old["diagnostic"]["code"] == "literal_input", item)
        return "unsupported/" + new["status"]
    require(suite in (floats, times) and item[1].startswith("correction"), ("unexpected decision change", item))

    def state(report):
        return "00000" if report["status"] == "valid" else report["diagnostic"]["code"].removeprefix("postgresql.")

    require(state(old) != state(new), item)
    return state(old) + "/" + state(new)


def run(binary, prior, bins, path):
    current_hash, old_hash = digest(binary), digest(prior)
    profiles, counts, seen = {"fresh": {}, "explicit": {}}, {}, set()
    with local_cluster(bins) as db:
        ranges = list(ordinals.range_cases(db))
    for suite, key in ((floats, "float-input"), (times, "temporal-scalar"),
                       (zones, "zone-julian-ranges"), (bodies, "scalar-literal-bodies"),
                       (ordinals, "ordinal-dates")):
        require(suite.PRIOR == old_hash, "wrong prior executable")
        items = list(suite.cases())
        if suite is ordinals:
            items.extend(ordinals.centuries())
            items.extend(ranges)
        texts = [item[1 if suite is bodies else 2] for item in items]
        require(fingerprint(texts if suite is ordinals else items) == suite.SOURCES, key)
        require(len(texts) == len(set(texts)) and seen.isdisjoint(texts), ("duplicate source", key))
        seen.update(texts)
        counts[key] = len(texts)
        for mode, schema in (("fresh", None), ("explicit", {"tables": []})):
            syntax, old, rendered = measure(prior, path, texts, schema)
            expected = suite.BEFORE[mode] if suite is bodies else (suite.BEFORE,) * 2
            require((fingerprint(old), fingerprint(rendered)) == expected, ("prior drift", key, mode))
            current, new, alternate = measure(binary, path, texts, schema)
            require(syntax == current, ("syntax changed", key, mode))
            changes = Counter()
            for values in zip(items, old, new, rendered, alternate, strict=True):
                item, a, b, c, d = values
                change = transition(suite, item, a, b)
                require(change == transition(suite, item, c, d), ("canonical transition", item))
                changes[change] += 1
            profiles[mode][key] = dict(syntaxSha256=syntax, priorReportsSha256=expected[0],
                                       priorRenderedSha256=expected[1], reportsSha256=fingerprint(new),
                                       renderedSha256=fingerprint(alternate), transitions=changes)
    # Array programs have their own prior-binary comparison. Check the
    # exact union before combining the two sets of transition counts.
    programs = list(arrays.cases())
    array_texts = {sql for _, _, _, sql in programs}
    require(len(array_texts) == len(programs) and seen.isdisjoint(array_texts), "array source overlap")
    require(digest(binary) == current_hash and digest(prior) == old_hash, "parser changed during replay")
    return dict(binarySha256=current_hash, priorBinarySha256=old_hash, driverSha256=digest(Path(__file__)),
                pairs=counts, profiles=profiles, uniqueSources=len(seen), sourcesSha256=fingerprint(sorted(seen)),
                arraySourcesSha256=fingerprint(programs), arrayPrograms=len(array_texts),
                combinedUniqueSources=len(seen | array_texts), combinedSha256=fingerprint(sorted(seen | array_texts)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path, required=True)
    parser.add_argument("--local-bin", type=Path, default=os.environ.get("PG_BIN"), required="PG_BIN" not in os.environ)
    parser.add_argument("--report-json", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(args.binary, args.prior_binary, args.local_bin, Path(tmp) / "schema.json")
    args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["uniqueSources"], "distinct programs compared across two profiles and two spellings")
