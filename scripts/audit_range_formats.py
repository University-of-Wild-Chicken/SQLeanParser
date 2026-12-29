#!/usr/bin/env python3
"""Probe endpoint formats and delimiters beyond the range regression suite.

Use PostgreSQL Parse and Describe without execution. Preserve every deferred
input so a later run can distinguish new decisions from a changed population.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import random
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_range_literal_cli import KINDS
from check_session_parameters_cli import observe
from literal_input_pairs import verify

SAMPLE = "16b1f3600ffdbf4db25fc66ad1943aeacf14ad7da91d9e5398e585808a2bae25"
STATES = "7544416710031d39ed1eb1a3fd21700078332b6dafefac9287eb1d0cb7a56fe3"
TYPES = [(base + suffix, ids[index]) for index, suffix in enumerate(("range", "multirange"))
         for base, ids in KINDS.items()]


def generate():
    rng = random.Random(271)
    choose = rng.choice

    def temporal(kind):
        if rng.random() < 0.08:
            return choose(["", "infinity", "-infinity", '""'])
        year = choose([1, 4, 2023, 2024, 2000, 1900, 0, 5874897, 5874898, 294276, 294277])
        day = f"{year:04}-{choose([1, 2, 12, 4]):02}-{choose([1, 28, 29, 30, 31]):02}"
        if kind == "date":
            return day
        separator = choose(["T", " "])
        clock = f"{choose([0, 23, 24, 12]):02}:{choose([0, 59, 60]):02}:{choose([0, 59, 60, 62]):02}"
        fraction = choose(["", ".000001", ".9999999"])
        zones = [" -06:00", "+00", "+10:00", "Z", " UTC"]
        return day + separator + clock + fraction + choose(zones + ([""] if kind == "ts" else []))

    def endpoint(kind):
        if kind == "num":
            values = ["", "NaN", "inf", "-Infinity", "-0", "+0", "0000", "1.", "0", "0.001",
                      "0x12", "1_2", " ", '"a,b"']
            exponents = ["", ".", ".234", "e+12", "e-15", "e-100000", "E+1000000"]
            return choose(values + [str(rng.randint(-1000, 1000)) + choose(exponents) for _ in range(3)])
        if kind in ("int4", "int8"):
            limit = 2 ** (31 if kind == "int4" else 63)
            values = ["", " ", '""', "0", "-0", "+10", "-5", "1 2", "0b1", "0o2", "0X_ff", "12___1",
                      "0x_", "0b_101", "21474836480x", "9999999999999999999999999_0", '" 1234"', r"1\2",
                      str(rng.randint(-100, 100))]
            return choose(values + [str(n+i) for n in (limit, -limit) for i in range(-2, 3)])
        return temporal(kind)

    def span(kind):
        return choose("[(") + endpoint(kind) + "," + endpoint(kind) + choose(")]")

    def example(kind, multi):
        text = span(kind)
        if multi:
            prefix = choose(["", span(kind) + ",", "empty, "])
            suffix = choose(["}", ",}", ",empty}", ", " + span(kind) + "}"])
            text = "{" + prefix + text + suffix
        if rng.random() < 0.25:
            at = rng.randrange(0, len(text) + 1)
            text = text[:at] + choose([",", "\\", " ", "]", '"', "{}", "\t", "9999", "+", "x"]) + text[at:]
        return text

    return list(dict.fromkeys((i, example(kind, i >= len(KINDS))) for i, kind in enumerate(list(KINDS) * 2)
                              for _ in range(2500)))


def queries(cases):
    return ["SELECT '" + raw.replace("'", "''") + "'::" + TYPES[i][0] + " AS v" for i, raw in cases]


def run(args, path):
    binary = args.binary.resolve()
    start = digest(binary)
    prior = args.prior_binary.resolve() if args.prior_binary else None
    before = digest(prior) if prior else None
    cases = generate()
    require(fingerprint(cases) == SAMPLE, "changed endpoint sample")
    texts = queries(cases)
    with local_cluster(args.local_bin.resolve()) as conn:
        require(conn.info.server_version == 160015, "expected PostgreSQL 16.15")
        native = [observe(conn, sql) for sql in texts]
    require(fingerprint([r[0] for r in native]) == STATES, "changed native SQLSTATEs")
    profiles, pending = {}, []
    for mode, schema in (("fresh", None), ("explicit", dict(tables=[]))):
        outcomes, records, deferred = Counter(), [], []
        previous, previous_pending, transitions, resolved = [], [], Counter(), Counter()
        for offset in range(0, len(texts), 512):
            batch = texts[offset:offset+512]
            earlier = typed(prior, path, batch, schema) if prior else []
            for j, item in enumerate(typed(binary, path, batch, schema), offset):
                sql, report = texts[j], item["static"]
                name, oid = TYPES[cases[j][0]]
                require(item["source"] == sql, ("source drift", j))
                outcomes[report["status"]] += 1
                records.append(fingerprint(report))
                if report["status"] == "unsupported":
                    require("outputColumns" not in report, (j, report))
                    deferred.append([sql, native[j][0], report["diagnostic"]["code"]])
                else:
                    verify(name, oid, sql, report, native[j])
                if prior:
                    old = earlier[j - offset]
                    require(all(item[key] == old[key] for key in ("source", "ast", "canonical")),
                            ("syntax changed", j))
                    prior_report = old["static"]
                    previous.append(fingerprint(prior_report))
                    if prior_report["status"] == "unsupported":
                        previous_pending.append([sql, native[j][0], prior_report["diagnostic"]["code"]])
                    if prior_report == report:
                        transitions["unchanged"] += 1
                    else:
                        require(prior_report["status"] == "unsupported" and report["status"] != "unsupported",
                                ("prior decision changed", sql, prior_report, report))
                        transitions["unsupported/" + report["status"]] += 1
                        resolved[name + "/" + native[j][0]] += 1
        profiles[mode] = dict(outcomes=outcomes, reportsSha256=fingerprint(records),
                              deferredSha256=fingerprint(deferred), remainingByReason=Counter(r[2] for r in deferred))
        if prior:
            profiles[mode]["prior"] = dict(binarySha256=before, reportsSha256=fingerprint(previous),
                                          deferredSha256=fingerprint(previous_pending),
                                          transitions=transitions, resolvedByTypeAndState=resolved)
        if mode == "fresh":
            pending = deferred
        else:
            require(pending == deferred, "different pending inputs across profiles")
    require(start == digest(binary), "parser changed during replay")
    require(not prior or before == digest(prior), "prior parser changed during replay")
    return dict(binarySha256=start, driverSha256=digest(Path(__file__)), sampleSha256=SAMPLE,
                nativeSha256=STATES, postgresSha256=digest(args.local_bin / "postgres"), serverVersion=160015,
                cases=len(cases), profiles=profiles, pendingFields=["sql", "sqlstate", "reason"], pending=pending)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path, help="compare syntax and all decisions with a prior executable")
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    parser.add_argument("--require-decisions", action="store_true", help="fail if any input remains unsupported")
    opts = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(opts, Path(tmp) / "schema.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["cases"], "range inputs,", len(report["pending"]), "deferred per profile")
    require(not opts.require_decisions or not report["pending"], "deferred range inputs remain")
