#!/usr/bin/env python3
"""Check typed PL/pgSQL loops, OPEN FOR and declared cursors against PostgreSQL 16.15."""
import argparse
from collections import Counter
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

from check_assurance_cli import EXE
from check_postgresql_grammar_cli import require

PROBE = (Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37"
         / "2026-12-23-record-loops/loops/probe.py")
PROBE_SHA = "4191e7ca1456c5bf9ab234b83f6c34d02830db3248b587477b9dfa998630c6dd"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()

    require(sha256(PROBE.read_bytes()).hexdigest() == PROBE_SHA, "unreviewed PL/pgSQL loop replay")
    spec = spec_from_file_location("sqlean_pl_loop_probe", PROBE)
    probe = module_from_spec(spec)
    spec.loader.exec_module(probe)
    name = "prior" if args.baseline else "first"
    result = probe.compare({name: args.binary.resolve()}, args.local_bin)
    cases = result["cases"]
    expected = {"original": 42, "adjacent": 12, "nonrows": 0} if args.baseline else {
        "original": 54, "adjacent": 24, "nonrows": 2}
    require({k: v[name] for k, v in result["counts"].items()} == expected, result["counts"])
    require(Counter(r["native"] for r in cases) == {"00000": 78, "42P11": 2}, result["counts"])
    productive = Counter(r["wrapper"] for r in cases if r["native"] == "00000" and r[name]["status"] == "typed")
    wanted = dict(direct=18, returnQuery=18, recordFor=6 if args.baseline else 18)
    wanted.update({k: 2 if args.baseline else 4 for k in probe.EXTRA_WRAPPERS})
    require(productive == wanted, productive)
    print("PostgreSQL 16.15 executed 78 productive inputs and rejected 2 non-row invocations with 42P11")
    print(f"Verified {sum(expected.values())} typed source/canonical round trips", expected)


if __name__ == "__main__":
    main()
