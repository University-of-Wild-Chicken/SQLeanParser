#!/usr/bin/env python3
"""Verify SQL operands, PL/pgSQL destinations and native effects in nested blocks."""
import argparse
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

from check_assurance_cli import EXE
from check_postgresql_grammar_cli import require

PROBE = (Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37"
         / "2026-12-23-destinations/destinations/probe.py")
PROBE_SHA = "59535afce2f5dc9478c80461ac85dbe3e3ab8d768d89a6f43e41eec230dcbfa1"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    require(sha256(PROBE.read_bytes()).hexdigest() == PROBE_SHA, "unreviewed destination probe")
    spec = spec_from_file_location("sqlean_pl_destination_probe", PROBE)
    probe = module_from_spec(spec)
    spec.loader.exec_module(probe)
    name = "prior" if args.baseline else "first"
    result = probe.compare({name: args.binary.resolve()}, args.local_bin)
    expected = {"original": (40, 35, 33, 0, 2), "adjacent": (28, 13, 2, 1, 10)} if args.baseline else {
        "original": (40, 40, 40, 0, 0), "adjacent": (28, 28, 28, 0, 0)}
    for group, (raw, typed, matches, creation, invocation) in expected.items():
        counts = result["counts"][group][name]
        require(counts == dict(raw=raw, typed=typed, exactRoundTrip=typed, nativeReplay=matches,
                               createErrors=creation, invokeErrors=invocation), (group, counts))
    shapes = [row[name]["shape"] for row in result["cases"] if "shape" in row[name]]
    require(len(shapes) == (2 if args.baseline else 35), len(shapes))
    print("PostgreSQL 16.15 PL/pgSQL destination replay", name, result["counts"])


if __name__ == "__main__":
    main()
