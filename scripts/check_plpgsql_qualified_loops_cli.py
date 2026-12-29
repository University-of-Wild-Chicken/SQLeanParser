#!/usr/bin/env python3
"""Check block-qualified PL/pgSQL loops and shadowing against PostgreSQL 16.15."""
import argparse
from collections import Counter
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

from check_assurance_cli import EXE
from check_postgresql_grammar_cli import require

PROBE = (Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37"
         / "2026-12-23-qualified-loops/qualified/probe.py")
PROBE_SHA = "e97f70d9f1c626cb757c42fcd6213b6fb052b009c0787cc0c419dd4e66140024"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    require(sha256(PROBE.read_bytes()).hexdigest() == PROBE_SHA, "unreviewed qualified loop replay")
    spec = spec_from_file_location("sqlean_pl_qualified_loop_probe", PROBE)
    probe = module_from_spec(spec)
    spec.loader.exec_module(probe)
    name = "prior" if args.baseline else "first"
    result = probe.compare({name: args.binary.resolve()}, args.local_bin)
    expected = {"original": 16, "adjacent": 6} if args.baseline else {"original": 24, "adjacent": 16}
    require({k: v[name] for k, v in result["counts"].items()} == expected, result["counts"])
    rows = result["cases"]
    tags = Counter(r[name]["tag"] for r in rows if r[name].get("tag", "").startswith("forQualified"))
    require(tags == ({} if args.baseline else dict(forQualifiedCursor=8, forQualifiedRows=9, forQualifiedEach=1)), tags)
    returned = Counter(r["native"]["returned"][0] for r in rows)
    require(returned == {(2, 3): 37, (8, 9): 2, (0, 0): 1}, returned)
    print(f"PostgreSQL 16.15 executed 40 sources and {sum(expected.values())} canonical forms with verified rollback")
    print("Exact typed round trips", expected, "qualified loops", dict(tags))


if __name__ == "__main__":
    main()
