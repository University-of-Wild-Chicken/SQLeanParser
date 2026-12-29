#!/usr/bin/env python3
"""Check typed SQL and PL/pgSQL mutation forms on an isolated PostgreSQL 16.15 server."""
import argparse
from collections import Counter
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

from check_assurance_cli import EXE
from check_postgresql_grammar_cli import require

PROBE = (Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37"
         / "2026-12-22-procedural-mutations/combined/probe.py")
PROBE_SHA = "84fda892665e06cdc568c350e3d100021b3f1b27492ccb5f6af4bafac8f279af"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()

    require(sha256(PROBE.read_bytes()).hexdigest() == PROBE_SHA, "unreviewed PL mutation replay")
    spec = spec_from_file_location("sqlean_pl_mutation_probe", PROBE)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    key = "prior" if args.baseline else "first"
    result = module.compare({key: args.binary.resolve()}, args.local_bin)
    cases = result["cases"]
    wrapped = Counter(r["wrapper"] for r in cases if r[key]["status"] == "typed")
    expected = dict(direct=18, atomic=18, quoted=18, returnQuery=2, functionInto=7, doInto=7)
    if not args.baseline:
        expected.update(returnQuery=18, functionInto=18, doInto=18)
    require(wrapped == expected and result["nativeCounts"] == {"00000": 108}, wrapped)
    require(result["quotedSourceOnly"][key] == 12 and
            all(r["wrapper"] == "quoted" for r in cases if r[key].get("quotedSourceOnly")), key)
    new = Counter(r["wrapper"] for r in cases if r[key].get("bodyTag") == "mutationRows")
    require(new == ({} if args.baseline else dict(returnQuery=16, functionInto=11, doInto=11)), new)
    print(f"PostgreSQL 16.15 accepted all 108 sources and {sum(wrapped.values())} canonical statements")
    print(f"Verified {result['canonicalNativeRoundTrips'][key]} exact AST round trips and "
          "12 quoted routines differing only in the stored AS string")
    print("Typed statements by wrapper", dict(wrapped))


if __name__ == "__main__":
    main()
