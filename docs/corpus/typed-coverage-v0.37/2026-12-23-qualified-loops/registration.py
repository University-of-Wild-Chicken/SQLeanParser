#!/usr/bin/env python3
"""Compare the registration and body decisions for the fixed PL/pgSQL cohort."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "scripts"))
from check_plpgsql_fresh_registration_cli import (BODIES, ENV, NATIVE, PIN, checked_statement,
                                                code, corpus, digest, indices, require)


def binaries(before, after):
    return {k: sha256(p.read_bytes()).hexdigest() for k, p in [("prior", before), ("current", after)]}


def compare(before, after, path, case):
    i, sql = case
    previous, current = [checked_statement(b, path, sql) for b in [before, after]]
    old, new = [item.pop("static") for item in (previous, current)]
    require(previous == current, (i, "syntax changed"))
    rendered = current["canonical"]
    for binary, item, expected in [(before, previous, old), (after, current, new)]:
        again = checked_statement(binary, path, rendered)
        require(again["canonical"] == rendered and again["ast"] == item["ast"] and
                again["static"] == expected, (i, "canonical round trip"))
    require(old["stage"] == new["stage"] == "plpgsql-creation" and old["status"] == "unsupported"
            and code(old) == "plpgsql.creation_catalog", (i, old))
    require(old["bodyAssurance"] == new["bodyAssurance"] and
            new["bodyAssurance"]["stage"] == "plpgsql-body", (i, "body judgment changed"))
    if new["status"] == "valid":
        row = new["routineCompilation"]
        result = {k: row[k] for k in ("name", "args", "schema", "result", "set", "kind")}
        require(result == row, i)
    else:
        require(new["status"] == "invalid" and new["refutation"] == "plpgsql-registration", i)
        result = code(new)
    return (i, sql, rendered), new["bodyAssurance"], result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("baseline", "binary", "report-json"):
        parser.add_argument("--" + name, required=True, type=Path)
    args = parser.parse_args()
    hashes = binaries(args.baseline, args.binary)
    texts = corpus()
    jobs = [(i, texts[i]) for i in indices()]
    with TemporaryDirectory() as tmp, ThreadPoolExecutor(max_workers=2) as pool:
        path = Path(tmp) / "env.json"
        path.write_text(json.dumps(ENV))
        results = list(pool.map(lambda pair: compare(args.baseline, args.binary, path, pair), jobs))
    require(hashes == binaries(args.baseline, args.binary), "binary changed")
    pairs, bodies, outcomes = zip(*results, strict=True)
    require(len(results) == 494 and digest(pairs) == PIN and digest(bodies) == BODIES and
            digest(outcomes) == NATIVE, "population, body, or native outcome changed")
    counts = Counter("invalid" if isinstance(o, str) else "valid" for o in outcomes)
    breakdown = Counter(o if isinstance(o, str) else o["kind"] for o in outcomes)
    matrix = Counter((s["status"], "invalid" if isinstance(o, str) else "valid")
                     for s, o in zip(bodies, outcomes, strict=True))
    result = dict(schema=ENV, binaries=hashes, sourcePairsSha256=PIN, nativeResultsSha256=NATIVE,
                  bodyReportsSha256=BODIES, priorRegistration={"unsupported": len(pairs)},
                  currentRegistration=counts, outcomes=breakdown,
                  unchangedBody=Counter(b["status"] for b in bodies),
                  byBodyAndRegistration=[dict(body=b, registration=r, count=n)
                                         for (b, r), n in sorted(matrix.items())])
    args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("PL/pgSQL registration", dict(counts), "preserved bodies", dict(result["unchangedBody"]))


if __name__ == "__main__":
    main()
