#!/usr/bin/env python3
"""Compare registration and body decisions in the 92 nested-scope tests."""
from argparse import ArgumentParser, Namespace
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "scripts"))
from check_plpgsql_scoped_destinations_cli import (
    EMPTY, PRESERVED, WRITES, cases, code, digest, evidence, read, require,
)

CACHE = dict(tables=[dict(schema="public", name="cache", exposeUnqualified=True,
                          columns=[dict(name=n, type="int", nullable=False) for n in ("id", "val")])])


def describe(entry):
    if entry is None:
        return dict(status="untyped")
    body = entry["static"]["bodyAssurance"]
    return dict(status=body["status"], diagnostic=code(body), bodySha256=digest(body))


def compare(path, rows, schema, prior, current):
    empty = schema == EMPTY
    path.write_text(json.dumps(schema))
    before = read(Namespace(binary=prior, baseline=True), path, rows, empty)
    after = read(Namespace(binary=current, baseline=False), path, rows, empty)
    preserved, records = [], []
    changes = Counter()
    for i, (row, old, new) in enumerate(zip(rows, before, after, strict=True), 1):
        require(new is not None, i)
        body = new["static"]["bodyAssurance"]
        evidence(row, i, body, empty, preserved)
        a, b = describe(old), describe(new)
        changes[f"{a['status']} to {b['status']}"] += 1
        if old:
            # Neither compilation nor registration is inferred from success
            # assigning the destinations at first use.
            creation = lambda e: {k: v for k, v in e["static"].items() if k != "bodyAssurance"}
            require(creation(old) == creation(new), ("registration changed", i))
        records.append(dict(case=i, prior=a, current=b, bindings=body.get("scopedDestinations")))
    require(digest(preserved) == PRESERVED[empty], ("preserved", empty))
    for i, body in preserved:
        require(body == before[i-1]["static"]["bodyAssurance"], ("refusal changed", i))
    require(len(preserved) == (13 if empty else 9), ("preserved count", len(preserved)))
    return dict(schema=schema, transitions=changes, unchangedPriorRejections=[i for i, _ in preserved],
                prior=Counter(r["prior"]["status"] for r in records),
                current=Counter(r["current"]["status"] for r in records), cases=records)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, required=True)
    parser.add_argument("--binary", type=Path, required=True)
    parser.add_argument("--report-json", type=Path, required=True)
    args = parser.parse_args()
    rows = list(cases())
    require(len(rows) == len({r["sql"] for r in rows}) == 92, "fixture count")
    require(digest([r["sql"] for r in rows]) ==
            "77299fb31ca0f0795050f3490deed121240be069745394647d4abe545b2fd270", "changed inputs")

    def hashes():
        return dict(prior=sha256(args.baseline.read_bytes()).hexdigest(),
                    current=sha256(args.binary.read_bytes()).hexdigest())

    out = dict(binaries=hashes(), postgres="16.15", inputs=[
        dict(case=i, group=r["group"], sql=r["sql"], expectedFieldError=r["error"],
             needsCache=r["group"] in WRITES)
        for i, r in enumerate(rows, 1)])
    with TemporaryDirectory() as tmp:
        for name, schema in (("matched", CACHE), ("empty", EMPTY)):
            data = compare(Path(tmp) / "schema.json", rows, schema, args.baseline, args.binary)
            print(name, data["prior"], data["current"], data["transitions"])
            out[name] = data
    require(hashes() == out["binaries"], "binary changed during replay")
    args.report_json.write_text(json.dumps(out, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    main()
