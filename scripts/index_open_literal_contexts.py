#!/usr/bin/env python3
"""Recover open statement texts, AST kinds and all pending checks from a literal replay.

Ordinals are local to the original script. Reparse the enclosing scripts
under both profiles, including statements with only an open invocation.
The input comes exclusively from the reviewed driver inventory. No SQL
is submitted to a server.
"""
import argparse
from collections import Counter, defaultdict
import csv
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from audit_cli_literal_contexts import MODES, project, sources, stages
from check_assurance_cli import EXE
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require, strict_json
from check_postgresql_raw_actions_cli import digest


def parse(binary, sql, schema=None):
    command = [binary, "--postgres-typed"]
    if schema:
        command.extend(["--schema", schema])
    proc = subprocess.run(command, input=sql, capture_output=True, text=True, timeout=120, check=True)
    doc = strict_json(proc.stdout)
    require(not proc.stderr and doc["status"] == "typed" and doc["contextMode"] == "shared-snapshot",
            ("could not replay script", sha(sql)))
    return doc["statements"]


def read_index(directory, report, name, suffix):
    path = directory / ("literal-contexts" + suffix + ".tsv")
    require(digest(path) == report[name + "Sha256"], ("index mismatch", path))
    with path.open() as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def obligations(directory, report):
    entries = defaultdict(dict)
    identities = {}
    for row in read_index(directory, report, "deferred", "-deferred"):
        key = row["sqlSha256"], int(row["ordinal"])
        require(row["syntax"] == "typed" and key not in identities, ("untyped or repeated statement", key))
        identities[key] = row
        for mode in MODES:
            for label, suffix in [("outer", ""), ("body", "Body")]:
                field = mode + suffix
                if row[field] == "unsupported":
                    entries[key][mode + "." + label] = row[field + "Reason"]
    for row in read_index(directory, report, "stages", "-stages"):
        key = row["sqlSha256"], int(row["ordinal"])
        field = row["profile"] + "." + row["stage"]
        prior = identities.setdefault(key, row)
        require(row["statementSha256"] == prior["statementSha256"] and field not in entries[key],
                ("inconsistent stage", key, field))
        entries[key][field] = row["reason"]
    require(len(entries) == report["deferredAcrossStages"] and entries.keys() == identities.keys(),
            "incomplete deferred statement index")
    return entries, identities


def invocation(item, stage, reason):
    """Follow the owning judgment rather than assuming every caller belongs to a body."""
    owner = item["static"]
    if stage == "bodyInvocation":
        owner = owner["bodyAssurance"]
    caller = owner["invocationAssurance"]
    require(caller["status"] == "unsupported" and caller["diagnostic"]["code"] == reason,
            ("unexpected invocation", stage, reason))
    contract = caller["staticContract"]
    for field in ("conditions", "obligations"):
        values = contract[field]
        require(isinstance(values, list) and values and all(isinstance(v, str) and v.strip() for v in values),
                ("missing caller requirements", stage, reason, field))
    return contract


def collect_invocations(binary, schema, record, pair, output):
    for mode, item, context in zip(MODES, pair, (None, schema), strict=True):
        for stage in ("invocation", "bodyInvocation"):
            reason = record["open"].get(mode + "." + stage)
            if not reason:
                continue
            contract = invocation(item, stage, reason)
            canonical, = parse(binary, record["canonical"], context)
            require(canonical["ast"] == item["ast"] and invocation(canonical, stage, reason) == contract,
                    ("canonical invocation drift", record["sqlSha256"], record["ordinal"], mode, stage))
            output.append(dict(sqlSha256=record["sqlSha256"], ordinal=record["ordinal"],
                               statementSha256=record["statementSha256"], profile=mode, stage=stage,
                               reason=reason, contract=contract))


def run(binary, directory, schema, invocations=None):
    report_path = directory / "literal-contexts.json"
    report = json.loads(report_path.read_bytes())
    index = directory / "literal-contexts.tsv"
    require(digest(binary) == report["binarySha256"] and digest(index) == report["indexSha256"],
            "parser or source inventory changed")
    inventory = {sha(s): (s, drivers) for s, drivers in sources(index)[0].items()}
    entries, identities = obligations(directory, report)
    records = []
    for key in sorted({k for k, _ in entries}):
        sql, drivers = inventory[key]
        fresh = parse(binary, sql)
        explicit = parse(binary, sql, schema)
        for i, pair in enumerate(zip(fresh, explicit, strict=True), 1):
            missing = {}
            for mode, item in zip(MODES, pair, strict=True):
                for stage, (status, reason) in stages(project(item)).items():
                    if status not in ("valid", "invalid"):
                        missing[mode + "." + stage] = reason
            require(missing == entries.get((key, i), {}), ("diagnostic drift", key, i))
            if not missing:
                continue
            a, b = pair
            row = identities[key, i]
            text = sql.encode()[a["startByte"]:a["endByte"]].decode()
            require(a["source"] == b["source"] == text and sha(text) == row["statementSha256"] and
                    a["ast"] == b["ast"] and a["canonical"] == b["canonical"], ("identity drift", key, i))
            if "astSha256" in row:
                require(fingerprint(a["ast"]) == row["astSha256"] and sha(a["canonical"]) == row["canonicalSha256"],
                        ("statement drift", key, i))
            kind, = a["ast"].keys()
            records.append(dict(sqlSha256=key, ordinal=i, kind=kind, source=text, canonical=a["canonical"],
                                statementSha256=sha(text), astSha256=fingerprint(a["ast"]),
                                drivers=drivers.split(","), open=missing))
            if invocations is not None:
                collect_invocations(binary, schema, records[-1], pair, invocations)
    require(len(records) == len(entries) and digest(binary) == report["binarySha256"], "incomplete replay")
    return dict(binarySha256=report["binarySha256"], driverSha256=digest(Path(__file__)),
                replaySha256=digest(report_path), counts=Counter(r["kind"] for r in records), records=records)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--replay-dir", type=Path, required=True)
    parser.add_argument("--report-json", type=Path, required=True)
    parser.add_argument("--invocations-json", type=Path,
                        help="Verify outstanding invocation contracts on both spellings and export their premises.")
    args = parser.parse_args()
    invocations = [] if args.invocations_json else None
    if args.invocations_json and args.invocations_json.resolve() == args.report_json.resolve():
        parser.error("The statement and invocation reports need separate paths.")
    with TemporaryDirectory() as tmp:
        empty = Path(tmp) / "empty.json"
        empty.write_text('{"tables":[]}')
        result = run(args.binary, args.replay_dir, empty, invocations)
    args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    if invocations is not None:
        records = {(x["sqlSha256"], x["ordinal"]) for x in invocations}
        summary = dict(binarySha256=result["binarySha256"], driverSha256=result["driverSha256"],
                       openStatementsSha256=digest(args.report_json), occurrences=len(records),
                       profiles=Counter(x["profile"] for x in invocations), records=invocations)
        args.invocations_json.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
        print(len(invocations), "caller contracts for", len(records), "statement occurrences")
    print(len(result["records"]), "open occurrences in", len(result["counts"]), "AST kinds")
