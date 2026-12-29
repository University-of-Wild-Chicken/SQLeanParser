#!/usr/bin/env python3
"""Index caller judgments separately from registration and caller-free checks.

Use the same concrete inputs as the three PostgreSQL-backed invocation
drivers. Only call the local parser here. The optional comparison runs both
binaries on exactly the same declaration, caller and schema.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
import check_command_invocation_cli as commands
import check_concrete_invocation_cli as polymorphic
from check_domain_production_pairs_cli import typed
import check_nominal_invocation_cli as nominal
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest


def inputs(binary, path, records):
    dynamic = {(r["source"], r["canonical"]): i for i, r in enumerate(records)
               if "plpgsql_dynamic_sql" in r["open"].values()}
    require(len(dynamic) == 40, "expected 40 different command frames")
    for forms, _, _, _, _, calls in commands.records(binary):
        yield dynamic[forms], "command", dict(tables=[], routineNamedCall=calls[0])

    indices = [i for i, r in enumerate(records) if "routine_polymorphic_invocation" in r["open"].values()]
    for i, pair in zip(indices, polymorphic.reviewed(binary, path), strict=True):
        require(pair["source"] == records[i]["source"], "wrong caller target")
        yield i, "polymorphic", dict(tables=[], routineNamedCall=pair["query"], routineRegistry=pair["registry"])

    local = nominal.population()
    for i, schema, _ in nominal.contexts():
        require(local[i] == records[i], "wrong local declaration")
        yield i, "domain" if i in nominal.DOMAINS else "row", schema


def verdict(answer):
    return dict(status=answer["status"], reason=answer.get("diagnostic", {}).get("code"))


def project(binary, path, record, schema):
    doc, = typed(binary, path, [record["source"]], schema)
    require(fingerprint(doc["ast"]) == record["astSha256"] and doc["canonical"] == record["canonical"],
            ("changed declaration", record["statementSha256"]))
    outer = doc["static"]
    checked = outer.get("bodyAssurance", outer)
    require("invocationAssurance" not in checked, ("pending nested call", checked))
    return dict(judgment=verdict(checked), registration=verdict(outer) if "bodyAssurance" in outer else None,
                checkedSha256=fingerprint(checked), staticSha256=fingerprint(outer))


def registration_added(old, seen):
    # Registration can succeed even when invocation fails. An unchanged
    # status code alone would miss lost descriptors or error evidence.
    return (old["registration"] == dict(status="unsupported", reason="plpgsql.creation_catalog")
            and seen["registration"] == dict(status="valid", reason=None)
            and old["judgment"] == seen["judgment"] and old["checkedSha256"] == seen["checkedSha256"])


def run(binary, prior, path):
    src = nominal.BASE / "open-statements.json"
    require(digest(src) == nominal.INDEX, "changed source inventory")
    data = json.loads(src.read_bytes())
    records = data["records"]
    before = digest(binary)
    earlier = digest(prior) if prior else None
    wanted = {i for i, row in enumerate(records) if any(k.lower().endswith("invocation") for k in row["open"])}
    rows = []
    for i, family, schema in inputs(binary, path, records):
        row = records[i]
        seen = project(binary, path, row, schema)
        require(seen["judgment"]["status"] in ("valid", "invalid"), (family, i, seen))
        result = dict(sqlSha256=row["sqlSha256"], ordinal=row["ordinal"], statementSha256=row["statementSha256"],
                      driverFamily=family, recordIndex=i, schema=schema, current=seen)
        if prior:
            old = project(prior, path, row, schema)
            require(old == seen or old["judgment"]["status"] == "unsupported" or registration_added(old, seen),
                    ("changed decision", i, old, seen))
            result["prior"] = old
        rows.append(result)
    require({r["recordIndex"] for r in rows} == wanted and len(wanted) == 78, "incomplete caller coverage")
    require(len({(r["recordIndex"], fingerprint(r["schema"])) for r in rows}) == len(rows) == 145,
            "duplicate or missing caller input")
    require(digest(binary) == before and (not prior or digest(prior) == earlier), "changed executable")
    profiles = {}
    for family in sorted({r["driverFamily"] for r in rows}):
        group = [r for r in rows if r["driverFamily"] == family]
        info = dict(occurrences=len({r["recordIndex"] for r in group}), contexts=len(group),
                    decisions=Counter(r["current"]["judgment"]["status"] for r in group),
                    pendingRegistrations=sum((r["current"]["registration"] or {}).get("status") == "unsupported"
                                             for r in group))
        if prior:
            info["newDecisions"] = sum(r["prior"]["judgment"]["status"] == "unsupported" for r in group)
            info["newRegistrations"] = sum(registration_added(r["prior"], r["current"]) for r in group)
            info["unchanged"] = sum(r["prior"] == r["current"] for r in group)
        require(info["pendingRegistrations"] == 0, ("open registration", family, info))
        profiles[family] = info
    return dict(binarySha256=before, priorBinarySha256=earlier, sourceIndexSha256=nominal.INDEX,
                driverSha256=digest(Path(__file__)), occurrences=len(wanted), contexts=len(rows),
                profiles=profiles, records=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--report-json", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as directory:
        report = run(args.binary, args.prior_binary, Path(directory) / "input.json")
    args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    for name, profile in report["profiles"].items():
        print(name, profile)
