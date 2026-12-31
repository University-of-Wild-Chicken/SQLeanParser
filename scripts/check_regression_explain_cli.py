#!/usr/bin/env python3
"""Compare supplied EXPLAIN analysis to PostgreSQL 16.15 without planning or executing queries."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from audit_supplied_statements import population, sha
from check_assurance_cli import EXE, ROOT
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import INPUT, INPUT_SHA, batch, describe, direct, verify

FORMS = "2bff05cb4775e321e7cf667717e658f2a91c8a32a78c22e332cc32a782b2941c"
NATIVE = "3495a0ab80a7c53ac23bab16166b9a48f27d51ee3d2dd20a26e2dea784d88ef6"
BASELINE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-30-plans-and-bodies/regression-explain.json"
BASELINE_SHA = "90283665317262926f65bb77937e5814435019a8e36dab5cf9fd02f6907191e7"
PRIOR_BINARY = "9bc4ab9c66094234624a214f552260d66156c70e7257ec3769ee4e8f4be65dbc"
RETAINED = {"tables": "831e25de7c2bee5ecc802725a69e06b1adb40e6fcca44576cf4919cce2fb65a1",
            "closed": "7e4fff46a16bf801e2431f14cb81b94ab9012fdf5cba0c727a290082187ae8e9"}
PINS = {"tables": "988e9cba1b31a4e9d2286d725586d31c93962d24fcd319e07d7704d8f45c17f7",
        "closed": "5c470e06cb569d2c5a77d8a69fd5b35aa51972ed5fcddcd8a2505da7f02dbb36"}
# Stable indices in the original 572 non-SELECTs. The previous checkpoint
# already corrected the two system-catalog rejections at 172 and 516.
HISTORICAL_PINS = {
    "tables": "8f8241bfe9eee3bf221aa1bc94f33e3bf8336c3d97e3a7f6a6654b5fbd4889f1",
    "closed": "d6ec3f9f8ef6214b7ebd49f34044f875ee609fde5ff44af5c7599f2e9b615270"}


def select(report, schema):
    pattern = re.compile(r"\b(?:" + "|".join(re.escape(t["name"]) for t in schema["tables"]) + r")\b", re.I)
    other = [r for r in population(report).values()
             if r["nativeNodeOrState"] != "SelectStmt" and pattern.search(r["sql"])]
    rows = {i: r for i, r in enumerate(other) if r["nativeNodeOrState"] == "ExplainStmt"}
    forms = [[i, r["locations"][0][:2], r["sql"], r["canonical"]] for i, r in rows.items()]
    require(len(other) == 572 and len(rows) == 327 and fingerprint(forms) == FORMS, "Changed EXPLAIN cohort")
    return rows


def reference(bins, schema, rows):
    answers = {}
    with local_cluster(bins) as db:
        for table in schema["tables"]:
            cols = ", ".join(c["name"] + " " + c["type"] for c in table["columns"])
            db.execute("CREATE TABLE " + table["name"] + "(" + cols + ")")
        for i, row in rows.items():
            a, b = [describe(db, row[key]) for key in ("sql", "canonical")]
            require(a == b, ("native round trip", i, row["sql"], a, b))
            answers[i] = a
    require(fingerprint(list(answers.values())) == NATIVE, "Changed plan descriptors or SQLSTATEs")
    return answers


def typed_reports(binary, path, rows):
    values = list(rows.values())
    results = [s for i in range(0, len(values), 24) for s in batch(binary, path, values[i:i+24], True)]
    return dict(zip(rows, results, strict=True))


def retained(results, key, pending):
    fixed = [[i, r] for i, r in results.items() if i not in pending]
    require(len(fixed) == 327 - len(pending) and fingerprint(fixed) == RETAINED[key],
            (key, "Changed earlier EXPLAIN decision"))
    for i in (172, 516):
        require(results[i]["status"] == "valid" and
                results[i].get("explainedProfile") == "sqlean-pg16-initial-relations-v0.1",
                ("False rejection of a system relation", i, results[i]))


def prior(binary, path, rows, key, base):
    before = typed_reports(binary, path, rows)
    retained(before, key, base["pendingIndices"])
    require(fingerprint(list(before.values())) == base["staticSha256"] and
            [i for i, r in before.items() if r["status"] == "unsupported"] == base["pendingIndices"],
            ("Changed prior reports", key))
    return before


def changed(binary, path, row, i, result):
    checked = direct(binary, path, row, result)
    expected = dict(result, assurance="executable", status="rejected")
    if result["status"] == "valid":
        expected.update(status="checked", typePrecision="family", evidence="checker-acceptance")
    require(checked == expected, ("EXPLAIN tier disagreement", i, result, checked))
    child = result.get("explainedProfile")
    require(child and result["externalConditions"] and result["profile"] == "sqlean-pg16-explain-v0.1",
            (i, result, checked))
    if result["status"] == "valid":
        require(result["outputColumns"] == [dict(name="QUERY PLAN", type="text", nullable=False)]
                and result["catalogUnchanged"] and result["outputCollations"] == ["default"], (i, result))
    else:
        errors = {"select.missing_routine_input": "supplied-relation-inputs",
                  "select.missing_relation": "select-dependencies", "postgresql.42883": "supplied-absent-call"}
        code = result["diagnostic"]["code"]
        require(code in errors and child == f"sqlean-pg16-{errors[code]}-v0.1", (i, result))
    return checked


def replay(args, key, path, rows, native, base):
    deferred = base["pendingIndices"]
    require(fingerprint(base) == HISTORICAL_PINS[key] and
            base["schemaSha256"] == fingerprint(json.loads(path.read_bytes())), ("Changed baseline", key))
    before = prior(args.prior_binary, path, rows, key, base) if args.prior_binary else None
    after = typed_reports(args.binary, path, rows)
    retained(after, key, deferred)
    for i, result in after.items():
        if result["status"] == "unsupported":
            require(i in deferred and (before is None or result == before[i]), ("Changed deferral", i, result))
        else:
            verify(result, native[i], rows[i]["sql"])
    resolved = [i for i in deferred if after[i]["status"] != "unsupported"]
    pending = [i for i in deferred if after[i]["status"] == "unsupported"]
    # The prefix retains the ordering of the previous direct-check digest.
    previous = sorted(base["resolvedIndices"] + base["correctedIndices"])
    reviewed = previous + resolved
    checked = [changed(args.binary, path, rows[i], i, after[i]) for i in reviewed]
    require(fingerprint(checked[:len(previous)]) == base["checkedSha256"],
            (key, "Changed prior checked reports"))
    return dict(counts=Counter(x["status"] for x in after.values()), retained=len(rows) - len(deferred),
                retainedSha256=RETAINED[key], historicalCorrectedIndices=base["correctedIndices"],
                correctedIndices=[], priorDeferred=len(deferred), resolved=Counter(after[i]["status"] for i in resolved),
                resolvedByProfile=Counter(after[i]["explainedProfile"] for i in resolved),
                resolvedIndices=resolved, pendingIndices=pending, pendingStates=Counter(native[i][0] for i in pending),
                pendingReasons=[after[i]["diagnostic"]["code"] for i in pending],
                reviewedIndices=reviewed, directAssuranceChecks=4 * len(checked), schemaSha256=base["schemaSha256"],
                priorStaticSha256=base["staticSha256"], priorCheckedSha256=base["checkedSha256"],
                staticSha256=fingerprint(list(after.values())), checkedSha256=fingerprint(checked))


def run(args):
    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    require(digest(INPUT) == INPUT_SHA and digest(BASELINE) == BASELINE_SHA, "Changed inventory or baseline")
    baseline = json.loads(BASELINE.read_bytes())
    if args.prior_binary:
        require(digest(args.prior_binary) == PRIOR_BINARY, "Wrong prior executable")
    schema = json.loads(INPUT.read_bytes())["schema"]
    rows = select(args.vendored_report, schema)
    native = reference(args.local_bin, schema, rows)
    index = [[i, *r["locations"][0][:2], sha(r["sql"]), native[i][0]] for i, r in rows.items()]
    require(baseline["binarySha256"] == PRIOR_BINARY and baseline["inventorySha256"] == INPUT_SHA and
            baseline["formsSha256"] == FORMS and baseline["nativeSha256"] == NATIVE and baseline["index"] == index,
            "EXPLAIN predecessor inputs changed")
    results = {}
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "schema.json"
        registry = dict(searchPath=["public"], definitions=[])
        for key, data in (("tables", schema), ("closed", dict(schema, routineRegistry=registry))):
            path.write_text(json.dumps(data))
            section = replay(args, key, path, rows, native, baseline[key])
            print(key, section["counts"], section["resolved"], section["resolvedByProfile"], flush=True)
            results[key] = section
    require(digest(args.binary) == binary and digest(args.local_bin / "postgres") == pg and
            (not args.prior_binary or digest(args.prior_binary) == PRIOR_BINARY), "Changed executables")
    return dict(binarySha256=binary, priorBinarySha256=PRIOR_BINARY, driverSha256=digest(Path(__file__)),
                serverVersion=160015, postgresCommit=COMMIT, postgresSha256=pg, formsSha256=FORMS,
                inventorySha256=INPUT_SHA, baselineSha256=BASELINE_SHA, nativeSha256=NATIVE,
                statements=len(rows), nativeChecks=2 * len(rows), typedForms=4 * len(rows),
                nativeStates=Counter(a[0] for a in native.values()),
                index=index, **results)


def options():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--prior-binary", type=Path)
    cli.add_argument("--vendored-report", type=Path, required=True)
    cli.add_argument("--report-json", type=Path)
    return cli.parse_args()


def main():
    args = options()
    report = run(args)
    for key in ("tables", "closed"):
        require(fingerprint(report[key]) == PINS[key], ("Changed EXPLAIN reports", key, fingerprint(report[key])))
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
