#!/usr/bin/env python3
"""Check nested SELECT inputs and EXPLAIN wrappers with supplied PostgreSQL regression tables."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from audit_supplied_statements import sha
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_regression_explain_cli import BASELINE, BASELINE_SHA, PRIOR_BINARY
from check_regression_tables_cli import INPUT, INPUT_SHA, describe, direct, verify
from check_vendored_postgresql_cli import collect

INDICES = (71, 171, 239, 240, 244, 245, 261, 479)
SAMPLES = "07ad88ccf1b4227c2a51832f975a34eb2c835f47b094b3f3a746cf6c3033ce75"
SYNTAX = "55832c6464e8129c603063d06b3fcdd13c803408e38030ac1052fe2a2a7acffd"
NATIVE = "4adff30e634c3f43c9036d99388800a1dbf21d565bc113de74d75f38c2369588"
BEFORE = "3ed33a9b4172423c5a2cbdc8e76dc4b1eb6d1bf912318f5f7b3addf20b1be455"
RETAINED = "f79682af2030464e6147eab8e15fb0eea7136a008348d6b175ba0097deeb0e66"
PROFILE = "sqlean-pg16-supplied-nested-scopes-v0.1"


def queries():
    require(digest(BASELINE) == BASELINE_SHA, "Changed source index")
    index = {i: (path, line, h) for i, path, line, h, _ in json.loads(BASELINE.read_bytes())["index"]}
    commit, _, sources, _ = collect()
    require(commit == COMMIT, "Changed PostgreSQL version")
    by_hash = {sha(text): text for text in sources}
    plain = {}
    for i in INDICES:
        path, line, key = index[i]
        sql = by_hash[key]
        require(sources[sql][0][:2] == (path, line), (path, line))
        plain[i], matches = re.subn(r"^explain\s*\([^)]+\)\s*", "", sql, flags=re.I)
        require(matches == 1 and plain[i].lower().startswith("select"), sql)
        yield f"regression-{i}", plain[i], sql

    def variants():
        yield "row-values", 71, "(null,null)", "(2,null)"
        yield "grouping", 171, "v.x + f1", "f1 + v.x"
        yield "left-using", 239, "full join", "left join"
        yield "inner-using", 240, "full join", "inner join"
        yield "outer-predicate", 244, "x0.f1 = 1", "x0.f1 = t3.q2"
        yield "grouped-source", 245, "left join", "inner join"
        yield "set-arm", 261, "x.q1", "x.q2"
        yield "row-number", 479, "over()", "over(order by b.unique2)"
        yield "row-width", 71, "(1,1001)", "(1,1001,2)"
        yield "row-type", 71, "(1,1001)", "(true,1001)"
        yield "row-unknown", 71, "(1,1001)", "('not-int',1001)"
        yield "group-key", 171, "sets (1,", "sets (2,"
        yield "missing-lateral", 171, "lateral ", ""
        yield "using-unknown", 239, "using (c1)", "using (bad)"
        yield "using-repeat", 239, "using (c1)", "using (c1,c1)"
        yield "hidden-alias", 240, "j.c1", "i42.c1"
        yield "hidden-sibling", 244, "x0.f1 = 1", "t1.q1 = 1"
        yield "outer-unknown", 244, "x0.f1", "x0.unknown_column"
        yield "ungrouped", 245, "f1 from int4_tbl group by f1", "q1 as f1 from int8_tbl group by q2"
        yield "group-position", 245, "group by f1", "group by 2"
        yield "nonlateral", 261, "lateral ", ""
        yield "set-width", 261, "select q2 from int8_tbl", "select q2,q1 from int8_tbl"
        yield "row-subquery-width", 479, "unique1, row_number()", "row_number()"
        yield "window-unknown", 479, "over()", "over(order by b.unknown_column)"

    for label, i, old, new in variants():
        require(plain[i].count(old) == 1, (i, old, plain[i]))
        sql = plain[i].replace(old, new)
        yield label, sql, "EXPLAIN (COSTS OFF) " + sql


def snapshot(args, path, forms, prior=False):
    binary = args.prior_binary if prior else args.binary
    items = typed(binary, path, forms)
    printed = typed(binary, path, [item["canonical"] for item in items])
    for sql, item, back in zip(forms, items, printed, strict=True):
        require(item["ast"] == back["ast"] and item["canonical"] == back["canonical"]
                and item["static"] == back["static"], ("typed round trip", sql))
    for query, plan in zip(items[::2], items[1::2], strict=True):
        require(query["ast"]["query"]["query"] == plan["ast"]["explain"]["query"],
                ("changed EXPLAIN child", query["canonical"]))
    require(fingerprint([[x["ast"], x["canonical"]] for x in items]) == SYNTAX, "Changed nested input syntax")
    return [item["static"] for item in items], [item["canonical"] for item in items]


def reference(bins, schema, forms, printed):
    answers = []
    with local_cluster(bins) as db:
        for table in schema["tables"]:
            cols = ", ".join(c["name"] + " " + c["type"] for c in table["columns"])
            db.execute("CREATE TABLE " + table["name"] + "(" + cols + ")")
        for sql, canonical in zip(forms, printed, strict=True):
            # Only Parse/Describe. No query reaches Bind or Execute.
            a, b = describe(db, sql), describe(db, canonical)
            require(a == b, ("native round trip", sql, a, b))
            answers.append(a)
    require(fingerprint(answers) == NATIVE, "Changed PostgreSQL nested input descriptions or SQLSTATEs")
    return answers


def success(result, plan, label):
    detail = label, result
    cols = result["outputColumns"]
    require(result["catalogUnchanged"] and result["externalConditions"], detail)
    if plan:
        require(result["profile"] == "sqlean-pg16-explain-v0.1" and result.get("explainedProfile") == PROFILE
                and cols == [dict(name="QUERY PLAN", nullable=False, type="text")]
                and result["outputCollations"] == ["default"], detail)
    else:
        require(result["profile"] == PROFILE and
                result["outputCollations"] == ["C" if c["type"] == "name" else None for c in cols], detail)
        # Parse/Describe exposes type OIDs and modifiers, but no nullability.
        # The chosen fields are nullable inputs or projections of such inputs,
        # with the exception of COUNT and EXISTS.
        require(all(c["nullable"] == (c["name"] not in ("count", "exists")) for c in cols), detail)


def earlier(static, labels):
    # Both SELECT/EXPLAIN pairs for missing-lateral and nonlateral
    # already reject the hidden sibling reference with 42P01.
    fixed = [[i, row] for i, row in enumerate(static) if labels[i // 2] in ("missing-lateral", "nonlateral")]
    require(fingerprint(fixed) == RETAINED, "Changed non-lateral rejection")
    return {i for i, _ in fixed}


def replay(binary, path, labels, forms, printed, native, static, prior):
    fixed = earlier(static, labels)
    decisions = []
    for i, (sql, canonical, obs, result) in enumerate(zip(forms, printed, native, static, strict=True)):
        label = labels[i // 2]
        if result["status"] == "unsupported":
            require(obs[0] != "00000" and result["evidence"] == "none" and "outputColumns" not in result
                    and (prior is None or prior[i] == result), ("Unexpected deferral", label, sql, obs, result))
            continue
        verify(result, obs, sql)
        if i in fixed:
            continue
        if result["status"] == "valid":
            success(result, i % 2, label)
        checked = direct(binary, path, dict(sql=sql, canonical=canonical), result)
        require(checked["profile"] == result["profile"] and
                checked.get("explainedProfile") == result.get("explainedProfile"), (label, result, checked))
        decisions.append([i, checked])
    return dict(counts=Counter(x["status"] for x in static), retained=len(fixed),
                resolved=Counter(static[i]["status"] for i, _ in decisions),
                staticSha256=fingerprint(static), checkedSha256=fingerprint(decisions),
                directAssuranceChecks=4 * len(decisions))


def run(args, root):
    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    require(digest(INPUT) == INPUT_SHA, "Changed inventory")
    if args.prior_binary:
        require(digest(args.prior_binary) == PRIOR_BINARY, "Changed prior binary")
    schema = json.loads(INPUT.read_bytes())["schema"]
    samples = list(queries())
    require(len(samples) == 32 and fingerprint(samples) == SAMPLES, "Changed nested inputs")
    labels = [s[0] for s in samples]
    forms = [text for _, query, plan in samples for text in (query, plan)]
    registry = dict(searchPath=["public"], definitions=[])
    path = root / "schema.json"
    report, native = {}, None
    for key, env in (("tables", schema), ("closed", dict(schema, routineRegistry=registry))):
        path.write_text(json.dumps(env))
        prior = None
        if args.prior_binary:
            prior, _ = snapshot(args, path, forms, prior=True)
            require(fingerprint(prior) == BEFORE and earlier(prior, labels) ==
                    {i for i, r in enumerate(prior) if r["status"] != "unsupported"}, ("Prior drift", key))
        static, printed = snapshot(args, path, forms)
        if native is None:
            native = reference(args.local_bin, schema, forms, printed)
        report[key] = replay(args.binary, path, labels, forms, printed, native, static, prior)
    require(binary == digest(args.binary) and pg == digest(args.local_bin / "postgres")
            and (not args.prior_binary or digest(args.prior_binary) == PRIOR_BINARY), "Changed executable")
    size = len(forms)
    counts = sum((x["counts"] for x in report.values()), Counter())
    resolved = sum((x["resolved"] for x in report.values()), Counter())
    return dict(counts=counts, resolved=resolved, serverVersion=160015, postgresCommit=COMMIT, postgresSha256=pg, binarySha256=binary,
                driverSha256=digest(Path(__file__)), priorBinarySha256=PRIOR_BINARY, priorStaticSha256=BEFORE,
                retainedSha256=RETAINED,
                inventorySha256=INPUT_SHA, regressionIndices=INDICES, variants=len(samples) - len(INDICES),
                labels=labels, inputsSha256=SAMPLES, contexts=2 * size, syntaxSha256=SYNTAX, nativeSha256=NATIVE,
                nativeChecks=2 * size, nativeStates=Counter(x[0] for x in native), typedChecks=4 * size,
                directAssuranceChecks=sum(part["directAssuranceChecks"] for part in report.values()), **report)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(args, Path(tmp))
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("Nested inputs", report["contexts"], report["tables"]["counts"], report["closed"]["counts"])


if __name__ == "__main__":
    main()
