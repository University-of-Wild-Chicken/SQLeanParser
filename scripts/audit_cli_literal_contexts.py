#!/usr/bin/env python3
"""Check literal SQL scripts outside the two catalog surveys without executing them.

Only the PostgreSQL raw parser sees the SQL strings. SQLean checks each
statement independently against a shared snapshot, including statements
inside multi-command examples. The inventory retains source and driver
identities so later work can compare exactly the same populations.
"""
import argparse
import ast
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import csv
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from audit_additional_statement_inputs import candidates
from audit_initial_catalog_inputs import population
from check_assurance_cli import EXE
from check_literal_statement_coverage import literals
from array_json_evidence import reviewed as reviewed_array_json
from check_postgresql_bootstrap_cli import fingerprint, sha
from scalar_coercion_evidence import reviewed as reviewed_coercion
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require, strict_json
from check_postgresql_raw_actions_cli import BRIDGE, compile_oracle, digest
from check_postgresql_typed_script_cli import native_counts
from check_vendored_postgresql_cli import EXIT_CODES

START = re.compile(
    r"^(?:ABORT|ALTER|ANALY[ZS]E|BEGIN|CALL|CHECKPOINT|CLOSE|CLUSTER|COMMENT|COMMIT|COPY|CREATE|"
    r"DEALLOCATE|DECLARE|DELETE|DISCARD|DO|DROP|END|EXECUTE|EXPLAIN|FETCH|GRANT|IMPORT|INSERT|"
    r"LISTEN|LOAD|LOCK|MERGE|MOVE|NOTIFY|PREPARE|REASSIGN|REFRESH|REINDEX|RELEASE|RESET|REVOKE|"
    r"ROLLBACK|SAVEPOINT|SECURITY|SELECT|SET|SHOW|START|TABLE|TRUNCATE|UNLISTEN|UPDATE|VACUUM|"
    r"VALUES|WITH)\b", re.I)
MODES = ("fresh", "explicit")
# Once a nonempty int4multirange is checked directly, the stock lookup
# rejects the missing public.range_add_bounds function. The SQLSTATE is
# unchanged. Pin the complete reports in both environments.
RANGE_CALL = "a71807888ec2640488ec125adb3375903500f32b99993d6eaaf4bfee64e9cb21"
RANGE_BEFORE = "bbcd07bfd44a7380218625451b6a546cf5a45bf77c83b90ecec75870ace050bb"
RANGE_LOOKUP = {
    "fresh": "acb20c8e609e6b51eb4cd466e9ed7dce9f4e4cf0a758de3cbd221f7c90bf2e7e",
    "explicit": "2830209f9ea485b33c70ed282f2819018a1e75dfb87ea7341d38aeb733bbe5df",
}
# SELECT cardinality(1) now rejects the concrete non-array directly, before
# either catalog fallback. Preserve the exact error and both report hashes.
CARDINALITY_BEFORE = {
    "fresh": "385af84b3d4a84495c7adecb1a0dbfa0bd302c13d8fca270dd58e7722da97d88",
    "explicit": "cdc6171caca9d5c8661bc7978a569548a275f1d244190de182c2c7918324469b",
}
CARDINALITY_DIRECT = "60a889a9d389b90eaa2bff783ac498332ef46f8eba61cd01819f17509c4eb88b"
INDEX = ["sqlSha256", "drivers", "rawResult"]
DETAIL = ["sqlSha256", "ordinal", "statementSha256", "astSha256", "canonicalSha256", "syntax"] + [
    mode + suffix for mode in MODES for suffix in ("", "Reason", "Body", "BodyReason")]


def sources(frozen=None):
    found = defaultdict(set)
    for path in sorted(Path(__file__).resolve().parent.glob("check_*.py")):
        for text in literals(ast.parse(path.read_text())):
            if START.match(text) and "\x00" not in text:
                found[text.removesuffix(";").rstrip()].add(path.stem)
    if frozen is None:
        excluded = set(candidates()).union(*population())
        return {s: ",".join(sorted(found[s])) for s in sorted(found.keys() - excluded)}, None
    lookup = {sha(s): s for s in found}
    selected, raw = {}, {}
    with frozen.open() as f:
        reader = csv.DictReader(f, delimiter="\t")
        require(reader.fieldnames == INDEX, "invalid script inventory")
        for row in reader:
            key = row["sqlSha256"]
            require(key in lookup, ("missing literal", key))
            text = lookup[key]
            require(text not in selected and set(row["drivers"].split(",")) <= found[text], ("source drift", key))
            selected[text] = row["drivers"]
            raw[text] = row["rawResult"]
    return selected, raw


def project(item):
    check = item["static"]
    body = check.get("bodyAssurance", {})
    later = {}
    # Checking a body under a displayed binding is a separate judgment
    # from being able to supply the binding for a particular invocation.
    for stage, owner, field in (
            ("inline", check, "inlineCompilation"),
            ("invocation", check, "invocationAssurance"),
            ("bodyInvocation", body, "invocationAssurance")):
        if field in owner:
            entry = owner[field]
            later[stage] = (entry["status"], entry.get("diagnostic", {}).get("code", ""))
    return (check["status"], check.get("diagnostic", {}).get("code", ""),
            body.get("status", ""), body.get("diagnostic", {}).get("code", ""), fingerprint(check), later)


def evaluate(binary, schema, group):
    # Batch only simple, individually accepted one-statement strings.
    # Scripts or potential comment boundaries always get a separate call.
    texts = [text for text, _ in group]
    sql = ";\n".join(texts)
    args = ["--schema", schema] if schema else []
    p = subprocess.run([binary, "--postgres-typed", *args], input=sql, text=True,
                       capture_output=True, timeout=120)
    require(not p.stderr, (sha(sql), p.stderr[:150]))
    doc = strict_json(p.stdout)
    status = doc["status"]
    require(p.returncode == EXIT_CODES[status], (sha(sql), status))
    if status != "typed" or len(doc["statements"]) != sum(n for _, n in group):
        if len(group) > 1:
            mid = len(group) // 2
            return evaluate(binary, schema, group[:mid]) + evaluate(binary, schema, group[mid:])
        return [(status if status != "typed" else "statement-count", [])]
    require(doc["staticValidity"] == "per-statement" and doc["contextMode"] == "shared-snapshot", sha(sql))
    results = []
    offset = 0
    data = sql.encode()
    for text, count in group:
        parts = []
        for item in doc["statements"][offset:offset + count]:
            source = data[item["startByte"]:item["endByte"]].decode()
            require(source == item["source"] and (len(group) == 1 or source == text), ("source span", sha(text)))
            parts.append((sha(source), fingerprint(item["ast"]), sha(item["canonical"]), project(item)))
        results.append((status, parts))
        offset += count
    return results


def compare(binary, schema, group):
    two = [evaluate(binary, path, group) for path in (None, schema)]
    for (source, _), (left, a), (right, b) in zip(group, *two, strict=True):
        require(left == right and [x[:3] for x in a] == [x[:3] for x in b], ("syntax drift", sha(source)))
        yield sha(source), left, [(x[:3], x[3], y[3]) for x, y in zip(a, b, strict=True)]


def write_table(path, fields, rows):
    with path.open("w") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(fields)
        writer.writerows(rows)


def readings(binary, schema, groups, jobs):
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for group in pool.map(lambda g: list(compare(binary, schema, g)), groups):
            yield from group


def stages(record):
    outer, reason, body, body_reason, _, later = record
    checks = {"outer": (outer, reason), **later}
    if body:
        checks["body"] = body, body_reason
    return checks


def transitions(args, schema, groups, current):
    """Replay the same scripts, preserving syntax and each prior decided stage."""
    previous = args.prior_binary.resolve()
    before = digest(previous)
    fields = DETAIL[:5] + ["profile", "stage", "before", "priorReason", "after", "reason",
                           "priorReportSha256", "reportSha256"]
    reviewed = Counter()
    if args.reviewed_bindings:
        # A missing binding can become a fully inferred signature. Require
        # exact prior and current reports, including the query and AST hashes.
        with args.reviewed_bindings.open() as stream:
            reader = csv.reader(stream, delimiter="\t")
            require(next(reader, None) == fields, "invalid binding review header")
            reviewed.update(tuple(row) for row in reader)
        require(reviewed and all(n == 1 for n in reviewed.values()), "empty or duplicate binding review")
    rows, evidence, changed, added = [], [], set(), set()
    counts = {mode: Counter() for mode in MODES}
    original = Counter()
    seen = set()
    for key, state, parts in readings(previous, schema, groups, args.jobs):
        require(key in current and key not in seen, ("script mismatch", key))
        seen.add(key)
        original[state] += 1
        after, actual = current[key]
        if state == "typed":
            require(after == "typed" and len(parts) == len(actual), ("lost typed script", key))
        elif after != "typed":
            require(state == after, ("unresolved syntax changed", key, state, after))
        for ordinal, item in enumerate(actual, 1):
            identity, *new = item
            if state == "typed":
                prior_id, *old = parts[ordinal - 1]
                evidence.append((key, ordinal, prior_id, *old))
                require(prior_id == identity, ("AST, source or rendering changed", key, ordinal))
            else:
                added.add((key, ordinal))
                old = [None] * len(MODES)
            for mode, left, right in zip(MODES, old, new, strict=True):
                if left == right:
                    counts[mode]["unchanged"] += 1
                    continue
                a, b = stages(left) if left else {}, stages(right)
                require(a.keys() <= b.keys(), ("lost stage", key, ordinal, mode, a, b))
                if a == b:
                    expected = {
                        RANGE_CALL: (RANGE_BEFORE, RANGE_LOOKUP[mode]),
                        sha("SELECT cardinality(1)"): (CARDINALITY_BEFORE[mode], CARDINALITY_DIRECT),
                    }
                    known_failure = (a == {"outer": ("invalid", "postgresql.42883")}
                                     and (left[4], right[4]) == expected.get(key))
                    require(ordinal == 1 and (known_failure or (
                        a.keys() == {"outer"} and any(
                            reviewed("literal", key, mode, a["outer"], left[4], right[4])
                            for reviewed in (reviewed_array_json, reviewed_coercion)))),
                            ("unexplained report drift", key, ordinal, mode))
                    rows.append([key, ordinal, *identity, mode, "evidence", *a["outer"], *b["outer"],
                                 left[4], right[4]])
                    counts[mode]["evidence"] += 1
                    changed.add((key, ordinal))
                    continue
                for stage, result in b.items():
                    if a.get(stage) == result:
                        continue
                    prior, reason = a.get(stage, (state if left is None else "", ""))
                    row = [key, ordinal, *identity, mode, stage, prior, reason, *result,
                           left[4] if left else "", right[4]]
                    if prior in ("valid", "invalid"):
                        exact = tuple(map(str, row))
                        require(stage == "outer" and (prior, reason) == ("invalid", "parameter_binding")
                                and result == ("valid", "") and reviewed[exact] == 1,
                                ("changed prior decision", key, ordinal, mode, stage, prior, reason, result))
                        del reviewed[exact]
                    if stage in a:
                        require(result[0] in ("valid", "invalid"), ("changed outstanding obligation", key, stage))
                    counts[mode]["/".join((stage, prior or "new", result[0]))] += 1
                    rows.append(row)
                    changed.add((key, ordinal))
    require(seen == current.keys() and before == digest(previous), "prior replay incomplete")
    require(not reviewed, "unused binding review")
    write_table(args.changes, fields, sorted(rows))
    return dict(binarySha256=before, syntax=original, typedStatements=len(evidence),
                decisionsSha256=fingerprint(sorted(evidence)), changedStatements=len(changed),
                newlyTyped=len(added), profiles=counts, changesSha256=digest(args.changes))


def audit(args, tmp):
    texts, baseline = sources(args.inventory)
    bins, binary = args.local_bin.resolve(), args.binary.resolve()
    before = digest(binary)
    with connection(args) as pg:
        version, raw = native_counts(pg, compile_oracle(bins, tmp), list(texts))
    require(version == "160015" and (baseline is None or raw == baseline), "native inventory changed")
    index = [[sha(text), paths, raw[text]] for text, paths in texts.items()]
    write_table(args.index, INDEX, index)
    accepted = [(text, int(v.split("|")[1])) for text, v in raw.items() if v.startswith("00000|")]
    singles, groups = [], []
    for text, n in accepted:
        if n == 1 and all(marker not in text for marker in (";", "--", "/*")):
            singles.append((text, n))
        else:
            groups.append([(text, n)])
    groups += [singles[i:i+32] for i in range(0, len(singles), 32)]
    schema = tmp / "tables.json"
    schema.write_text('{"tables":[]}')
    print(len(texts), "strings,", len(accepted), "raw-accepted,", sum(n for _, n in accepted),
          "statements", flush=True)
    syntax, pending, outcomes, other = Counter(), [], [], []
    profiles = {m: dict(outer=Counter(), bodies=Counter(), reasons=Counter(),
                        additionalStages=defaultdict(Counter)) for m in MODES}
    current = {}
    for key, state, parts in readings(binary, schema, groups, args.jobs):
        require(key not in current, ("duplicate script", key))
        current[key] = (state, parts)
        syntax[state] += 1
        if state != "typed":
            pending.append([key, 0, "", "", "", state] + [""] * 8)
        for ordinal, (identity, fresh, explicit) in enumerate(parts, 1):
            outcomes.append((key, ordinal, identity, fresh, explicit))
            unresolved = False
            for mode, (status, reason, body, body_reason, _, later) in zip(MODES, (fresh, explicit), strict=True):
                counts = profiles[mode]
                counts["outer"][status] += 1
                if body:
                    counts["bodies"][body] += 1
                for stage, (stage_status, diagnostic) in later.items():
                    counts["additionalStages"][stage][stage_status] += 1
                    if stage_status not in ("valid", "invalid"):
                        other.append([key, ordinal, identity[0], mode, stage, stage_status, diagnostic])
                for decision, diagnostic in ((status, reason), (body, body_reason)):
                    if decision and decision not in ("valid", "invalid"):
                        unresolved = True
                        counts["reasons"][diagnostic or decision] += 1
            if unresolved:
                pending.append([key, ordinal, *identity, state, *fresh[:4], *explicit[:4]])
    require(sum(syntax.values()) == len(accepted) and before == digest(binary), "incomplete replay")
    write_table(args.deferred, DETAIL, sorted(pending))
    write_table(args.stages, ["sqlSha256", "ordinal", "statementSha256", "profile", "stage", "status", "reason"],
                sorted(other))
    open_rows = [r for r in pending if r[1]]
    open_ids = {tuple(r[:2]) for r in open_rows}
    stage_ids = {tuple(r[:2]) for r in other}
    result = dict(binarySha256=before, driverSha256=digest(Path(__file__)), postgresSha256=digest(bins / "postgres"),
                serverVersion=int(version), bridgeSha256=digest(BRIDGE), indexSha256=digest(args.index),
                deferredSha256=digest(args.deferred), stagesSha256=digest(args.stages),
                decisionsSha256=fingerprint(sorted(outcomes)),
                candidates=len(texts), drivers=len(set().union(*(set(s.split(",")) for s in texts.values()))),
                raw=Counter(v.split("|")[0] for v in raw.values()), acceptedScripts=len(accepted),
                multiStatementScripts=sum(n > 1 for _, n in accepted), nativeStatements=sum(n for _, n in accepted),
                syntax=syntax, typedStatements=len(outcomes), profiles=profiles, deferredStatements=len(open_rows),
                deferredScripts=len({r[0] for r in open_rows}), deferredTexts=len({r[2] for r in open_rows}),
                deferredStages=len(other), deferredAcrossStages=len(open_ids | stage_ids))
    if args.prior_binary:
        result["prior"] = transitions(args, schema, groups, current)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path, help="compare the same scripts with a prior executable")
    parser.add_argument("--changes", type=Path, help="write changes by script, ordinal, profile and stage")
    parser.add_argument("--reviewed-bindings", type=Path,
                        help="exact reviewed changes TSV for newly inferred parameter bindings")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--inventory", type=Path, help="replay this frozen source inventory")
    parser.add_argument("--index", type=Path, required=True)
    parser.add_argument("--deferred", type=Path, required=True)
    parser.add_argument("--stages", type=Path, required=True)
    parser.add_argument("--report-json", type=Path, required=True)
    options = parser.parse_args()
    if bool(options.prior_binary) != bool(options.changes):
        parser.error("--prior-binary and --changes must be supplied together")
    if options.reviewed_bindings and not options.prior_binary:
        parser.error("--reviewed-bindings requires a prior comparison")
    with TemporaryDirectory(prefix="sqlean-literal-checks-") as folder:
        report = audit(options, Path(folder))
    options.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["syntax"], report["deferredStatements"], "deferred statement occurrences")
