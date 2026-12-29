#!/usr/bin/env python3
"""Replay a fixed sample of SQL literals from initial-catalog test drivers.

The input index pins each SQL string by hash and records the owning constant.
Read literals from the Python syntax tree without importing the sampled drivers.
This is a parser audit. It never sends the sampled strings to a server.
"""
import argparse
import ast
from collections import Counter
import csv
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_postgresql_extension_statements import analyze
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from array_json_evidence import reviewed as reviewed_array_json
from check_postgresql_bootstrap_cli import fingerprint, sha
from scalar_coercion_evidence import reviewed as reviewed_coercion
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

SCRIPTS = Path(__file__).resolve().parent
INPUTS = (SCRIPTS.parent / "docs/corpus/typed-coverage-v0.37/2026-12-27-catalog-inputs/inputs.tsv")
INPUTS_SHA = "c771cb6bb7ff691806ea164c7f1114b8c802a09e2618c04cc09e0ab681a7b171"
TYPED_SHA = "915f157d5fe7e6e3b0a23d3532cbdf0268f4d87ccfd15adca746bc037f3162a5"

# These two call failures now follow from literal conversion alone. Pin both
# spellings of each old conditional report and its replacement. The call
# drivers also compare the SQLSTATE with PostgreSQL Parse/Describe.
TSQUERY_INPUTS = {
    "SELECT tsquery('a <-> (b')": dict(
        sqlstate="42601",
        fresh="feb56d3fa6a607e13d54085eaf28a9e2cc5069f419f4ba54268cb5593ca90aef",
        explicit="8565e9593e5d1c9c4a203f9d1710ebc7465249e296afa7f478bb6fe4af33fdfe",
        literal="18f2a445e186b7b7d23d04a964f96782726b49163bbe070ad72db58a7e1def5e"),
    "SELECT tsquery('a <16385> b')": dict(
        sqlstate="22023",
        fresh="f41770ac57a9a92f3de79b6ca1fc03b3611de144d714d8995d5a60860f2d373c",
        explicit="94dc02f4c9956d786e997e53c7ce8253bb63443dafe6c90c681cffb5c103a86a",
        literal="c7ba055ffdb1ed0b92d10e256505b57fec470180636da13cdae1105c6a2510fb"),
}


def population():
    require(digest(INPUTS) == INPUTS_SHA, "changed catalog input manifest")
    with INPUTS.open() as f:
        records = list(csv.DictReader(f, delimiter="\t"))
    by_group = {}
    for row in records:
        for key in row["driverGroups"].split(","):
            by_group.setdefault(key, set()).add(row["sqlSha256"])
    found = {}
    for name in sorted({k.split(".")[0] for k in by_group}):
        tree = ast.parse((SCRIPTS / f"{name}.py").read_text())
        for item in tree.body:
            if not isinstance(item, ast.Assign) or not isinstance(item.value, (ast.List, ast.Tuple, ast.Dict, ast.Set)):
                continue
            group = name + "." + ast.unparse(item.targets[0])
            if group not in by_group:
                continue
            for node in ast.walk(item.value):
                if isinstance(node, ast.Constant) and isinstance(node.value, str):
                    sql = node.value.strip().removesuffix(";").rstrip()
                    key = sha(sql)
                    if key in by_group[group]:
                        found[key] = sql
                        by_group[group].remove(key)
    require(not any(by_group.values()), ("missing literals", {k: v for k, v in by_group.items() if v}))
    require(len(found) == len(records) == 2819, "changed catalog sample")
    texts = [found[r["sqlSha256"]] for r in records if r["syntax"] == "typed"]
    fragments = [found[r["sqlSha256"]] for r in records if r["syntax"] == "grammar-rejected"]
    require(fingerprint(texts) == TYPED_SHA and len(texts) == 2801 and len(fragments) == 18, "changed cohort")
    return texts, fragments


def state(row):
    return row.get("status", ""), row.get("diagnostic", {}).get("code", "")


def spelling_independent(view):
    # These catalog fields store SQL text verbatim, including its spelling.
    # Compare the full, unmodified evidence for each spelling across builds.
    result = view.copy()
    for key in ("outputRoutine", "inlineCompilation"):
        if key in result:
            result[key] = {k: v for k, v in result[key].items() if k != "source"}
    if "outputPreparedState" in result:
        prepared = result["outputPreparedState"].copy()
        prepared["statements"] = [{k: v for k, v in r.items() if k != "sql"} for r in prepared["statements"]]
        result["outputPreparedState"] = prepared
    return result


def observe(binary, texts, schema, path):
    primary = typed(binary, path, texts, schema)
    canonical = typed(binary, path, [r["canonical"] for r in primary], schema)
    rows = []
    for sql, a, b in zip(texts, primary, canonical, strict=True):
        require(a["source"] == sql, ("wrong span", sha(sql)))
        require(a["canonical"] == b["canonical"], ("unstable rendering", sha(sql)))
        outer, printed = a["static"], b["static"]
        require(spelling_independent(outer) == spelling_independent(printed), ("changed contract", sha(sql)))
        body = outer.get("bodyAssurance", {})
        rows.append(dict(syntax=(fingerprint(a["ast"]), sha(a["canonical"]), fingerprint(b["ast"])),
                         outer=state(outer), body=state(body), report=fingerprint([outer, printed]),
                         creation=fingerprint([{k: v for k, v in value.items() if k != "bodyAssurance"}
                                               for value in (outer, printed)]),
                         outerConditions=bool(outer.get("externalConditions")),
                         bodyConditions=bool(body.get("externalConditions"))))
    return rows


def counts(rows):
    return dict(outer=Counter(r["outer"][0] for r in rows),
                bodies=Counter(r["body"][0] for r in rows if r["body"][0]),
                pending=Counter(r["outer"][1] for r in rows if r["outer"][0] == "unsupported"),
                pendingBodies=Counter(r["body"][1] for r in rows if r["body"][0] == "unsupported"))


# PostgreSQL rejects each call during lookup. The full report pair for
# both spellings now carries the native SQLSTATE in place of the generic
# function_signature diagnostic. check_initial_call_contexts_cli checks
# the corresponding Parse/Describe responses in a private cluster.
SCALAR_NO_MATCH = frozenset((
    "SELECT SUBSTRING('abc')", "SELECT SUBSTRING()", "SELECT abs(true)",
    "SELECT lower(1)", "SELECT substr('a')", "SELECT substr('abc','b'::TEXT)",
))


def compare(texts, prior, after, profile, resolved, pending, index):
    changed = {"outer": Counter(), "body": Counter()}
    evidence = []
    for sql, a, b in zip(texts, prior, after, strict=True):
        h = sha(sql)
        require(a["syntax"] == b["syntax"], ("changed syntax", profile, h))
        if sql in SCALAR_NO_MATCH and a["report"] != b["report"]:
            require(a["outer"] == ("invalid", "function_signature")
                    and b["outer"] == ("invalid", "postgresql.42883")
                    and a["body"] == b["body"] == ("", "")
                    and a["creation"] == a["report"] == "c4d983bee38d393a1e9506f253510bfdec4245ee03225f99898edb5be16d64c5"
                    and b["creation"] == b["report"] == "0672291d588868976794d65d381b9f6b11d339fdf8886d33dd0508a58e198527",
                    ("changed scalar diagnostic", profile, h, a, b))
            evidence.append(dict(sqlSha256=h, sqlstate="42883", priorDiagnostic="function_signature",
                                 priorReportSha256=a["report"], reportSha256=b["report"]))
            continue
        if sql in TSQUERY_INPUTS and a["report"] != b["report"]:
            pin = TSQUERY_INPUTS[sql]
            require(a["outer"] == b["outer"] == ("invalid", "postgresql." + pin["sqlstate"])
                    and a["body"] == b["body"] == ("", "")
                    and a["creation"] == a["report"] == pin[profile]
                    and b["creation"] == b["report"] == pin["literal"],
                    ("unexpected literal evidence", profile, h, a, b))
            evidence.append(dict(sqlSha256=h, sqlstate=pin["sqlstate"],
                                 priorReportSha256=a["report"], reportSha256=b["report"]))
            continue
        if a["report"] != b["report"] and any(
                reviewed("catalog", h, profile, a["outer"], a["report"], b["report"])
                for reviewed in (reviewed_array_json, reviewed_coercion)):
            require(a["outer"] == b["outer"] and a["body"] == b["body"] == ("", "")
                    and a["creation"] == a["report"] and b["creation"] == b["report"],
                    ("changed catalog decision", profile, h))
            evidence.append(dict(sqlSha256=h, sqlstate=a["outer"][1].removeprefix("postgresql.") or "00000",
                                 priorReportSha256=a["report"], reportSha256=b["report"]))
            continue
        if a["outer"][0] != "unsupported":
            require(a["creation"] == b["creation"], ("changed decision", profile, h, a["outer"], b["outer"]))
        for target in changed:
            old, new = a[target], b[target]
            if old == new:
                if new[0] == "unsupported":
                    pending.add(h)
                continue
            require(old[0] == "unsupported" and new[0] in ("valid", "invalid") and b[target + "Conditions"],
                    ("unexpected change", profile, h, target, old, new))
            changed[target][new[0]] += 1
            resolved.add(h)
        if a["report"] != b["report"]:
            require(a["outer"] != b["outer"] or a["body"] != b["body"], ("changed evidence", profile, h))
        if "unsupported" in (a["outer"][0], a["body"][0]):
            index.append(dict(profile=profile, sqlSha256=h, astSha256=b["syntax"][0], canonicalSha256=b["syntax"][1],
                              before=a["outer"][0], oldReason=a["outer"][1], after=b["outer"][0], reason=b["outer"][1],
                              bodyBefore=a["body"][0], oldBodyReason=a["body"][1],
                              bodyAfter=b["body"][0], bodyReason=b["body"][1],
                              priorReportSha256=a["report"], reportSha256=b["report"]))
    return changed, evidence


def audit(binary, previous, path):
    texts, fragments = population()
    result = dict(inputsSha256=INPUTS_SHA, binarySha256=digest(binary), typed=len(texts),
                  typedSqlSha256=TYPED_SHA, excluded=len(fragments), profiles={})
    if previous:
        result["priorBinarySha256"] = digest(previous)
    index, resolved, pending = [], set(), set()
    syntax = None
    for name, schema in (("fresh", None), ("explicit", {"tables": []})):
        path.write_text(json.dumps(schema))
        for exe in ([previous, binary] if previous else [binary]):
            excluded = analyze(exe, path if schema else None, fragments)
            require(all(v["syntax"] == "grammar-rejected" for v in excluded.values()), "fragment status changed")
        after = observe(binary, texts, schema, path)
        observed = fingerprint([r["syntax"] for r in after])
        require(syntax in (None, observed), "catalog-dependent syntax")
        syntax = observed
        # Two quoted SQL bodies store rendered inner SQL in the AST. A
        # varchar range option changes from a typed value to a keyword.
        # Keep all three visible and require both ASTs to match the baseline.
        spelling = [sha(q) for q, row in zip(texts, after, strict=True) if row["syntax"][0] != row["syntax"][2]]
        result["differentRenderedAst"] = spelling
        summary = dict(after=counts(after), reportsSha256=fingerprint([r["report"] for r in after]))
        before = observe(previous, texts, schema, path) if previous else after
        changes, evidence = compare(texts, before, after, name, resolved, pending, index)
        if previous:
            summary.update(before=counts(before), resolved=changes,
                           priorReportsSha256=fingerprint([r["report"] for r in before]))
            if evidence:
                summary["evidenceChanges"] = evidence
        result["profiles"][name] = summary
        print(name, json.dumps(summary, sort_keys=True), flush=True)
    result.update(syntaxSha256=syntax, distinctPending=len(pending))
    if previous:
        result.update(distinctResolved=len(resolved), distinctFullyResolved=len(resolved - pending),
                      distinctPriorPending=len(resolved | pending))
    return result, index


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--report-json", type=Path)
    parser.add_argument("--index", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report, rows = audit(args.binary, args.prior_binary, Path(tmp) / "empty.json")
    if args.index:
        with args.index.open("w", newline="") as f:
            if rows:
                writer = csv.DictWriter(f, list(rows[0]), delimiter="\t", lineterminator="\n")
                writer.writeheader()
                writer.writerows(rows)
        report["indexSha256"] = digest(args.index)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["typed"], "typed inputs,", report["distinctPending"], "with a remaining obligation")


if __name__ == "__main__":
    main()
