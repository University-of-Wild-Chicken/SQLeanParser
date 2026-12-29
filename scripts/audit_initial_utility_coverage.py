#!/usr/bin/env python3
"""Compare the distinct utility and settings controls across both parser profiles.

This audit only invokes the typed parser. Run the corresponding PostgreSQL
drivers separately for the native observations, including COPY siblings.
"""
import argparse
from collections import Counter
import csv
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_isolation_settings_cli import ROUNDING, BOUNDARIES
from check_initial_search_methods_cli import CASES as SEARCH
from check_initial_utility_destinations_cli import CASES as DESTINATIONS
from check_initial_utility_environment_cli import LOCAL, PACKAGE, ABSENT, STREAM
from check_initial_utility_namespace_cli import CASES as NAMESPACE
from check_initial_utility_state_cli import CASES as STATE
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest


def groups():
    index = {}
    for name, cases in (("local", LOCAL), ("extension", PACKAGE), ("offline", ABSENT),
                        ("transfer", STREAM), ("state", STATE), ("namespace", NAMESPACE),
                        ("destination", DESTINATIONS), ("search", SEARCH)):
        for sql, *_ in cases:
            index.setdefault(sql, []).append(name)
    for sql in ROUNDING + BOUNDARIES:
        require(sql not in index, ("duplicate setting", sql))
        index[sql] = ["rounding" if sql in ROUNDING else "boundary"]
    return index


def observe(binary, texts, schema, path):
    primary = typed(binary, path, texts, schema)
    canonical = typed(binary, path, [r["canonical"] for r in primary], schema)
    rows = []
    for sql, a, b in zip(texts, primary, canonical, strict=True):
        require(all(a[k] == b[k] for k in ("ast", "static", "canonical")), ("round trip", sql))
        view = a["static"]
        rows.append(dict(ast=fingerprint(a["ast"]), canonical=a["canonical"], status=view["status"],
                         reason=view.get("diagnostic", {}).get("code", ""), static=fingerprint(view),
                         conditions=bool(view.get("externalConditions"))))
    return rows


def audit(binary, previous, path):
    members = groups()
    texts = list(members)
    summary, index, resolved = {}, [], set()
    signatures = None
    for profile, schema in (("fresh", None), ("explicit", {"tables": []})):
        after = observe(binary, texts, schema, path)
        seen = [(r["ast"], r["canonical"]) for r in after]
        require(signatures is None or signatures == seen, "catalog-dependent syntax")
        signatures = seen
        before = observe(previous, texts, schema, path) if previous else []
        counts = Counter()
        for i, (sql, row) in enumerate(zip(texts, after, strict=True)):
            status = row["status"]
            require(status in ("valid", "invalid"), (sql, row))
            prior = before[i] if before else {}
            if prior:
                require((prior["ast"], prior["canonical"]) == seen[i], ("typed tree changed", sql))
                if prior["status"] != status:
                    require(prior["status"] == "unsupported" and row["conditions"], (profile, sql, prior, row))
                    resolved.add(sql)
                    counts[status] += 1
            index.append(dict(profile=profile, groups=",".join(members[sql]), sql=sql,
                              canonical=row["canonical"], astSha256=row["ast"], before=prior.get("status", ""),
                              previousReason=prior.get("reason", ""), after=status, reason=row["reason"],
                              beforeSha256=prior.get("static", ""), afterSha256=row["static"]))
        summary[profile] = dict(after=Counter(r["status"] for r in after))
        if previous:
            summary[profile].update(before=Counter(r["status"] for r in before), resolved=counts,
                unchanged=sum(a == b for a, b in zip(before, after, strict=True)))
    result = dict(distinct=len(texts), binarySha256=digest(binary), profiles=summary,
                  syntaxSha256=fingerprint(signatures), groupSizes=Counter(k for v in members.values() for k in v))
    if previous:
        result.update(priorBinarySha256=digest(previous), distinctResolved=len(resolved))
    return result, index


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--report-json", type=Path)
    parser.add_argument("--index", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report, rows = audit(args.binary, args.prior_binary, Path(tmp) / "tables.json")
    if args.index:
        with args.index.open("w", newline="") as f:
            writer = csv.DictWriter(f, list(rows[0]), delimiter="\t", lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)
        report["indexSha256"] = digest(args.index)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
