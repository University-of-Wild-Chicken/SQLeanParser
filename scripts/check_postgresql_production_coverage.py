#!/usr/bin/env python3
"""Replay all source-reachable reductions and check the lone token-only production."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess

from check_postgresql_grammar_cli import COMMIT, COMMON, EXE, FIXTURES, ROOT, require, strict_json
from check_postgresql_grammar_modes_cli import ACCEPTED, ROOTS, check_report
from inventory_postgresql_grammar import c_tokens, load_manifest, verify_sources


WITNESSES = FIXTURES / "production_witnesses.jsonl"


def digest(path):
    checksum = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            checksum.update(chunk)
    return checksum.hexdigest()


def witnesses(data):
    rows, ids, inputs = [], set(), set()
    for line, raw in enumerate(data.removesuffix(b"\n").split(b"\n"), 1):
        row = strict_json(raw)
        require(isinstance(row, dict) and set(row) == {"id", "mode", "sql"},
                f"line {line}: expected only id, mode, sql")
        require(isinstance(row["id"], str) and row["id"] and row["id"] not in ids,
                f"line {line}: missing or duplicate witness ID")
        require(isinstance(row["mode"], str) and row["mode"] in ROOTS
                and isinstance(row["sql"], str), f"line {line}: invalid mode or SQL")
        key = (row["mode"], row["sql"])
        require(key not in inputs, f"line {line}: duplicate mode and SQL")
        rows.append(row)
        ids.add(row["id"])
        inputs.add(key)
    require(rows, "empty witness population")
    return rows


def denominator():
    data = strict_json((FIXTURES / "inventory.json").read_bytes())
    manifest = load_manifest(FIXTURES)
    verify_sources(FIXTURES, manifest)
    require(data["upstream"]["commit"] == COMMIT and data["inputs"] == manifest["files"],
            "inventory drift from pinned PostgreSQL sources")
    rules = data["productions"]
    require([r["id"] for r in rules] == list(range(3285)) and rules[0]["lhs"] == "$accept"
            and rules[0]["rhs"] == ["parse_toplevel", "$end"], "source production denominator changed")
    family_rules = {row["name"]: row["entry_production"] for row in data["statement_families"]}
    require(len(family_rules) == len(data["statement_families"]) == 125,
            "statement-family denominator changed")
    for family, rule_id in family_rules.items():
        rule = rules[rule_id]
        require(rule["lhs"] in {"stmt", "toplevel_stmt"} and rule["rhs"] == [family],
                f"invalid family rule for {family}")
    require({r["id"] for r in rules if r["lhs"] == "parse_toplevel"} == set(range(1, 7)),
            "parse_toplevel alternatives changed")
    for mode, (number, fragment) in ROOTS.items():
        marker = [] if mode == "default" else ["MODE_" + mode.upper().replace("-", "_")]
        require(rules[number]["rhs"] == marker + [fragment], f"invalid entry rule for {mode}")
    domain = {"terminals": {t["name"] for t in data["terminals"]} - {"$end", "error"},
              "families": set(family_rules), "production_count": len(rules)}
    return rules, family_rules, domain


def follow_sets(rules):
    """Least fixed points for nullable nonterminals, FIRST, then FOLLOW."""
    first = {r["lhs"]: set() for r in rules}
    nullable = set()
    changed = True
    while changed:
        changed = False
        for rule in rules:
            lhs = rule["lhs"]
            before = len(first[lhs])
            for symbol in rule["rhs"]:
                first[lhs].update(first.get(symbol, {symbol}))
                if symbol not in nullable:
                    break
            else:
                if lhs not in nullable:
                    nullable.add(lhs)
                    changed = True
            changed |= len(first[lhs]) > before
    follow = {nt: set() for nt in first}
    follow["$accept"].add("$end")
    changed = True
    while changed:
        changed = False
        for rule in rules:
            trailer = follow[rule["lhs"]].copy()
            for symbol in reversed(rule["rhs"]):
                if symbol in follow:
                    before = len(follow[symbol])
                    follow[symbol].update(trailer)
                    changed |= len(follow[symbol]) > before
                trailer = (first[symbol] | trailer if symbol in nullable
                           else first.get(symbol, {symbol}))
    return follow


def with_la_boundary(rules):
    """Check the sole source exclusion against PostgreSQL's grammar and token filter."""
    rule = rules[148]
    require(rule["id"] == 148 and rule["lhs"] == "opt_with" and rule["rhs"] == ["WITH_LA"],
            "token-only production changed")
    source = FIXTURES / "source/src"
    tokens = c_tokens((source / "backend/parser/parser.c").read_text())
    clause = ("case WITH : switch ( next_token ) { case TIME : case ORDINALITY : "
              "cur_token = WITH_LA ; break ; } break ;").split()
    require(tokens.count("WITH_LA") == 1 and
            any(tokens[i:i + len(clause)] == clause for i in range(len(tokens))),
            "pinned PostgreSQL WITH_LA lookahead changed")
    for path in ["backend/parser/scan.l", "include/parser/kwlist.h"]:
        require("WITH_LA" not in (source / path).read_text(), f"new scanner producer in {path}")
    followers = follow_sets(rules)["opt_with"]
    lookaheads = {"TIME", "ORDINALITY"}
    require(followers and followers.isdisjoint(lookaheads), "WITH_LA exclusion no longer holds")
    return {"id": 148, "lhs": "opt_with", "rhs": ["WITH_LA"],
            "required_source_lookahead": sorted(lookaheads), "follow": sorted(followers)}


def validated_results(rows, output, rules, family_rules, domain):
    lines = output.splitlines()
    require(len(lines) == len(rows), "grammar JSONL response count mismatch")
    for row, line in zip(rows, lines):
        envelope = strict_json(line)
        require(isinstance(envelope, dict) and set(envelope) == {"id", "result"}
                and envelope["id"] == row["id"], f"mismatched grammar response for {row['id']}")
        report, mode = envelope["result"], row["mode"]
        require(isinstance(report, dict), f"non-object report for {row['id']}")
        check_report(report, mode, row["sql"], ACCEPTED, None, domain)
        ids = report["productionIds"]
        root, fragment = ROOTS[mode]
        require(set(ids).intersection(range(7)) == {root}, f"spurious root or Bison accept in {row['id']}")
        require(len(ids) >= 2 and rules[ids[1]]["lhs"] == fragment,
                f"missing fragment reduction for {row['id']}")
        families = report["statementFamilies"]
        require(all(family_rules[family] in ids for family in families),
                f"family without an entry reduction in {row['id']}")
        yield row, ids, families


def replay(binary, rows, rules, family_rules, domain):
    for mode in ROOTS:
        group = [r for r in rows if r["mode"] == mode]
        for start in range(0, len(group), 128):
            batch = group[start:start + 128]
            request = b"".join((json.dumps({"id": r["id"], "sql": r["sql"]}) + "\n").encode()
                               for r in batch)
            proc = subprocess.run([binary, "--mode", mode, "--jsonl"], input=request,
                                  capture_output=True, timeout=90)
            require(not proc.stderr, f"{mode}: unexpected grammar stderr: {proc.stderr!r}")
            yield from validated_results(batch, proc.stdout, rules, family_rules, domain)
            require(proc.returncode == 0, f"{mode} batch exited {proc.returncode}")


def coverage(results, required_ids, required_families, token_only):
    reductions, families, modes = {}, {}, Counter()
    for row, ids, outer_families in results:
        for rule_id in ids:
            reductions.setdefault(rule_id, row["id"])
        for family in outer_families:
            families.setdefault(family, row["id"])
        modes[row["mode"]] += 1
    missing = {
        "source_reachable_productions": sorted(required_ids - {token_only} - reductions.keys()),
        "statement_families": sorted(required_families - families.keys()),
        "modes": sorted(ROOTS.keys() - modes.keys()),
    }
    return {
        "complete": not any(missing.values()) and token_only not in reductions, "missing": missing,
        "accepted_inputs": sum(modes.values()), "accepted_by_mode": dict(sorted(modes.items())),
        "observed_source_productions": len(reductions), "postgresql_source_productions": len(required_ids),
        "required_source_reachable_productions": len(required_ids) - 1,
        "unexpected_token_only_hit": token_only in reductions,
        "observed_statement_families": len(families), "required_statement_families": len(required_families),
        "first_witness_by_production": dict(sorted(reductions.items())),
        "first_witness_by_statement_family": dict(sorted(families.items())),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--witnesses", type=Path, default=WITNESSES)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    data = args.witnesses.read_bytes()
    rows = witnesses(data)
    rules, family_rules, domain = denominator()
    boundary = with_la_boundary(rules)
    binary = args.binary.resolve()
    binary_hash = digest(binary)
    results = replay(binary, rows, rules, family_rules, domain)
    summary = coverage(results, set(range(1, len(rules))), set(family_rules), boundary["id"])
    require(digest(binary) == binary_hash, "grammar binary changed during replay")
    token_probe = subprocess.run(
        ["lake", "env", "lean", "--stdin"], cwd=ROOT,
        input="import Tests.PostgresGrammar\n#eval SQLean.Tests.checkOptWithTokenWitness\n",
        text=True, capture_output=True, timeout=60)
    require(token_probe.returncode == 0 and not token_probe.stderr and not token_probe.stdout,
            f"token-only Lean witness failed: {token_probe.stdout} {token_probe.stderr}")
    boundary.update({"token_kinds": ["ALTER", "ROLE", "CURRENT_ROLE", "WITH_LA"],
                     "lean_test": "SQLean.Tests.checkOptWithTokenWitness", "token_witness": "passed"})
    summary.update({
        "evidence": "finite source production coverage from checked grammar derivations",
        "profile": COMMON["profile"], "postgresql_commit": COMMIT, "postgresql_version": "16.15",
        "excluded_generated_production": {"id": 0, "lhs": "$accept"}, "token_only_production": boundary,
        "static_validity": "not-checked", "grammar_semantic_actions": "not-checked",
        "sql_execution": "not-performed", "binary_sha256": binary_hash,
        "witnesses_sha256": hashlib.sha256(data).hexdigest(),
    })
    if args.report_json:
        inputs = [
            FIXTURES / "sources.json", FIXTURES / "inventory.json", FIXTURES / "lean_generation.json",
            ROOT / "lean-toolchain", ROOT / "PostgresGrammarMain.lean", ROOT / "SQLean/PostgresGrammar.lean",
            ROOT / "Tests/PostgresGrammar.lean", ROOT / "scripts/generate_postgresql_grammar_examples.py",
            ROOT / "scripts/inventory_postgresql_grammar.py", ROOT / "scripts/generate_postgresql_production_witnesses.py",
            ROOT / "scripts/check_postgresql_grammar_cli.py", ROOT / "scripts/check_postgresql_grammar_modes_cli.py",
            Path(__file__).resolve(), *sorted((ROOT / "SQLean/PostgresGrammar").rglob("*.lean")),
        ]
        summary["input_sha256"] = {p.relative_to(ROOT).as_posix(): digest(p) for p in inputs}
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(summary, indent=2) + "\n")
    print(f"{summary['accepted_inputs']} source witnesses, {summary['observed_source_productions']}/"
          f"{summary['required_source_reachable_productions']} source-reachable reductions "
          f"({len(rules) - 1} PostgreSQL productions, rule 148 token-only), {summary['observed_statement_families']}/"
          f"{len(family_rules)} statement families, {len(summary['accepted_by_mode'])}/{len(ROOTS)} modes")
    require(summary["complete"], f"missing coverage: {summary['missing']}; "
            f"unexpected token-only hit: {summary['unexpected_token_only_hit']}")


if __name__ == "__main__":
    main()
