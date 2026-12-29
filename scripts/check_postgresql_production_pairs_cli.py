#!/usr/bin/env python3
"""Probe adjacent PostgreSQL 16 productions through the public typed parser.

A shortest context can cause a different LR reduction, or no reduction at
all. Count observed edges from the certified preorder, independently of the
generator's targets. Only invoke raw_parser on these synthetic inputs.
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_postgresql_grammar_cli import COMMIT, EXE as GRAMMAR, FIXTURES, require, strict_json
from check_postgresql_grammar_modes_cli import ACCEPTED, REJECTED, ROOTS, check_report
from check_postgresql_production_coverage import denominator, digest
from check_typed_production_incidence_cli import EMPTY, classify, native_observations
from check_typed_raw_modes_cli import typed
from generate_postgresql_grammar_examples import grammar, spell, terminals, tree
from generate_postgresql_production_witnesses import MODES, root_contexts, terminal_yield


def lookahead(tokens):
    """Force scanner lookahead on otherwise ambiguous shortest spellings.

    BETWEEN is a column name in a prefix NOT expression. TIME can name a
    CTE or dictionary. FORMAT_LA needs a JSON argument in utility options.
    """
    result = list(tokens)
    for i, symbol in enumerate(result):
        following = result[i+1:i+2]
        if symbol == "NOT_LA" and following == ["DEFAULT"]:
            result[i+1] = "BETWEEN"
        if symbol == "WITH_LA" and following == ["IDENT"]:
            result[i+1] = "TIME"
        if symbol == "FORMAT_LA" and following == ["')'"]:
            result.insert(i+1, "JSON")
    return tuple(result)


def probes(contextual=False):
    data, by_lhs, _, chosen = grammar()
    rules = data["productions"][1:]
    keywords = {k["token"]: k["spelling"] for k in data["keywords"]}
    shortest = {s: tuple(terminals(tree(p, by_lhs, chosen))) for s, p in chosen.items()}
    contexts = root_contexts(rules, shortest)
    targets = defaultdict(list)
    for parent in rules:
        before, after = contexts[parent["lhs"]]
        rhs = parent["rhs"]
        for pos, symbol in enumerate(rhs):
            for child in by_lhs.get(symbol, []):
                fragment = rhs[:pos] + child["rhs"] + rhs[pos+1:]
                tokens = before + terminal_yield(fragment, shortest) + after
                mode = MODES.get(tokens[0] if tokens else None, "default")
                if mode != "default":
                    tokens = tokens[1:]
                if contextual:
                    replacement = lookahead(tokens)
                    if replacement == tokens:
                        continue
                    tokens = replacement
                sql = spell(tokens, keywords, 1).removesuffix(";")
                targets[mode, sql].append((parent["id"], pos, child["id"]))
    return [dict(id=str(i), mode=m, sql=s, targets=edges)
            for i, ((m, s), edges) in enumerate(targets.items())]


def observed_edges(ids, rules, nonterminals):
    """Reconstruct positions, including repeated and nullable nonterminals."""
    stack = [(None, None, "parse_toplevel")]
    edges = set()
    for number in ids:
        require(stack and type(number) is int and 0 < number < len(rules), ("extra or invalid production", number))
        parent, pos, expected = stack.pop()
        rule = rules[number]
        require(rule["lhs"] == expected, (parent, pos, expected, number, rule["lhs"]))
        if parent is not None:
            edges.add((parent, pos, number))
        for i in reversed(range(len(rule["rhs"]))):
            symbol = rule["rhs"][i]
            if symbol in nonterminals:
                stack.append((number, i, symbol))
    require(not stack, ("incomplete derivation", stack))
    return edges


def derivations(rows, rules, domain):
    nonterminals = {rule["lhs"] for rule in rules}
    for mode in ROOTS:
        group = [row for row in rows if row["mode"] == mode]
        for i in range(0, len(group), 128):
            batch = group[i:i+128]
            request = "".join(json.dumps({"id": r["id"], "sql": r["sql"]}) + "\n" for r in batch)
            proc = subprocess.run([GRAMMAR, "--mode", mode, "--jsonl", "--preorder"], text=True,
                                  input=request, capture_output=True, timeout=90)
            require(proc.returncode in (0, 1) and not proc.stderr, proc.stderr)
            rejected = False
            for row, line in zip(batch, proc.stdout.splitlines(), strict=True):
                envelope = strict_json(line)
                require(envelope["id"] == row["id"], "grammar response out of order")
                report = envelope["result"]
                status = report["status"]
                require(status in (ACCEPTED, REJECTED), (row, status))
                preorder = report.pop("productionPreorder", None)
                check_report(report, mode, row["sql"], status, None, domain)
                if status == ACCEPTED:
                    require(isinstance(preorder, list) and list(dict.fromkeys(preorder)) == report["productionIds"],
                            ("inconsistent preorder", row))
                    yield row, observed_edges(preorder, rules, nonterminals)
                else:
                    require(preorder is None, "rejected source exposed a preorder")
                    rejected = True
                    yield row, None
            require(proc.returncode == int(rejected), ("grammar batch exit", mode, i))


def assess(row, native, edges, result):
    if edges is None:
        require(native == "42601" and result["status"] == REJECTED, (row, native, result))
        return "syntaxRejected", None, None
    stage, static = classify(row, native, result)
    if stage != "nativeAcceptedTyped":
        return stage, static, None
    if row["mode"] == "default":
        canonical = " ".join(item["canonical"] for item in result["statements"])
    else:
        canonical = result["canonical"]
    return stage, static, canonical


def prerequisite_kind(row, result, verdict):
    """A deferred production needs a concrete prerequisite or live cursor state."""
    require(verdict not in ("mixed", "inconclusive"), (row, verdict))
    if verdict != "unsupported":
        return None
    if row["mode"] == "default":
        require(len(result["statements"]) == 1, row)
        report = result["statements"][0]["static"]
    else:
        report = result["static"]
    facts = report.get("staticContract")
    require(isinstance(facts, dict) and (report.get("diagnostic") or report).get("code"), (row, report))
    kind = facts.get("kind")
    require(isinstance(kind, str) and kind.strip() and facts.get("status", verdict) == verdict, (row, facts))
    if kind == "cursor-transition":
        require(facts.get("requiresLiveSession") is True and facts.get("conditions"), (row, facts))
    else:
        needs = facts.get("obligations")
        require(isinstance(needs, list) and needs and all(needs), (row, facts))
    return kind


def run(bins, binary, jobs):
    rules, _, domain = denominator()
    rows = probes()
    targets = {edge for row in rows for edge in row["targets"]}
    require((len(targets), len(rows)) == (24266, 18201), "production pair generator drift")
    additional = probes(contextual=True)
    for row in additional:
        row["id"] = str(len(rows))
        rows.append(row)
    require(len(rows) == len({(r["mode"], r["sql"]) for r in rows}) == 18429, "context probe drift")
    source_hash = hashlib.sha256(json.dumps(rows, separators=(",", ":")).encode()).hexdigest()
    require(source_hash == "a7a573e8c4884a8838a959bd12ce27e67092b697e8d028513ab7cfacbcd17c38",
            "source probe set changed")
    cli_hash, grammar_hash = digest(binary), digest(GRAMMAR)
    with TemporaryDirectory() as temp:
        native, version = native_observations(bins, rows, Path(temp))
    actual, positives, intended, canonical = set(), set(), set(), []
    by_mode = {m: Counter() for m in ROOTS}
    static = {m: Counter() for m in ROOTS}
    outcomes = hashlib.sha256()
    initial = {"default": Counter(), "type-name": Counter()}
    initial_outcomes = hashlib.sha256()
    prerequisites = {m: Counter() for m in ROOTS}

    def inspect(pair):
        row, edges = pair
        result = typed(binary, row["mode"], row["sql"], "--schema", schema)
        explicit = assess(row, native[row["id"]], edges, result)
        fresh = None
        if explicit[2] is not None and row["mode"] in initial:
            extra = ("--schema", fresh_types) if row["mode"] == "type-name" else ()
            other = typed(binary, row["mode"], row["sql"], *extra)
            stage, fresh, sql = assess(row, native[row["id"]], edges, other)
            require((stage, sql) == (explicit[0], explicit[2]), ("catalog changed rendering", row))
        kind = prerequisite_kind(row, result, explicit[1]) if explicit[2] is not None else None
        return row, edges, explicit, fresh, kind

    with TemporaryDirectory() as tmp, ThreadPoolExecutor(jobs) as pool:
        schema = Path(tmp) / "empty.json"
        schema.write_text(json.dumps(EMPTY))
        fresh_types = Path(tmp) / "types.json"
        fresh_types.write_text(json.dumps(dict(EMPTY, rawModeInitialTypes=True)))
        for row, edges, (stage, verdict, rendered), fresh, kind in pool.map(inspect, derivations(rows, rules, domain)):
            mode = row["mode"]
            by_mode[mode][stage] += 1
            if edges is not None:
                actual.update(edges)
                intended.update(edges.intersection(row["targets"]))
            if rendered is not None:
                if kind is not None:
                    prerequisites[mode][kind] += 1
                positives.update(edges)
                static[mode][verdict] += 1
                if mode in initial:
                    initial[mode][fresh] += 1
                    initial_outcomes.update(json.dumps([row["id"], fresh, rendered]).encode())
                canonical.append(dict(id=row["id"], mode=mode, sql=rendered))
            outcomes.update(json.dumps([row["id"], native[row["id"]], stage, verdict, rendered]).encode())
    # Keep the explicit empty catalog separate from the implicit
    # installation. Raw-mode variables are explicitly empty in both
    # expression and assignment probes.
    require(initial["default"] == {"valid": 949, "invalid": 5255, "emptyScript": 3}
            and initial["type-name"] == {"valid": 106, "invalid": 356}, initial)
    # Standalone catalog assumptions are reported on the conditional
    # answers. Keep the two populations independent of the initial profile.
    require(static["default"] == {"valid": 1811, "invalid": 4393, "emptyScript": 3}
            and static["type-name"] == {"valid": 106, "invalid": 356}, static)
    require(static["plpgsql-expr"] == {"valid": 143, "invalid": 9633}, static["plpgsql-expr"])
    for depth, count in [(1, 6), (2, 1), (3, 1)]:
        require(static[f"plpgsql-assign{depth}"] == {"invalid": count}, static)
    for mode, kinds in prerequisites.items():
        require(sum(kinds.values()) == static[mode]["unsupported"], (mode, kinds, static[mode]))
    require(actual <= targets, "unexpected source edge")
    require((len(actual), len(positives), len(intended)) == (20892, 19531, 20889),
            "observed parent-child incidence changed")
    require(len(canonical) == 16453, "PostgreSQL native acceptance count changed")
    with TemporaryDirectory() as temp:
        reparsed, _ = native_observations(bins, canonical, Path(temp))
    for r in canonical:
        require(reparsed[r["id"]] == native[r["id"]], ("rendered parse changed", r, reparsed[r["id"]]))
    require((cli_hash, grammar_hash) == (digest(binary), digest(GRAMMAR)), "executable changed during replay")
    return dict(postgresqlCommit=COMMIT, serverVersion=version, inventorySha256=digest(FIXTURES / "inventory.json"),
                parserSha256=cli_hash, grammarSha256=grammar_hash, probesSha256=source_hash,
                driverSha256=digest(Path(__file__)), postgresSha256=digest(bins / "postgres"),
                outcomesSha256=outcomes.hexdigest(), inputs=len(rows), contextualInputs=len(additional), targetEdges=len(targets),
                observedInTargetContext=len(intended), observedEdges=len(actual),
                nativeAcceptedEdges=len(positives), nativeAcceptedCanonical=len(canonical),
                prerequisiteKinds=prerequisites,
                initialStatic=initial, initialOutcomesSha256=initial_outcomes.hexdigest(),
                initialContext={"default": "implicit", "type-name": dict(EMPTY, rawModeInitialTypes=True)},
                byMode=by_mode, staticContext=EMPTY, acceptedStatic=static, rejectedSqlstates=Counter(
                    value for value in native.values() if len(value) == 5),
                boundary="Raw acceptance, statement counts or fragment tags. Static outcomes are observations. "
                         "No execution or equivalence claim. Edge positions are zero-based.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True, type=Path)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--report-json", type=Path)
    opts = parser.parse_args()
    report = run(opts.local_bin.resolve(), opts.binary.resolve(), opts.jobs)
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
