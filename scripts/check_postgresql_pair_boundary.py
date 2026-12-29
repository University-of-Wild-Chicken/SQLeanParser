#!/usr/bin/env python3
"""Compare the resolved PostgreSQL grammar with source witnesses for adjacent reductions."""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_postgresql_grammar_cli import COMMIT, FIXTURES, require
from check_postgresql_production_coverage import with_la_boundary
from check_postgresql_production_pairs_cli import (
    EMPTY, EXE, GRAMMAR, assess, denominator, derivations, digest, native_observations, probes, typed,
)
from generate_postgresql_grammar import read_tables
from inventory_postgresql_grammar import bison_report, c_tokens
import quantified_precedence


def sha(value):
    return hashlib.sha256(json.dumps(value, separators=(",", ":"), sort_keys=True).encode()).hexdigest()


def first_sets(productions, terminals, symbols):
    """Use one bit per terminal. The empty string is tracked separately."""
    first = {sym: 1 << num if sym in terminals else 0 for sym, num in symbols.items()}
    nullable = set()

    def starting(rhs, follow=0):
        result = 0
        for sym in rhs:
            result |= first[sym]
            if sym not in nullable:
                return result
        return result | follow

    changed = True
    while changed:
        changed = False
        for rule in productions:
            lhs, rhs = rule["lhs"], rule["rhs"]
            new = first[lhs] | starting(rhs)
            if first[lhs] != new:
                first[lhs] = new
                changed = True
            if lhs not in nullable and all(x in nullable for x in rhs):
                nullable.add(lhs)
                changed = True
    return starting


def permitted(rules, candidates):
    """Retain possible child reductions in every parent RHS slot.

    Every reduced handle is a path through the resolved shift and goto
    graph. Starting from enabled reductions and walking a handle backwards
    overapproximates its possible base states. In any parent reduction the
    state under the child is reached by traversing the parent prefix.
    Lookahead at child reduction must be able to start the parent suffix
    or, for an empty yield, serve as lookahead at the parent reduction.
    This ignores lexical feasibility, semantic actions and stack reachability.
    """
    report = bison_report(FIXTURES / "source/src/backend/parser/gram.y")
    source, _, symbols, terminals, rows, states = read_tables(report)
    require(source == rules, "Bison grammar differs from the pinned inventory")
    first = first_sets(rules, terminals, symbols)
    all_tokens = sum(1 << symbols[t] for t in terminals)
    reverse = defaultdict(list)
    transitions = []
    final = [defaultdict(int) for _ in rules]
    for i, state in enumerate(states):
        shifts = rows[state["shiftRow"]]
        step = dict(shifts)
        step.update(state["gotos"])
        transitions.append(step)
        for symbol, target in step.items():
            reverse[target, symbol].append(i)
        free = all_tokens
        for symbol, _ in shifts:
            free &= ~(1 << symbol)
        for symbol in state["errors"]:
            free &= ~(1 << symbol)
        for symbol, rule in state["reductions"]:
            final[rule][i] |= 1 << symbol
            free &= ~(1 << symbol)
        action, rule = state["default"]
        if action == "reduce":
            final[rule][i] |= free

    # Before the first shift, every reduction wholly inside the next
    # subtree must begin with some empty production on its left spine.
    leading_empty = set()
    while True:
        more = {r["lhs"] for r in rules if not r["rhs"] or r["rhs"][0] in leading_empty}
        if more <= leading_empty:
            break
        leading_empty |= more
    shifts = [sum(1 << token for token, _ in rows[state["shiftRow"]]) for state in states]
    can_start = {sym: first([sym]) for sym in symbols}
    bases = [{}]
    for r in rules[1:]:
        paths = final[r["id"]]
        for sym in reversed(r["rhs"]):
            prior = defaultdict(int)
            for end, mask in paths.items():
                for start in reverse.get((end, symbols[sym]), ()):
                    if sym in leading_empty or can_start[sym] & shifts[start]:
                        prior[start] |= mask
            paths = prior
        bases.append(paths)

    children = defaultdict(set)
    for p, slot, c in candidates:
        require(rules[p]["rhs"][slot] == rules[c]["lhs"], ("invalid candidate", p, slot, c))
        children[p, slot].add(c)
    allowed = set()
    for (p, slot), choices in children.items():
        rhs = rules[p]["rhs"]
        at_child = defaultdict(int)
        for start, follow in bases[p].items():
            state = start
            for sym in rhs[:slot]:
                state = transitions[state][symbols[sym]]
            at_child[state] |= first(rhs[slot + 1:], follow)
        for c in choices:
            if any(mask & bases[c].get(state, 0) for state, mask in at_child.items()):
                allowed.add((p, slot, c))
    # Two source-token constraints remove additional LR candidates.
    # These exclusions do not apply to callers injecting tokens directly.
    with_la_boundary(rules)
    with_only = {edge for edge in allowed if edge[2] == 148}
    source = FIXTURES / "source/src"
    tokens = c_tokens((source / "backend/parser/parser.c").read_text())
    following = ["BETWEEN", "IN_P", "LIKE", "ILIKE", "SIMILAR"]
    clause = ("case NOT : switch ( next_token ) { " + "".join(f"case {k} : " for k in following)
              + "cur_token = NOT_LA ; break ; } break ;").split()
    require(tokens.count("NOT_LA") == 1 and
            any(tokens[i:i+len(clause)] == clause for i in range(len(tokens))),
            "PostgreSQL NOT_LA filter changed")
    for path in ("backend/parser/scan.l", "include/parser/kwlist.h"):
        require("NOT_LA" not in (source / path).read_text(), ("additional NOT_LA producer", path))
    require(rules[1981]["rhs"] == ["NOT_LA", "a_expr"], "unexpected prefix NOT rule")
    next_tokens = sum(1 << symbols[t] for t in following)
    not_only = {(p, slot, c) for p, slot, c in allowed if p == 1981 and slot == 1
                and not (first(rules[c]["rhs"], all_tokens) & next_tokens)}
    valid = allowed - with_only - not_only
    require((len(candidates - allowed), len(with_only), len(not_only)) == (3258, 15, 8),
            ("candidate exclusions changed", len(allowed), len(with_only), len(not_only)))
    return valid, dict(lr=len(candidates - allowed), withLookahead=len(with_only), notLookahead=len(not_only))


def variants(rows, missing):
    """Vary precedence at the quantifier and protect the right join subtree."""
    options = set()
    for row in rows:
        if not missing.intersection(row["targets"]):
            continue
        text = row["sql"]
        if "LIKE ANY" in text:
            for op in ("~", "OPERATOR(+)", "+", "*", "^", "=", "NOT LIKE"):
                options.add(text.replace("LIKE ANY", op + " ANY"))
        elif "CROSS JOIN" in text:
            options.add(text.removesuffix("witness_1 CROSS JOIN witness_1") + "(b CROSS JOIN c)")
    return [dict(id=str(i), mode="plpgsql-expr", sql=q) for i, q in enumerate(sorted(options))]


def supplement(rules, domain, rows, missing):
    found = {}
    for row, edges in derivations(variants(rows, missing), rules, domain):
        for edge in missing.intersection(edges or ()):
            found.setdefault(edge, row["sql"])
    require(found.keys() == missing, ("missing grammar witnesses", sorted(missing - found.keys())[:10]))
    extra = [dict(id=str(i), mode="plpgsql-expr", sql=q) for i, q in enumerate(sorted(set(found.values())))]
    require(len(extra) == len(missing) == 93, ("changed supplement", len(extra), len(missing)))
    return extra, found


def native_rows(bins, rows):
    with TemporaryDirectory() as tmp:
        results, version = native_observations(bins, rows, Path(tmp))
    require(version == "160015", version)
    return results


def check_extra(bins, binary, rows, rules, domain, baseline):
    native = native_rows(bins, rows)
    require(set(native.values()) == {"SelectStmt"}, ("PostgreSQL rejected a witness", native))
    accepted, failures, canonical = set(), [], []
    statuses = Counter()
    with TemporaryDirectory() as tmp:
        schema = Path(tmp) / "empty.json"
        schema.write_text(json.dumps(EMPTY))
        for row, edges in derivations(rows, rules, domain):
            require(edges is not None, row)
            accepted.update(edges)
            result = typed(binary, row["mode"], row["sql"], "--schema", schema)
            if baseline and result["status"] == "typed-unavailable":
                failures.append(row["sql"])
                continue
            stage, verdict, rendered = assess(row, native[row["id"]], edges, result)
            require(stage == "nativeAcceptedTyped" and rendered is not None, (row, result))
            canonical.append(dict(row, sql=rendered))
            statuses[verdict] += 1
    repeated = native_rows(bins, canonical)
    require(all(repeated[r["id"]] == native[r["id"]] for r in canonical), "canonical fragment changed kind")
    require(len(failures) == (14 if baseline else 0), ("unexpected typed gaps", failures))
    if baseline:
        require(sha(failures) == "539eeb7724f4c07702fd2ccdc112e0954bd0264f408ce8b7acc5e691bf20e262",
                "prior unavailable fragments changed")
    require(statuses == {"invalid": len(canonical)}, ("changed explicit static results", statuses))
    return accepted, dict(accepted=len(rows), typed=len(canonical), failures=failures, static=dict(statuses))


def run(bins, binary, baseline=False):
    rules, _, domain = denominator()
    binary_hash, grammar_hash = digest(binary), digest(GRAMMAR)
    rows = probes()
    candidates = {edge for row in rows for edge in row["targets"]}
    for row in probes(contextual=True):
        row["id"] = str(len(rows))
        rows.append(row)
    require((len(candidates), len(rows)) == (24266, 18429), "source pairs changed")
    possible, exclusions = permitted(rules, candidates)
    native = native_rows(bins, rows)
    observed, accepted = set(), set()
    for row, edges in derivations(rows, rules, domain):
        observed.update(edges or ())
        result = native[row["id"]]
        ok = (result.startswith("00000|") if row["mode"] == "default" else
              result in {"TypeName", "SelectStmt", "PLAssignStmt/1", "PLAssignStmt/2", "PLAssignStmt/3"})
        if ok:
            require(edges is not None, row)
            accepted.update(edges)
    require((len(observed), len(accepted)) == (20892, 19531) and observed <= possible,
            ("inconsistent LR bound", len(observed), len(accepted), sorted(observed - possible)[:10]))
    extra, witnesses = supplement(rules, domain, rows, possible - observed)
    require(sha(sorted(possible)) == "9d2b764ca5312415db4f5c53f5e1f58ba293bfa9818f06de7122f7e6a87ab52a"
            and sha(extra) == "e8a182983318c911948e284e18a48981af2b3387d5fe7c3e5fbb92bb3103b28c",
            "unreviewed set of pairs or supplemental probes")
    additional, checks = check_extra(bins, binary, extra, rules, domain, baseline)
    require(observed | additional == possible, "unwitnessed or incorrectly excluded pair")
    precedence = quantified_precedence.check(binary, bins, baseline)
    require((binary_hash, grammar_hash) == (digest(binary), digest(GRAMMAR)), "changed executable")
    return dict(postgresqlCommit=COMMIT, parserSha256=binary_hash, grammarSha256=grammar_hash,
                postgresSha256=digest(bins / "postgres"), driverSha256=digest(Path(__file__)),
                candidatePairs=len(candidates), exclusions=exclusions, witnessedPairs=len(possible),
                quantifiedPrecedence=precedence, precedenceDriverSha256=digest(Path(quantified_precedence.__file__)),
                originalObserved=len(observed), nativeAcceptedPairs=len(accepted | additional),
                observedOnlyOnRejections=len(possible - (accepted | additional)), supplement=checks,
                pairSetSha256=sha(sorted(possible)), supplementalInputsSha256=sha(extra),
                witnessColumns=["parent", "slot", "child", "plpgsql-expr"],
                witnesses=[[*edge, witnesses[edge]] for edge in sorted(witnesses)],
                boundary="Adjacent reductions at zero-based RHS positions. Includes raw action rejections. "
                         "Does not establish general parser equivalence.")


def validate_report(report, pairs):
    """Bind summary counts to the same executables, drivers and exact witness list."""
    for k in ("parserSha256", "grammarSha256", "postgresSha256", "postgresqlCommit"):
        require(report[k] == pairs[k], ("mismatched pair inputs", k))
    require(report["driverSha256"] == digest(Path(__file__))
            and report["precedenceDriverSha256"] == digest(Path(quantified_precedence.__file__)),
            "changed pair checkers")
    require(report["candidatePairs"] == pairs["targetEdges"] == 24266
            and report["originalObserved"] == pairs["observedEdges"] == 20892
            and report["witnessedPairs"] == report["originalObserved"] + 93 == 20985
            and report["exclusions"] == dict(lr=3258, withLookahead=15, notLookahead=8)
            and report["nativeAcceptedPairs"] == pairs["nativeAcceptedEdges"] + 93 == 19624
            and report["observedOnlyOnRejections"] == 1361,
            "pair counts do not reconcile")
    require(report["pairSetSha256"] == "9d2b764ca5312415db4f5c53f5e1f58ba293bfa9818f06de7122f7e6a87ab52a"
            and report["supplementalInputsSha256"] == "e8a182983318c911948e284e18a48981af2b3387d5fe7c3e5fbb92bb3103b28c"
            and sha(report["witnesses"]) == "7c0d3d2997c98ddcb5f591b577e480a7097f7b49081a38d507964f4313b6eeeb"
            and report["supplement"] == dict(accepted=93, typed=93, failures=[], static={"invalid": 93}),
            "supplemental witnesses or typed outcomes changed")
    require(report["quantifiedPrecedence"] == dict(
        triples=258, statements=774, typed=774, unavailable=0, left=168, right=90,
        families={"arithmetic": 216, "control": 24, "nested": 18},
        sha256="e0b31b3485add2cd780d72aab2c4611a9ef59ceb4e09f62307aac9e01172e3de"),
        "incomplete quantified operator comparison")
    return {k: report[k] for k in ("candidatePairs", "originalObserved", "witnessedPairs", "exclusions",
                                   "nativeAcceptedPairs", "observedOnlyOnRejections", "supplement",
                                   "quantifiedPrecedence", "pairSetSha256", "boundary")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    parser.add_argument("--baseline", action="store_true")
    opts = parser.parse_args()
    report = run(opts.local_bin.resolve(), opts.binary.resolve(), opts.baseline)
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("PostgreSQL grammar pairs", report["witnessedPairs"], report["nativeAcceptedPairs"],
          report["supplement"]["typed"], report["quantifiedPrecedence"]["typed"], report["supplementalInputsSha256"])


if __name__ == "__main__":
    main()
