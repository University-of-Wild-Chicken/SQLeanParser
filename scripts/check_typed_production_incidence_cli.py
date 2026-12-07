#!/usr/bin/env python3
"""Measure typed and static witness incidence over the six PostgreSQL 16.15 parse modes."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import COMMIT, EXE as GRAMMAR, FIXTURES, ROOT, require
from check_postgresql_production_coverage import WITNESSES, denominator, digest, replay, witnesses, with_la_boundary
from check_postgresql_raw_actions_cli import BRIDGE as DEFAULT_BRIDGE, compile_oracle
from check_postgresql_typed_script_cli import native_counts
from check_typed_raw_modes_cli import BRIDGE as MODES_BRIDGE, native_rows, typed


EMPTY = {"tables": [], "rawModeVariables": []}
CONTEXTS = ("explicitEmpty", "commandLineDefault")
STAGES = ("grammar", "nativeAcceptedTyped", "nativeRejectedTyped", "nativeRejectedByAction")
STATIC = ("valid", "invalid", "unsupported", "inconclusive", "mixed", "emptyScript")


def server_headers(bins):
    headers = bins.parents[3] / "include/postgresql/16/server"
    if not (headers / "postgres.h").is_file():
        headers = Path(subprocess.check_output([bins / "pg_config", "--includedir-server"], text=True).strip())
    return headers


def native_observations(bins, rows, temp):
    library = compile_oracle(bins, temp)
    fragments = temp / "raw_modes.so"
    headers = server_headers(bins)
    subprocess.run(["cc", "-fPIC", "-shared", "-I", headers, MODES_BRIDGE, "-o", fragments], check=True)
    scripts = [row for row in rows if row["mode"] == "default"]
    others = [row for row in rows if row["mode"] != "default"]
    with connection(argparse.Namespace(local_bin=bins)) as pg:
        version, counts = native_counts(pg, library, [r["sql"] for r in scripts])
        observed = native_rows(pg, fragments, [(r["mode"], r["sql"], r["sql"]) for r in others])
    require(version == "160015", f"expected 16.15, got {version}")
    result = {r["id"]: counts[r["sql"]] for r in scripts}
    for r, (source, repeated, equal) in zip(others, observed, strict=True):
        require(source == repeated, (r["id"], source, repeated))
        require(equal == "true" or equal == source, (r["id"], source, equal))
        result[r["id"]] = source
    return result, version


def static_outcome(items):
    if not items:
        return "emptyScript"
    statuses = set()
    for item in items:
        status = item["status"]
        require(status in STATIC[:4], item)
        require((status == "valid") == (item.get("evidence") == "declarative-derivation"), item)
        statuses.add(status)
    return statuses.pop() if len(statuses) == 1 else "mixed"


def classify(row, native, result):
    mode = row["mode"]
    status = result["status"]
    if mode == "default":
        accepted = native.startswith("00000|")
    else:
        accepted = native in {"TypeName", "SelectStmt", "PLAssignStmt/1", "PLAssignStmt/2", "PLAssignStmt/3"}
    if status != "typed":
        require(not accepted, (row, native, result))
        if mode == "default":
            require(status == "grammar-rejected" and result.get("evidence") == "postgresql-raw-action"
                    and result["diagnostic"]["code"] == "postgresql." + native, (row, native, result))
        else:
            require(status == "action-rejected" and result["sqlstate"] == native, (row, native, result))
        return "nativeRejectedByAction", None
    if mode == "default":
        statements = result["statements"]
        previous_end = 0
        for statement in statements:
            start, end = statement["startByte"], statement["endByte"]
            require(isinstance(statement["ast"], dict) and bool(statement["ast"]) and previous_end <= start < end
                    and row["sql"].encode()[start:end].decode() == statement["source"], (row, statement))
            previous_end = end
        items = [statement["static"] for statement in statements]
        if accepted:
            require(len(statements) == int(native.split("|")[1]), (row, native, statements))
        else:
            require(any(i["status"] == "invalid" and i.get("diagnostic", {}).get("code") == "postgresql." + native
                        for i in items), (row, native, items))
    else:
        node = result["node"]
        tag = node["node"]
        if tag == "PLAssignStmt":
            tag += "/" + str(node["nnames"])
        require(accepted and tag == native and result["source"] == row["sql"]
                and isinstance(node.get("expression", node).get("ast"), dict), (row, native, result))
        items = [result["static"]]
    return ("nativeAcceptedTyped" if accepted else "nativeRejectedTyped"), static_outcome(items)


# These source combinations exercise productions whose generated witnesses contain
# an unrelated raw error and which the 286 vendored SQL files do not exercise.
POSITIVE_CONTROLS = (
    "CREATE ROLE driver_u IN GROUP driver_g", "COPY driver_t TO PROGRAM 'true'",
    "DROP OPERATOR + (int,int), - (int,int)", "ALTER GROUP driver_g RENAME TO driver_h",
    "ALTER USER driver_u RENAME TO driver_v", "SELECT ROW(1,2) OVERLAPS ROW(3,4)",
)
# Each negative probe isolates the intended action, including its SQLSTATE.
NEGATIVE_CONTROLS = {
    157: ("CREATE ROLE driver_u UNENCRYPTED PASSWORD 'p'", "0A000"),
    213: ("SET CATALOG 'd'", "0A000"),
    540: ("CREATE TABLE m (c int REFERENCES t(c) MATCH PARTIAL)", "0A000"),
    665: ("CREATE EXTENSION e FROM 'old'", "0A000"),
    819: ("CREATE ASSERTION a CHECK (TRUE)", "0A000"),
    1206: ("DROP OPERATOR + (int)", "42601"),
    1738: ("SELECT 1 LIMIT 2,3", "42601"),
    2015: ("SELECT UNIQUE (SELECT 1)", "0A000"),
    2186: ("SELECT ROW() OVERLAPS ROW(1,2)", "42601"),
}


def checked_error_actions(rules, includes, temp):
    """Bind unconditional failures to exact upstream rules and the two dependent cases."""
    from inventory_postgresql_grammar import BISON_VERSION, c_tokens
    bison_version = subprocess.check_output(["bison", "--version"], text=True).splitlines()[0]
    require(bison_version.split()[-1] == BISON_VERSION, bison_version)
    source = FIXTURES / "source/src/backend/parser/gram.y"
    target = temp / "gram.c"
    subprocess.run(["bison", "-Wno-deprecated", "-Wno-other", "-o", target, source], check=True)
    cases = {int(n) - 1: (name.strip(), int(line), c_tokens(body)) for n, name, line, body in re.findall(
        r'^  case (\d+): /\* (.*?)  \*/\n#line (\d+) "[^"\n]+"\n(.*?)\n#line \d+ "[^"\n]+"\n    break;',
        target.read_text(), re.M | re.S)}

    def action(i):
        name, line, tokens = cases[i]
        rule = rules[i]
        require(name == rule['lhs'] + ': ' + ' '.join(rule['rhs']), (i, name, rule))
        return line, tokens

    result = {}
    for i, (_, state) in NEGATIVE_CONTROLS.items():
        if i == 2186:
            continue
        line, tokens = action(i)
        code = "ERRCODE_SYNTAX_ERROR" if state == "42601" else "ERRCODE_FEATURE_NOT_SUPPORTED"
        require(tokens[:9] == ["{", "ereport", "(", "ERROR", ",", "(", "errcode", "(", code], (i, tokens))
        result[i] = {"sqlstate": state, "actionLine": line, "reason": "first statement raises ERROR"}
    require(rules[53]["lhs"] == "stmt" and rules[53]["rhs"] == ["CreateAssertionStmt"]
            and [r["id"] for r in rules if r["lhs"] == "CreateAssertionStmt"] == [819], rules[53])
    result[53] = {"sqlstate": "0A000", "requiresProduction": 819,
                  "reason": "the only child alternative raises ERROR"}
    line, tokens = action(2186)
    require(tokens == c_tokens("{ (yyval.list) = NIL; }"), tokens)
    require([r["id"] for r in rules if "row" in r["rhs"]] == [1998]
            and rules[1998]["rhs"] == ["row", "OVERLAPS", "row"], rules[1998])
    parent_line, parent = action(1998)
    # Both possible operand positions require exactly two cells, independent of the other operand.
    for slot in ("-2", "0"):
        guard = c_tokens(f"if (list_length((yyvsp[{slot}].list)) != 2) ereport(ERROR, (errcode(ERRCODE_SYNTAX_ERROR)")
        require(any(parent[k:k + len(guard)] == guard for k in range(len(parent))), (slot, parent))
    require(parent[0:2] == ["{", "if"] and parent.count("if") == 2 and parent.count("else") == 0
            and parent.count("return") == 0 and parent.count("goto") == 0, parent)
    list_header = includes / "nodes/pg_list.h"
    tokens = c_tokens(list_header.read_text())
    for source_form in ("# define NIL ((List *) NULL)", "list_length(const List *l) { return l ? l->length : 0; }"):
        expected = c_tokens(source_form)
        require(any(tokens[k:k + len(expected)] == expected for k in range(len(tokens))), source_form)
    result[2186] = {"sqlstate": "42601", "actionLine": line, "onlyParentProduction": 1998,
                    "parentActionLine": parent_line, "reason": "NIL row has zero cells; OVERLAPS checks both arities"}
    return result


def augmented_coverage(path, bins, binary, grammar, rules, families, domain, required, positive, temp):
    from check_vendored_postgresql_cli import MANIFEST, TAG, collect, observations
    import check_vendored_postgresql_cli
    import postgresql_raw_tree_differences
    report = json.loads(path.read_bytes())
    commit, files, queries, _ = collect()
    require(report["sourceCommit"] == COMMIT == commit and report["files"] == files, "vendored source drift")
    require(report["sha256"] == {k: digest(p) for k, p in {
        "binary": binary, "postgres": bins / "postgres", "native_bridge": DEFAULT_BRIDGE,
        "driver": Path(check_vendored_postgresql_cli.__file__), "source_manifest": MANIFEST,
        "tree_classifier": Path(postgresql_raw_tree_differences.__file__)}.items()}, "vendored input hash mismatch")
    records = report["rows"]
    require(len(records) == len(queries) == len({r["sql"] for r in records}) == 37807, "vendored population drift")
    includes = server_headers(bins)
    actions = checked_error_actions(rules, includes, temp)
    tags = {int(n): tag for tag, n in TAG.findall((includes / "nodes/nodetags.h").read_text())}
    with connection(argparse.Namespace(local_bin=bins)) as pg:
        version, live = observations(pg, compile_oracle(bins, temp), list(queries), tags)
    require(version == report["nativeVersion"], version)
    sources, locations = [], {}
    for row in records:
        sql = row["sql"]
        require([list(ref) for ref in queries[sql]] == row["locations"]
                and live[sql] == (row["native"], row["nativeNodeOrState"]), row)
        if row["native"] == "accepted":
            require(row["status"] == "typed", row)
            sources.append({"mode": "default", "sql": sql, "id": "source-" + str(len(sources) + 1)})
            locations[sql] = row["locations"][0]
    require(len(sources) == 37385, "native-accepted population drift")
    if any(live.get(sql, (None,))[0] == "accepted" for sql in POSITIVE_CONTROLS):
        raise AssertionError("an adjacent control is already present in the native-accepted cohort")
    controls = [{"mode": "default", "sql": sql, "id": f"positive-{i}"} for i, sql in enumerate(POSITIVE_CONTROLS, 1)]
    controls.extend({"mode": "default", "sql": sql, "id": f"negative-{rule}"}
                    for rule, (sql, _) in NEGATIVE_CONTROLS.items())
    remaining = required - set(positive)
    witnesses_found = {}
    source_incidence = set()
    # The manifest's first exact source location is included for each additional rule.
    for row, ids, _ in replay(grammar, sources, rules, families, domain):
        source_incidence.update(ids)
        for rule in remaining.intersection(ids):
            old = witnesses_found.get(rule)
            if old is None or len(row["sql"]) < len(old["sql"]):
                witnesses_found[rule] = row
    source_additions = len(witnesses_found)
    selected = {row["id"]: row for row in witnesses_found.values()}
    probes = list(selected.values()) + controls
    observed, _ = native_observations(bins, probes, temp)
    dispositions = {}
    for row, ids, _ in replay(grammar, probes, rules, families, domain):
        rid = row["id"]
        native = observed[rid]
        result = typed(binary, "default", row["sql"])
        stage, static = classify(row, native, result)
        if rid.startswith("negative-"):
            rule = int(rid.removeprefix("negative-"))
            require(rule in ids and native == actions[rule]["sqlstate"]
                    and stage in {"nativeRejectedTyped", "nativeRejectedByAction"}, (row, native, stage))
            if rule == 819:
                require(53 in ids, ids)
                actions[53]["example"] = rid
            actions[rule]["example"] = rid
        else:
            require(stage == "nativeAcceptedTyped", (row, stage))
            for rule in remaining.intersection(ids):
                witnesses_found.setdefault(rule, row)
        dispositions[rid] = {"sql": row["sql"], "location": locations.get(row["sql"]), "native": native,
                             "stage": stage, "static": static, "relevantProductions": sorted(remaining.intersection(ids))}
    missing = remaining - witnesses_found.keys()
    require(missing == actions.keys(), (missing, actions.keys()))
    return {"checkedVendoredNativeResults": len(records), "vendoredNativeAcceptedTyped": len(sources),
            "vendoredProductions": len(source_incidence), "vendoredAdditionalProductions": source_additions,
            "adjacentPositiveControls": len(POSITIVE_CONTROLS), "isolatedNegativeControls": len(NEGATIVE_CONTROLS),
            "nativeAcceptedTypedProductions": len(required - missing), "nativeRejectedProductions": actions,
            "additionalWitnessByProduction": {i: row["id"] for i, row in sorted(witnesses_found.items())},
            "examples": dispositions}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--grammar-binary", type=Path, default=GRAMMAR)
    parser.add_argument("--report-json", type=Path)
    parser.add_argument("--vendored-report", type=Path, help="same-executable whole-source report for augmented coverage")
    args = parser.parse_args()
    bins, binary, grammar = (p.resolve() for p in (args.local_bin, args.binary, args.grammar_binary))
    inputs = {"binary": binary, "grammarBinary": grammar, "postgres": bins / "postgres", "witnesses": WITNESSES,
              "inventory": FIXTURES / "inventory.json", "upstreamSources": FIXTURES / "sources.json",
              "defaultBridge": DEFAULT_BRIDGE, "fragmentBridge": MODES_BRIDGE, "driver": Path(__file__)}
    for name in ("check_postgresql_cli", "check_postgresql_grammar_cli", "check_postgresql_grammar_modes_cli",
                 "inventory_postgresql_grammar", "check_postgresql_production_coverage", "check_postgresql_raw_actions_cli",
                 "check_postgresql_typed_script_cli", "check_typed_raw_modes_cli"):
        inputs[name] = ROOT / "scripts" / (name + ".py")
    if args.vendored_report:
        inputs["vendoredReport"] = args.vendored_report
        inputs["grammarSource"] = FIXTURES / "source/src/backend/parser/gram.y"
        inputs["listHeader"] = server_headers(bins) / "nodes/pg_list.h"
    hashes = {key: digest(path) for key, path in inputs.items()}
    rows = witnesses(WITNESSES.read_bytes())
    require(len(rows) == 2581, "pinned witness population changed")
    rules, families, domain = denominator()
    excluded = with_la_boundary(rules)
    required = set(range(1, len(rules))) - {excluded["id"]}
    reductions = {row["id"]: sorted(set(ids)) for row, ids, _ in replay(grammar, rows, rules, families, domain)}
    require(set(reductions) == {r["id"] for r in rows}, "missing grammar result")
    stages = {s: {} for s in STAGES}
    outcomes = {c: {k: {} for k in STATIC} for c in CONTEXTS}
    counts = defaultdict(Counter)
    counts_by_context = {c: Counter() for c in CONTEXTS}

    with TemporaryDirectory(prefix="sqlean-production-incidence-") as tmp:
        temp = Path(tmp)
        schema = temp / "empty.json"
        schema.write_text(json.dumps(EMPTY))
        native, version = native_observations(bins, rows, temp)

        def inspect(row):
            observed = native[row["id"]]
            explicit = classify(row, observed, typed(binary, row["mode"], row["sql"], "--schema", schema))
            standard = classify(row, observed, typed(binary, row["mode"], row["sql"]))
            require(explicit[0] == standard[0], (row, explicit, standard))
            return explicit[0], (explicit[1], standard[1])

        with ThreadPoolExecutor(max_workers=4) as pool:
            for row, (stage, verdicts) in zip(rows, pool.map(inspect, rows), strict=True):
                counts[row["mode"]][stage] += 1
                wid = row["id"]
                for rule in reductions[wid]:
                    stages["grammar"].setdefault(rule, wid)
                    stages[stage].setdefault(rule, wid)
                if stage != "nativeAcceptedTyped":
                    continue
                for context, status in zip(CONTEXTS, verdicts, strict=True):
                    counts_by_context[context][status] += 1
                    for rule in reductions[wid]:
                        outcomes[context][status].setdefault(rule, wid)

    require(set(stages["grammar"]) == required == set().union(*(set(stages[s]) for s in STAGES[1:])),
            "source-reachable reduction coverage changed")
    for context in CONTEXTS:
        require(set().union(*(set(v) for v in outcomes[context].values())) == set(stages["nativeAcceptedTyped"]),
                f"unclassified native-accepted productions in {context}")

    counts_by_stage = {s: len(first) for s, first in stages.items()}
    static_counts = {c: {k: len(v) for k, v in by_status.items()} for c, by_status in outcomes.items()}
    report = {
        "postgresCommit": COMMIT, "serverVersion": version, "sha256": hashes, "witnessCount": len(rows),
        "sourceProductions": len(rules) - 1, "sourceReachableProductions": len(required),
        "tokenOnlyProduction": excluded, "scope": "Each reduction is counted once in each category containing a "
        "witness. Static categories classify complete native-accepted witness texts, including all their statements. "
        "Occurrences establish finite witness incidence. General semantics require a separate derivation.",
        "contexts": {"explicitEmpty": EMPTY, "commandLineDefault": "no schema or parameters supplied"},
        "witnessesByMode": dict(counts), "nativeAcceptedWitnessesByStaticOutcome": counts_by_context,
        "productionCounts": counts_by_stage, "nativeAcceptedStaticProductionCounts": static_counts,
        "withoutNativeAcceptedTypedWitness": sorted(required - stages["nativeAcceptedTyped"].keys()),
        "withoutValidWitnessInExplicitEmptyContext": sorted(required - outcomes["explicitEmpty"]["valid"].keys()),
        "firstWitnessByProduction": stages, "firstNativeAcceptedStaticWitnessByProduction": outcomes,
    }
    if args.vendored_report:
        with TemporaryDirectory(prefix="sqlean-source-incidence-") as tmp:
            report["augmented"] = augmented_coverage(args.vendored_report, bins, binary, grammar, rules, families,
                                                      domain, required, stages["nativeAcceptedTyped"], Path(tmp))
        print("Augmented source incidence:", report["augmented"]["nativeAcceptedTypedProductions"],
              "native-accepted typed productions and", len(report["augmented"]["nativeRejectedProductions"]),
              "production exclusions checked against pinned PostgreSQL parser actions.")
    require(hashes == {k: digest(v) for k, v in inputs.items()}, "a checked input changed")
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(report, indent=2) + "\n")
    print(f"PASS: {len(rows)} PostgreSQL {version} source witnesses in {len(counts)} modes: {counts_by_stage}")
    print(f"Native-accepted witness productions under the explicit empty context: {static_counts['explicitEmpty']}")


if __name__ == "__main__":
    main()
