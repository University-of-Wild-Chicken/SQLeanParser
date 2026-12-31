#!/usr/bin/env python3
"""Compare standalone EXPLAIN over an installed SQL function to PostgreSQL 16.15.

Parse and Describe the child independently. Its binding errors take precedence
over bad EXPLAIN options, which in turn take precedence over SQL inlining.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_polymorphic_explain_cli as plans
from audit_polymorphic_target_callers import reports
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import TIERS, schema
from check_polymorphic_obligations_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_registered_ranges_cli import normalize
from check_sql_polymorphic_families_cli import assurance


INPUTS = "eeacc37dad689b6c8b9db2974b5b07afd59b83149e63f5c9ec0c2d5b265b0c3e"
NATIVE = plans.OBSERVATIONS
SYNTAX = "de2bcf7054dc5a04489c2f2fe066e95cee853fb0e075cc2461876cc66f53acf6"
PREDECESSOR = "5ea57e7ac1bb2fabac83227c69d86b72a8c0f31700ebabde9c7e7ab98b5f462b"
PRIOR = "f6929d1fca3cb612f7dd84849ed1136ee74d42a449020021cf1ab54457339545"
# The independent declaration replay supplies the expected child, binding and
# plan facts. It uses a direct caller for the eight already qualified queries.
ATTACHED = "6da63ad860b929f62ce8a6128965acc27b1b98c8593b0be5e9f07ff033c0d88a"
FACTS = set(plans.KEYS) - {"routineLookup", "diagnostic"}
# The predecessor rejected these prefixes without inspecting the child.
PRIOR_OPTIONS = {
    "EXPLAIN (WAL)": "explain_options",
    "EXPLAIN (TIMING)": "explain_options",
    "EXPLAIN (ANALYZE, GENERIC_PLAN)": "explain_options",
    "EXPLAIN (FORMAT bogus)": "postgresql.22023",
    "EXPLAIN (FOO)": "postgresql.42601",
    "EXPLAIN (VERBOSE bogus, VERBOSE TRUE)": "postgresql.42601",
}


def inputs(cases):
    pairs = [(schema(c[3]), c[5]) for c in cases]
    require(fingerprint(cases) == plans.INPUTS and fingerprint(pairs) == INPUTS, "changed EXPLAIN cases")
    return pairs


def programs(binary):
    return inputs(list(plans.cases(binary)))


def replay(args, root, entry):
    index, case = entry
    _, _, _, stored, name, query, child, direct = case
    path = root / f"plan-{index}.json"
    path.write_text(json.dumps(schema(stored)))
    original = typed(args.binary, query, path)
    printed = original["canonical"]
    second = typed(args.binary, printed, path)
    require(original["ast"] == second["ast"] and printed == second["canonical"], (query, printed))
    prefix, select, tail = printed.partition("SELECT ")
    require(prefix.startswith("EXPLAIN ") and select and tail, printed)
    canonical_child = select + tail
    qualified = canonical_child
    if not direct:
        qualified = qualified.replace(f'"{name}"(', f'"public"."{name}"(', 1)
        qualified = qualified.replace('"pg_typeof"(', '"pg_catalog"."pg_typeof"(')
    old_code = PRIOR_OPTIONS.get(query[:-len(child)].strip())
    current, previous = [], []
    for sql, item in ((query, original), (printed, second)):
        if args.prior_binary:
            before = [assurance(args.prior_binary, sql, tier, path) for tier in ("contract", "checked")]
            require(before[0]["status"] == ("invalid" if old_code else "unsupported")
                    and before[0]["diagnostic"]["code"] == (old_code or "table_function_descriptor")
                    and before[1]["status"] == "rejected", ("changed predecessor", sql, before))
            previous.extend(before)
        pair = [assurance(args.binary, sql, tier, path) for tier in ("contract", "checked")]
        left, right = [normalize(doc, sql, qualified, name) for doc in pair]
        # Script spans exclude the terminator and trailing whitespace.
        require(left == normalize(item["static"], sql.rstrip().removesuffix(";"), qualified, name),
                ("different script report", sql, item["static"]))
        require({k: v for k, v in left.items() if k not in TIERS} ==
                {k: v for k, v in right.items() if k not in TIERS}, ("different assurance reports", sql, pair))
        current.append([left, right])
    require(current[0] == current[1], ("changed on round trip", query, printed))
    return printed, canonical_child, fingerprint(original["ast"]), current[0], previous, old_code


def verify(case, pair, native, old_code):
    index, _, _, _, _, query, child, _ = case
    state, fields, parsed, descriptor = native
    left, right = pair
    plan = left["routineExplain"]
    stage = plan["stage"]
    detail = (query, native, left)
    require(plan["strict"] == (index == 73) and left["externalConditions"] and left["namedCall"]
            and left["profile"] == "sqlean-pg16-explain-v0.1", detail)
    if state == "00000":
        require((left["status"], right["status"]) == ("valid", "checked")
                and left["evidence"] == "declarative-derivation" and right["evidence"] == "checker-acceptance"
                and left["typePrecision"] == "exact" and right["typePrecision"] == "family"
                and left["catalogUnchanged"] and stage == "planned" and "sqlstate" not in plan, detail)
        require(len(fields) == 1 and fields[0][0] == "QUERY PLAN"
                and left["outputColumns"] == plan["columns"] == [
                    dict(name="QUERY PLAN", type=fields[0][1], nullable=False)]
                and left["outputCollations"] == ["default" if fields[0][1] == "text" else None], detail)
    else:
        require((left["status"], right["status"]) == ("invalid", "rejected")
                and left["diagnostic"]["code"] == "postgresql." + state and plan["sqlstate"] == state
                and "columns" not in plan and "outputColumns" not in left
                and left["evidence"] == right["evidence"] == "none", detail)
    if parsed != "00000":
        require(parsed == state and descriptor is None and "inlineCheck" not in plan and
                stage in ("range-binding", "candidate-lookup", "name-lookup", "argument-resolution",
                          "input-conversion", "projection"), detail)
        if stage == "projection":
            require(left["explainChild"]["sqlstate"] == state, detail)
    else:
        columns = left["explainChild"]["columns"]
        require([[c["name"], plans.format_name(plans.TYPES.get(c["type"], c["type"]))]
                 for c in columns] == descriptor, detail)
        if state in ("00000", "42P13"):
            inspect = index not in (73, 26, 83) and "WITH ORDINALITY" not in child
            require(plan["inlineCheck"] == inspect, detail)
            if state == "42P13":
                require(inspect and stage == "sql-inlining" and left["recordMismatch"]["sqlstate"] == state, detail)
        else:
            require(stage == "explain-options" and "inlineCheck" not in plan, detail)
    if not old_code:
        return "resolved"
    if parsed != "00000":
        require(old_code == "explain_options", detail)
        return "corrected"
    expected = "postgresql.22023" if old_code == "explain_options" else old_code
    require(stage == "explain-options" and left["diagnostic"]["code"] == expected, detail)
    return "retained"


def controls(binary, path, case):
    _, _, _, stored, _, query, child, _ = case
    base = schema(stored)
    duplicate, competing, hidden = schema(stored), schema(stored), schema(stored)
    duplicate["routineRegistry"]["definitions"].append(stored)
    competing["routineRegistry"]["definitions"].append(
        "CREATE FUNCTION public.array_to_set(a text[]) RETURNS integer LANGUAGE SQL AS 'SELECT 1'")
    hidden["routineRegistry"]["searchPath"] = ["pg_catalog"]
    empty = dict(tables=[], routineRegistry=dict(searchPath=["public"], definitions=[]))
    tests = [(dict(tables=[]), query), (empty, query),
             (dict(base, extra=True), query), (dict(base, routineNamedCall=query), query), (duplicate, query),
             (competing, query), (hidden, query), (schema(stored.replace("array_to_set", "other")), query)]
    tests.extend((base, text) for text in (
        "EXPLAIN ANALYZE " + child, query.replace("*", "count(*)"),
        query.replace("array['one', 'two']", "ARRAY[random()]"),
        query.replace("array['one', 'two']", "ARRAY[(SELECT 1)]"),
        query.replace("array_to_set(", "other.array_to_set("), query.rstrip(";") + " WHERE false"))
    for catalog, sql in tests:
        _, left, right = reports(binary, path, catalog, sql)
        expected = "unsupported" if "routineRegistry" in catalog else "invalid"
        require(left["status"] == expected and right["status"] == "rejected"
                and all(not ({"routineLookup", "routineExplain", "concreteInvocation"} & doc.keys())
                        and doc["evidence"] == "none" for doc in (left, right)), (catalog, sql, left, right))
        if expected == "invalid":
            require(left["diagnostic"]["code"] == "postgresql.42883", left)
    return len(tests)


def run(args, root):
    parser, pg = digest(args.binary), digest(args.local_bin / "postgres")
    require(not args.prior_binary or digest(args.prior_binary) == PREDECESSOR, "wrong predecessor")
    cases = list(plans.cases(args.binary))
    pairs = inputs(cases)
    keys = {fingerprint(row) for row in pairs}
    require(len(keys) == len(cases) == 211, "different standalone plan inventory")
    negative = controls(args.binary, root / "control.json", cases[0])
    native, syntax, results, previous, facts = [], [], [], [], []
    counts, stages, resolved, corrected = Counter(), Counter(), Counter(), Counter()
    with local_cluster(args.local_bin) as db, ThreadPoolExecutor(max_workers=args.jobs) as pool:
        db.execute("SET search_path TO public")
        require(db.info.server_version == 160015 and db.execute("SELECT current_schemas(true)").fetchone()[0]
                == ["pg_catalog", "public"], "expected PostgreSQL 16.15 with pg_catalog before public")
        replays = pool.map(lambda entry: replay(args, root, entry), enumerate(cases))
        for case, data in zip(cases, replays, strict=True):
            _, line, forms, stored, _, query, child, _ = case
            printed, rendered, ast, pair, before, old_code = data
            observed = plans.native(db, forms[0], query, child, line)
            require(observed == plans.native(db, stored, printed, rendered, line), ("different plan", query, printed))
            change = verify(case, pair, observed, old_code)
            counts[change] += 1
            if change == "resolved":
                resolved[observed[0]] += 1
            elif change == "corrected":
                corrected[observed[0]] += 1
            stages[pair[0]["routineExplain"]["stage"]] += 1
            native.append(observed)
            syntax.append([printed, ast])
            results.append(fingerprint(pair))
            previous.append(before)
            facts.append({k: pair[0][k] for k in FACTS if k in pair[0]})
        require(not db.execute("SELECT 1 FROM pg_proc WHERE pronamespace='public'::regnamespace").fetchall(),
                "unexpected persistent installation")
    require(not args.prior_binary or fingerprint(previous) == PRIOR, "changed prior EXPLAIN reports")
    require(fingerprint(native) == NATIVE and fingerprint(syntax) == SYNTAX
            and fingerprint(facts) == ATTACHED, ("changed plan observations", fingerprint(native),
                                                 fingerprint(syntax), fingerprint(facts)))
    require(counts == dict(resolved=165, retained=32, corrected=14) and resolved["00000"] == 97
            and corrected == {"42804": 4, "42883": 4, "42703": 4, "42701": 2}, (counts, resolved, corrected))
    require(digest(args.binary) == parser and digest(args.local_bin / "postgres") == pg and
            (not args.prior_binary or digest(args.prior_binary) == PREDECESSOR), "executables changed")
    return dict(binarySha256=parser, postgresSha256=pg, serverVersion=160015,
                driverSha256=digest(Path(__file__)), generatorSha256=digest(Path(plans.__file__)),
                predecessorSha256=PREDECESSOR, priorReportsSha256=PRIOR, inputsSha256=INPUTS,
                nativeSha256=NATIVE, syntaxSha256=SYNTAX, attachedFactsSha256=ATTACHED,
                reportsSha256=fingerprint(results), contextsSha256=fingerprint(sorted(keys)),
                contexts=len(keys), distinctSources=len({q for _, q in pairs}),
                installations=len({c[3] for c in cases}), qualified=sum(c[7] for c in cases),
                originalPlans=sum(bool(c[1]) for c in cases), boundaryControls=negative,
                stages=stages, sqlstates=Counter(x[0] for x in native), childStates=Counter(x[2] for x in native),
                resolvedStates=resolved, correctedStates=corrected, **counts)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--prior-binary", type=Path)
    cli.add_argument("--report-json", type=Path)
    cli.add_argument("--jobs", type=int, default=3)
    args = cli.parse_args()
    with TemporaryDirectory() as folder:
        result = run(args, Path(folder))
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Standalone EXPLAIN", result["contexts"], "resolved", result["resolved"],
          "corrected", result["corrected"], "retained", result["retained"], result["stages"])
