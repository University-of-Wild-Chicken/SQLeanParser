#!/usr/bin/env python3
"""Compare PostgreSQL 16.15 rule and row-policy targets in compact catalogs."""
import argparse
from collections import Counter
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest
from check_initial_database_transitions_cli import local_cluster
from check_policy_production_pairs_cli import inputs as policies
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_production_pairs_cli import probes
from check_rule_production_pairs_cli import IDS as RULE_IDS
from check_vendored_postgresql_cli import collect

SOURCE = "374739a710eb9544ea38effa8cc35dec4b173a7122d677c0807a5abc8ed53407"
# The baseline printer lowered the comma-separated FROM list in rule r7
# (upstream index 226) to CROSS JOINs. The current printer preserves the list.
BASELINE_FORMS = "1ed399a033bf66a4a5a6dcd4dea90429d45f1104d142c2a4643cef2bc304abff"
FORMS = "1c5478c85d978c4eb64731493f4e486a3bdb7c13682813a4fb32d8a921fc74dc"
BEFORE = "f88f4025b58382e24f409c69dbfd865f175d62c732b9ff8be82515be82a95c0c"
RETAINED = "38421bb2d7f00f2fa3297089d6e3c0fa94e688160fd12f0577814534de561e5b"
NATIVE = "df55e2e9922fb824116c2d23dab806a1e3eb3904c563c28cbd629ac73281932f"
GENERATED = "5c61ed6f84cd96be6dba1d9cce66565f649a8bf6277671e4a74b67947b6fcf1e"
PAIR_FORMS = "4d3069a3b59aa9bce6c86e222344c3a5f3dcbb946879fda6c2273a39068b9a84"
PAIR_BEFORE = "3a846c5c9c9a34fc0151f7f7132d190750d26f25a2eaf9025c2c80be4df6f502"
PAIR_RETAINED = "032f65a039160c8a50cf64a244858fd2be20f054e3b384c4bb99f7c422817b27"
# Stock pg_description is always present in the bootstrap catalog. A
# temporary table can shadow it on an unqualified lookup.
PROTECTED = {33, 150, 151}
CHANGED_PAIRS = {2, 3, 4, 22, 23, 24, 25, 28, *range(157, 165)}
RULE = re.compile(r"^\s*create\s+(?:or\s+replace\s+)?rule\b", re.I)
POLICY = re.compile(r"^\s*(?:create|alter)\s+policy\b", re.I)
EMPTY = {"tables": []}


def corpus():
    commit, _, texts, _ = collect()
    # Three renames are RenameStmt. AS UGLY is a rejected policy mode.
    skip = {("src/test/regress/sql/rowsecurity.sql", i) for i in (96, 1400, 1407)}
    skip.add(("src/test/regress/sql/event_trigger.sql", 510))
    queries = sorted(q for q, locations in texts.items()
                     if (RULE.match(q) or POLICY.match(q)) and tuple(locations[0][:2]) not in skip)
    require(commit == COMMIT and len(queries) == 266 and digest(queries) == SOURCE, "unreviewed rule/policy texts")
    return queries


def family(sql):
    return "rule" if RULE.match(sql) else "policy"


def changed():
    return {sql: ("invalid", family(sql) + ".missing_relation")
            for i, sql in enumerate(corpus()) if i not in PROTECTED}


def observe(db, sql):
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql, prepare=True)
    except psycopg.Error as error:
        return error.sqlstate
    return "00000"


def inspect(sql, row, absent, target=None):
    kind = family(sql)
    info = row["staticContract"]
    require(info["kind"] == kind + "-prerequisites" and info["stage"] == "catalog-check" and
            info["status"] == row["status"] and "outputRules" not in row and "outputPolicyState" not in row,
            (sql, row))
    if target is not None:
        require(info["target"] == target, (sql, row))
    if absent:
        require(row["status"] == "invalid" and code(row) == info["obstruction"] == kind + ".missing_relation" and
                row["refutation"] == "closed-" + kind + "-target" and row["evidence"] == "none" and
                info["resolution"] == "closed-tables" and info["obligations"] == [] and
                info["conditions"] == row["externalConditions"] and info["conditions"] and
                info["missingRelation"] == info["target"], (sql, row))
    else:
        pending = ["ruleState"] if kind == "rule" else ["privilegeState", "policyState"]
        require(row["status"] == "unsupported" and code(row) == kind + ".catalog" and
                info["resolution"] == "lookup" and [o["field"] for o in info["obligations"]] == pending and
                "refutation" not in row and "missingRelation" not in info, (sql, row))


def replay(args, path, db, generated):
    if generated:
        grammar = probes()
        queries = [grammar[i]["sql"] for i in RULE_IDS] + policies()
        require(len(queries) == 165 and digest(queries) == GENERATED, "changed rule/policy production pairs")
        new = CHANGED_PAIRS
    else:
        queries = corpus()
        new = set(range(len(queries))) - PROTECTED
    forms, rows = paired(args.binary, path, EMPTY, queries)
    upstream_forms = BASELINE_FORMS if args.baseline else FORMS
    require(digest(list(enumerate(forms))) == (PAIR_FORMS if generated else upstream_forms), "canonical SQL drift")
    from check_system_protection_cli import confirm
    held = [(i, confirm(r) if not (generated or args.baseline) else r)
            for i, r in enumerate(rows) if i not in new]
    require(digest(held) == (PAIR_RETAINED if generated else RETAINED), "earlier results changed")
    if args.baseline:
        require(digest(rows) == (PAIR_BEFORE if generated else BEFORE), "prior reports changed")
    pairs, states = [], []
    for i, (sql, rendered, row) in enumerate(zip(queries, forms, rows, strict=True)):
        pairs.append((i, sql, rendered))
        state = observe(db, sql)
        require(state == observe(db, rendered), ("native rendering changed", i, sql))
        states.append((i, state))
        if i in new:
            inspect(sql, row, not args.baseline, ["witness_1"] if generated else None)
        elif not generated:
            inspect(sql, dict(held)[i], False, ["pg_description"])
            require(state == "42501", (sql, state))
    totals = Counter((family(queries[i]), state) for i, state in states if i in new)
    if generated:
        require(totals == {("rule", "42P01"): 3, ("policy", "42P01"): 13} and
                all(code == "42P01" for _, code in states), totals)
    else:
        require(totals == {("rule", "42P01"): 140, ("policy", "42P01"): 102,
                           ("policy", "3F000"): 3, ("policy", "42704"): 18} and digest(states) == NATIVE, totals)
    direct(args.binary, path, pairs, rows)
    require((forms, rows) == paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), queries),
            "empty variable list changed the result")
    return totals


def controls(args, path, db):
    def snapshot(*names):
        return dict(tables=[dict(name=n, columns=[dict(name="x", type="int")]) for n in names])

    def case(context, sql, missing=None, state=None):
        (rendered,), (row,) = paired(args.binary, path, context, [sql])
        direct(args.binary, path, [(0, sql, rendered)], [row])
        if not args.baseline and state == "42501" and missing is None and context == EMPTY:
            from check_system_protection_cli import confirm
            row = confirm(row)
        inspect(sql, row, missing is not None and not args.baseline, missing)
        if state is not None:
            require(observe(db, sql) == observe(db, rendered) == state, (sql, state, observe(db, sql)))

    rule = "CREATE RULE a AS ON INSERT TO {} DO INSTEAD NOTHING"
    policy = "CREATE POLICY p ON {} USING (true)"
    change = "ALTER POLICY p ON {} TO absent"
    case(EMPTY, change.format("missing"), ["missing"], "42704")
    case(EMPTY, rule.format("postgres.public.t"))
    for template in (rule, policy):
        case(EMPTY, template.format('"Unquoted name"'), ["Unquoted name"], "42P01")
        case(EMPTY, template.format("private.t"), ["private", "t"], "3F000")
        with db.transaction(force_rollback=True):
            db.execute("CREATE SCHEMA private")
            db.execute("CREATE ROLE limited")
            db.execute("SET LOCAL ROLE limited")
            case(EMPTY, template.format("private.t"), ["private", "t"], "42501")
        case(EMPTY, template.format("pg_description"), state="42501")
        with db.transaction(force_rollback=True):
            db.execute("CREATE TEMP TABLE pg_description(x int)")
            case(snapshot("pg_description"), template.format("pg_description"), state="00000")
        case(EMPTY, template.format("pg_temp.t"))
        case(EMPTY, template.format("pg_catalog.t"))
        case(EMPTY, template.format("information_schema.t"))
        case(snapshot("t"), template.format("other.t"))
        case(dict(tables=[dict(name="t", columns=[dict(name="x", type="int")], primaryKey=["x"])]),
             template.format("u"))
        case(dict(tables=[dict(name="t", columns=[dict(name="x", type="int")], namedKeys={"u": ["x"]})]),
             template.format("u"))
    db.execute("CREATE TABLE t(x integer)")
    for template in (rule, policy):
        case(snapshot("t"), template.format("t"), state="00000")
        case(snapshot("t"), template.format("other"), ["other"], "42P01")
    case(snapshot("t"), change.format("t"), state="42704")
    db.execute("CREATE POLICY p ON t")
    case(snapshot("t"), "ALTER POLICY p ON t TO public", state="00000")
    long = "x" * 63
    db.execute("CREATE TABLE " + long + "(x integer)")
    for template in (rule, policy):
        case(snapshot("t", long), template.format(long + "z"), state="00000")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "schema.json"
        upstream = replay(args, path, db, False)
        generated = replay(args, path, db, True)
        controls(args, path, db)
    print("PostgreSQL 16.15 rules and policies", "baseline" if args.baseline else "refuted", upstream, generated)


if __name__ == "__main__":
    main()
