#!/usr/bin/env python3
"""Check SELECT inputs across WITH scopes and selected regclass signatures.

Parse both spellings with PostgreSQL 16.15. The tested statements never
receive Bind or Execute, including sequence functions and writable CTEs.
"""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY, corpus, observe, previous

PROFILE = "sqlean-pg16-select-inputs-v0.1"
CALL = "select.missing_call_relation"
READ = "select.missing_with_relation"
CAST = "select.missing_with_regclass"
WRITE = "select.missing_with_target"
# Sorted, unique upstream IDs in the pinned SELECT dependency corpus.
CALLS = [
    17515, 17516, 17517, 17518, 17519, 17520, 17521, 17522, 17523, 17526, 17527, 17528, 17529,
    18981, 18982, 18983, 18984, 18985, 18986, 18987, 18988, 18989, 18990, 18998, 18999, 19000,
    19001, 19002, 19003, 19004, 19005, 19006, 19007, 19008, 19009, 19010, 19011, 19012, 19013,
    19014, 19015, 19016, 19017, 19470, 21951, 21952, 21953, 21954, 21955, 21956, 21957, 21958,
    21959, 21960, 21961, 22192, 22193, 22194, 22199, 22200, 22201, 22202, 22203, 22639, 22640,
    22641, 22642, 22643, 22644, 22645, 22646, 22647, 22648, 22649, 22650, 22651, 22652, 22653,
    36283,
]
KEPT = [
    15352, 15353, 16217, 16328, 16343, 18147, 18991, 18992, 18993, 18994, 18995, 18996, 18997,
    19174, 19232, 19659, 20955, 20956, 20957, 20958, 20961, 20962, 20963, 20964, 20965, 20966,
    20967, 20968, 20969, 20970, 21369, 21525, 21526, 21527, 21528, 21529, 21530, 21531, 21532,
    21533, 21534, 21535, 21536, 21537, 21544, 21545, 21546, 21547, 21548, 21549, 21554, 21622,
    21962, 21963, 21999, 22014, 25073, 25074, 25079, 25080, 25081, 25092, 25093, 25110, 25116,
    25118, 25125, 25132, 25137, 25150, 25170, 25171, 25182, 25185, 25187, 34641, 34904, 35281,
    35282, 35283, 36164, 36588, 36589, 36602, 36603, 36950, 37740, 37796, 37797, 37798, 37799,
]
EXPECTED = {
    **dict.fromkeys(CALLS, CALL),
    25097: CAST,
    25102: WRITE, 25103: WRITE, 25104: WRITE, 25120: WRITE,
    25108: READ, 25175: READ, 37801: READ,
}


def changed():
    texts = corpus()
    return {texts[i]: ("invalid", why) for i, why in EXPECTED.items()}


def signature(db, plan):
    name = plan["routinePath"][-1]
    arity = plan["arity"]
    require(plan["routinePath"] in ([name], ["pg_catalog", name]) and
            plan["argumentOids"][0] == 2205 and
            any(str(plan["procedureOid"]) in c and name in c for c in plan["conditions"]), plan)
    # Compare against all stock candidates here, independently of Lean's
    # generated inventory. Account for omitted defaults and variadic tails.
    rows = db.execute("""
        SELECT oid::int,proargtypes::text,proretset,provariadic::int,proargmodes
          FROM pg_catalog.pg_proc
         WHERE pronamespace=11 AND proname=%s AND
               ((provariadic=0 AND %s BETWEEN pronargs-pronargdefaults AND pronargs)
                OR (provariadic<>0 AND %s>=pronargs-pronargdefaults-1))
    """, (name, arity, arity)).fetchall()
    require(len(rows) == 1 and rows[0][:4] == (plan["procedureOid"], " ".join(map(str, plan["argumentOids"])),
                                             plan["returnsSet"], 0), (rows, plan))
    if arity == 1 and plan["routinePath"] == [name]:
        require(plan["returnsSet"] and plan["rangeFunction"] and "o" in rows[0][4], plan)


def inspect(db, row, why):
    plan = row["staticContract"]
    require(row["profile"] == PROFILE and row["status"] == "invalid" and
            row["refutation"] == "select-required-input" and row["evidence"] == "none" and
            not any(k.startswith("output") for k in row) and
            plan["obstruction"] == code(row) == why and plan["conditions"] == row["externalConditions"] and
            plan["status"] == "invalid" and plan["kind"] == "select-required-inputs" and
            plan["stage"] == "catalog-check" and plan["resolution"] == "closed-relations" and
            plan["obligations"] == [] and plan["missingRelation"] and plan["conditions"], row)
    if why == CALL:
        signature(db, plan)
    elif why == WRITE:
        require(plan["binding"], plan)
    elif why == CAST:
        require(any("pg_catalog.regclass" in c for c in plan["conditions"]), plan)
    return plan["missingRelation"]


def upstream(args, path, db):
    sql = corpus()
    ids = sorted([*EXPECTED, *KEPT])
    texts = [sql[i] for i in ids]
    forms, rows = paired(args.binary, path, EMPTY, texts)
    require((forms, rows) == paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), texts),
            "empty raw variables changed the SELECT inputs")
    items = list(zip(ids, texts, forms, strict=True))
    before = args.baseline or args.before_required_calls
    historical = before or args.before_select_requirements or args.before_obligations
    forms_pin = ("f5c1ffa8d5ceb412b959456c6803ae9b94e4c7c83e2cf43ed292d89d1b00a247"
                 if historical else
                 "f4c639fa05c5130bbd7f4130016f4a0b3ca3027d09ef888791ee6395fefc831b")
    require(len(set(ids)) == 178 and digest(items) == forms_pin, "unreviewed SELECT inputs")
    held = [(i, row) for i, row in zip(ids, rows, strict=True) if i in KEPT]
    if not historical:
        from check_select_requirements_cli import restore_compact_controls
        held = restore_compact_controls(held, 13)
    unchanged = [(i, r) for i, r in held if i not in {25074, 25081, 25132}]
    if before or args.before_select_requirements:
        require(len(unchanged) == 88 and digest(unchanged) ==
                "76d5c098de650647dea277c496595a9e5309bc1fb9d74bd349e7c830743aa785",
                "prior query reports drifted")
        pin = ("600e4a8fc4042bc9c69be74f408be559ce0b71fe819bb10ca2b8f4d52a22fb11" if before else
               "c3960ebc9873aa75916d0aad9ce63c01f3fd8abf4b15e2794c9dff41a074f1b7")
    else:
        unchanged = [(i, row) for i, row in unchanged if i not in {25092, 25093, 25125}]
        require(len(unchanged) == 85 and digest(unchanged) ==
                ("eefdbc4f0181a1b7a7faf9627206747bad4835c0aedbd24bb3161abd050144b1"
                 if args.before_obligations else
                 "31f2be0ac97007ade6edf7d3dbf42d73b4ecb74037e0f5290af2f332fdbe21e7"),
                "unrelated query reports drifted")
        pin = ("5d8103d3d2ad849f05ac8f657a51a0de8c51a17b5c143e551556cd8dbf95a7dc"
               if args.before_obligations else
               "e177024de1ee01eca19c76ec0ecd8e1d4dc5278d89c3b42de3d3f35578aefa4c")
    require(len(held) == 91 and digest(held) == pin, "recursive controls changed")
    cases, expected, paths, states = [], [], [], []
    for item, row in zip(items, rows, strict=True):
        i, text, form = item
        if i not in EXPECTED:
            continue
        if not args.baseline:
            paths.append((i, inspect(db, row, EXPECTED[i])))
        state = observe(db, text)
        require(state == observe(db, form) == ("42P19" if i == 25102 else "42P01"), (i, state, text))
        states.append(state)
        cases.append(item)
        expected.append(row)
    if args.baseline:
        require(digest(rows) == "eb04cf22c2517bc59978742e4097cfca77b353f282976099b82b7c686aad26b7",
                "prior SELECT inputs changed")
        previous(args.binary, path, cases, expected, "50349e6112a62d5538fabe7765b1606ff5a2412db95789eee15f27bce530321c")
    else:
        require(digest(paths) == "31ad6dfa5069c4297a701d45e1f6925ce442e7028b249d5b5143a8b2658cfeb2", paths)
        direct(args.binary, path, cases, expected)
    print("PostgreSQL 16.15 SELECT inputs", dict(Counter(EXPECTED.values())),
          "controls", len(held if before else unchanged), "native", dict(Counter(states)))


def controls(args, path, db):
    examples = [
        ("SELECT pg_catalog.nextval('t')", CALL),
        ("SELECT setval('t',1)", CALL),
        ("SELECT pg_catalog.setval('t',1,true)", CALL),
        ("SELECT * FROM pg_partition_tree('t')", CALL),
        ("SELECT * FROM pg_partition_ancestors('t')", CALL),
        ("SELECT brin_summarize_range('t',1)", CALL),
        ("SELECT table_to_xml('t',false,true,'')", CALL),
        ("WITH t AS (SELECT 1) SELECT 't'::regclass", CAST),
        ("WITH t AS (SELECT 1) SELECT * FROM pg_partition_tree('t')", CALL),
        ("WITH x AS (SELECT 1) SELECT count(*) FROM t LEFT JOIN x ON true", READ),
        ("WITH RECURSIVE d AS (DELETE FROM t USING a), a AS (SELECT 1) SELECT 1", WRITE),
        ("WITH RECURSIVE d AS (UPDATE t SET x=1 FROM a), a AS (SELECT 1) SELECT 1", WRITE),
    ]
    texts = [text for text, _ in examples]
    forms, reports = paired(args.binary, path, EMPTY, texts)
    for (text, why), form, row in zip(examples, forms, reports, strict=True):
        if args.baseline:
            require(row["status"] == "unsupported", (text, row))
        else:
            require(inspect(db, row, why) == ["t"], (text, row))
        require(observe(db, text) == observe(db, form) == "42P01", text)
    table = dict(name="t", columns=[dict(name="x", type="int", nullable=False)])
    key = dict(table, name="other", primaryKey=["x"], namedKeys={"t": ["x"]})
    registry = dict(searchPath=["public"], definitions=[])
    for env in (dict(tables=[table]), dict(tables=[key]), dict(EMPTY, routineRegistry=registry), None):
        _, answers = paired(args.binary, path, env, texts)
        require(all(r["profile"] != PROFILE for r in answers), (env, answers))
    with db.transaction(force_rollback=True):
        db.execute("CREATE TABLE t(x int NOT NULL)")
        for text, form in zip(texts, forms, strict=True):
            require(observe(db, text) == observe(db, form) == "00000", text)
    # A competing public overload violates the sole-candidate premise.
    with db.transaction(force_rollback=True):
        db.execute("CREATE FUNCTION public.setval(text, int) RETURNS int LANGUAGE sql AS 'SELECT $2'")
        require(observe(db, "SELECT setval('t',1)") == "00000", "user overload ignored")
        require(observe(db, "SELECT pg_catalog.setval('t',1)") == "42P01", "qualified stock input")
    probes = [
        "SELECT nextval('missing')", "SELECT public.setval('t',1)", "SELECT setval('t','1')",
        "SELECT setval('1234',1)", "SELECT setval('pg_temp.t',1)", "SELECT setval('pg_class',1)",
        "SELECT pg_partition_tree('t')", "SELECT setval('T',1)",
    ]
    rendered, opened = paired(args.binary, path, EMPTY, probes)
    if not (args.baseline or args.before_required_calls or args.before_select_requirements or args.before_obligations):
        from check_call_actions_cli import inspect as inspect_action
        from check_guarded_utility_syntax_cli import describe
        from check_stock_query_analysis_cli import compare
        # The unqualified nextval case now has an independent call-action plan.
        plan, _, _ = inspect_action(opened[0], True)
        require(plan["missingRelation"] == ["missing"] and plan["bindings"][0]["name"] == "nextval", plan)
        # Supplying a table does not close the routine search path. Check the
        # same earlier obligations under both spellings before using stock facts.
        rich_forms, rich = paired(args.binary, path, dict(tables=[table]), probes)
        require(rich_forms == rendered and all(
            r["status"] == "unsupported" and code(r) == "function_signature" and r["profile"] != PROFILE
            and "standaloneCalls" not in r and "queryAnalysis" not in r for r in rich), rich)
        for i, state in enumerate(("42883", "42P01", "00000", "42P01", "00000"), 1):
            fields = [("setval", 20)] if state == "00000" else []
            text, row = probes[i], opened[i]
            require(describe(db, text) == describe(db, rendered[i]) == (state, fields), text)
            pending = row["staticContract"]
            require(pending["kind"] == "select-application" and pending["status"] == "conditional"
                    and pending["path"] == (["public", "setval"] if i == 1 else ["setval"])
                    and pending["actualArity"] == 2 and pending["arguments"] == [
                        dict(input="unknown-string", name=None),
                        dict(input="unknown-string" if i == 2 else "int4", name=None)], (text, pending))
            if i == 1:
                # Schema qualification excludes the pg_catalog overloads.
                proof = row["standaloneCalls"]
                require(row["profile"] == "sqlean-basic-select-v0.37" and row["status"] == "invalid"
                        and row["evidence"] == "none" and row["externalConditions"]
                        and code(row) == "postgresql.42883" and proof["sqlstate"] == state
                        and proof["profile"] == "sqlean-pg16-initial-catalog-v0.1"
                        and proof["rule"] == "name-lookup" and proof["priorDiagnostic"] == rich[i]["diagnostic"],
                        (text, row))
            else:
                compare(row, "function_signature", dict(occurrence=text, sqlstate=state,
                                                        fields=[list(f) for f in fields]))
                require(row["queryAnalysis"]["rule"] == "stock-call"
                        and row["priorDiagnostic"] == rich[i]["diagnostic"], (text, row))
        from check_expression_resolution_cli import previous as prior_expression
        for i in (6, 7):
            row = opened[i]
            require(row["status"] == "invalid" and row["diagnostic"]["code"] == "postgresql.42P01"
                    and row["expressionResolution"]["rule"] == "relation" and row["externalConditions"]
                    and observe(db, probes[i]) == observe(db, rendered[i]) == "42P01", (probes[i], row))
            opened[i] = prior_expression(row)
        opened = opened[6:]
    require(all(r["status"] == "unsupported" and r["profile"] != PROFILE for r in opened), opened)
    _, valid = paired(args.binary, path, EMPTY, [
        "WITH t AS (SELECT 1) SELECT * FROM t",
        "WITH a AS (SELECT 1), b AS (TABLE a) SELECT * FROM b",
        "WITH t AS (SELECT 1) SELECT coalesce((SELECT 1 FROM t),0)",
        "SELECT setval('t'::text,1)",
    ])
    require(all(r["status"] == "valid" and r["profile"] != PROFILE for r in valid), valid)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    versions = parser.add_mutually_exclusive_group()
    versions.add_argument("--baseline", action="store_true")
    versions.add_argument("--before-required-calls", action="store_true")
    versions.add_argument("--before-select-requirements", action="store_true")
    versions.add_argument("--before-obligations", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "schema.json"
        controls(args, path, db)
        upstream(args, path, db)


if __name__ == "__main__":
    main()
