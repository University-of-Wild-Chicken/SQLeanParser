#!/usr/bin/env python3
"""Check PostgreSQL 16.15 DROP AGGREGATE and DROP OPERATOR lookup order and schema access."""
from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_supplied_statements import digest
from check_address_production_pairs_cli import checked_report
from check_assurance_cli import EXE, ROOT
from check_domain_production_pairs_cli import typed
import check_family_transitions_cli as families
import check_operator_transitions_cli as operators
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require


PREVIOUS = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-23-object-removal"
# Use the same inventory extraction queries and exact SQL pairs as the frozen replay.
LEDGER_HASH = "2be705c994ee02f6d23837723ec5e168769eb0f4958b8203a75a608e781589c0"
RECORD_HASH = "bfaab0da7b6d3f73330ae72d9b64aecc13363f56d9ebd18dd4a612fb22bd2556"
CONTROL_PAIRS = "9a350adaab922d1f3136d6ead3b8f28d537ae0f2c6881ded29660fbaab4c72a0"
CONTROL_TREES = "a55265ef76407f5d14dfd5be3d874b3c547e8f72bbf56fffaaeec79e549e9d7f"
ORIGINAL_TREES = "939f0b7bf00e4ef17c169feb3aa74019ed1965fc540546771a34929228d3800a"
FAMILY_PRIOR = "6462e1b226f4f3bf0b8dbef5a9c4c9a7427a09addb686b203093fe55fbf14ff6"
OBJECT, FAMILY = "operator_object.catalog", "opfamily.catalog"
PHYSICAL = {OBJECT: "OperatorObjectState", FAMILY: "OperatorFamilyDefinitionState"}


def frozen():
    script, records = PREVIOUS / "operators.py", PREVIOUS / "operators.json"
    require(digest(script) == LEDGER_HASH and digest(records) == RECORD_HASH, "changed lookup cohort")
    spec = spec_from_file_location("operator_inventory", script)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    archive = json.loads(records.read_bytes())
    require(archive["bootstrap"]["records"] == archive["ordinary"]["records"], "prior roles differed")
    return module, archive


# Missing type and schema names are deliberately paired with a denied
# namespace. The first lookup to fail determines the outcome.
CONTROLS = [
    ("DROP AGGREGATE IF EXISTS hidden.foo(no_such_type)", "00000"),
    ("DROP AGGREGATE IF EXISTS foo(no_such_type,hidden.x)", "00000"),
    ("DROP AGGREGATE IF EXISTS foo(hidden.x,no_such_type)", "42501"),
    ("DROP AGGREGATE IF EXISTS hidden.foo(int)", "42501"),
    ("DROP AGGREGATE hidden.foo(no_such_type)", "42704"),
    ("DROP AGGREGATE IF EXISTS foo(IN item no_such_type)", "00000"),
    ("DROP AGGREGATE foo(IN item no_such_type)", "42704"),
    ("DROP AGGREGATE IF EXISTS foo(ORDER BY no_such_type)", "00000"),
    ("DROP AGGREGATE IF EXISTS foo(int), hidden.foo(int)", "42501"),
    ("DROP AGGREGATE IF EXISTS foo(missing.x), foo(int)", "00000"),
    ("DROP AGGREGATE IF EXISTS hidden.foo(missing.x)", "00000"),
    ("DROP AGGREGATE missing.foo(hidden.x)", "42501"),
    ("DROP AGGREGATE foo(missing.x)", "3F000"),
    ("DROP AGGREGATE IF EXISTS int4um(int)", "42809"),
    ("DROP OPERATOR missing.+(int,int)", "42883"),
    ("DROP OPERATOR hidden.+(no_such_type,int)", "42704"),
    ("DROP OPERATOR IF EXISTS hidden.+(no_such_type,int)", "42501"),
    ("DROP OPERATOR IF EXISTS hidden.+(int,NONE)", "42501"),
    ("DROP OPERATOR IF EXISTS +(missing.x,hidden.z)", "42501"),
    ("DROP OPERATOR IF EXISTS +(missing.x,int)", "42501"),
    ("DROP OPERATOR +(missing.x,int)", "3F000"),
    ("DROP OPERATOR IF EXISTS +(int,missing.x)", "00000"),
    ("DROP OPERATOR IF EXISTS public.##-##(missing.x,int)", "00000"),
    ("DROP OPERATOR IF EXISTS public.##-##(NONE,int)", "00000"),
    ("DROP AGGREGATE IF EXISTS foo(no_such_type), probe(int)", "00000"),
    ("DROP AGGREGATE IF EXISTS probe(int), hidden.foo(int)", "42501"),
]


def reviewed(args, path, replay, archive):
    prior = archive["ordinary"]["records"]
    rows = typed(args.binary, path, [r["sql"] for r in prior], {"tables": []})
    require(len(rows) == 73 and replay.fingerprint([a["ast"] for a in rows]) == ORIGINAL_TREES, "tree drift")
    cases, family_prior = [], []
    decisions = families.changed()
    operator_prior, outcomes = [], operators.changed()
    for r, row in zip(prior, rows, strict=True):
        static = row["static"]
        if r["original"] == FAMILY:
            if not args.baseline:
                state = static["familyTransition"]["sqlstate"]
                require(static["externalConditions"] and (static["status"], static.get("diagnostic", {}).get("code"))
                        == decisions[r["sql"]] == (("invalid", "postgresql." + state) if state else ("valid", None)),
                        ("conditional family drop", r["sql"]))
                static = families.previous(static)
            family_prior.append(static)
        elif r["original"] == OBJECT:
            if not args.baseline:
                state = static["operatorTransition"]["sqlstate"]
                require(static["externalConditions"] and (static["status"], static.get("diagnostic", {}).get("code"))
                        == outcomes[r["sql"]] == (("invalid", "postgresql." + state) if state else ("valid", None)),
                        ("conditional operator or aggregate drop", r["sql"]))
                static = operators.previous(static)
            operator_prior.append(static)
        require(r["canonical"] == row["canonical"] and static["status"] == "unsupported" and
                static["diagnostic"]["code"] == r["original"], ("table-only drift", r["sql"]))
        cases.append((r["sql"], r["canonical"], r["original"], row["ast"]))
    require(len(operator_prior) == 42 and families.digest(operator_prior) ==
            "0da620aa3f91db64ff3a92db8b0cc4266f8e42e100d08b6e9683c69b6912ebe9",
            "operator and aggregate drop prerequisites changed")
    require(len(family_prior) == 31 and families.digest(family_prior) == FAMILY_PRIOR,
            "operator family drop prerequisites changed")
    extras = typed(args.binary, path, [q for q, _ in CONTROLS], {"tables": []})
    controls = [(q, r["canonical"], OBJECT, r["ast"]) for (q, _), r in zip(CONTROLS, extras, strict=True)]
    require(replay.fingerprint([(q, c) for q, c, _, _ in controls]) == CONTROL_PAIRS and
            replay.fingerprint([r["ast"] for r in extras]) == CONTROL_TREES, "unreviewed control")
    return cases, controls


def outputs(args, path, rows, env):
    left, right = [typed(args.binary, path, [x[i] for x in rows], env) for i in (0, 1)]
    for (q, form, kind, ast), a, b in zip(rows, left, right, strict=True):
        require(a["canonical"] == form == b["canonical"] and a["ast"] == ast == b["ast"] and
                a["static"] == b["static"], ("rendering", q))
        yield q, form, kind, a["static"]


def decided(doc, sql, state, kind, before, after=None):
    if state == "00000":
        expected = before if after is None else after
        require(doc["status"] == "valid" and doc.get("catalogUnchanged", False) == (before == expected) and
                doc["output" + PHYSICAL[kind]] == expected, ("successor", sql))
    else:
        require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + state and
                not any(k.startswith("output") for k in doc), ("refutation", sql, state, doc.get("diagnostic")))


def deferred(doc, sql):
    require(doc["status"] == "unsupported" and "outputOperatorObjectState" not in doc,
            ("partial facts", sql, doc["status"], doc.get("diagnostic")))


def replay_role(args, path, db, replay, archive, cases, role):
    old = {r["sql"]: r for r in archive[role]["records"]}
    facts = replay.ledgers(db, cases)
    require(replay.fingerprint(facts) == archive[role]["inventorySha256"], ("catalog drift", role))
    namespaces = replay.authority(db)["schemas"]
    result = {}
    # Reuse exactly the earlier inventories before adding closed pg_namespace names.
    for complete in ([False] if args.baseline else [False, True]):
        records = []
        for field, current in facts.items():
            env = deepcopy(current)
            key = PHYSICAL[field]
            before = env[key[0].lower() + key[1:]]
            if field == OBJECT and complete:
                before["schemas"] = namespaces
            group = [row for row in cases if row[2] == field]
            for q, form, kind, doc in outputs(args, path, group, env):
                state = replay.native(db, q)
                require(state == old[q]["sqlstate"] == replay.native(db, form), ("native drift", q))
                if args.baseline:
                    require(doc["status"] == old[q]["status"] and
                            doc.get("diagnostic", {}).get("code") == old[q]["diagnostic"], ("prior decision", q))
                was_open = old[q]["status"] == "unsupported"
                if was_open and (args.baseline or (not complete and
                                                    ("no_such_schema." in q or "testns." in q))):
                    deferred(doc, q)
                else:
                    decided(doc, q, state, kind, before)
                if was_open and (args.baseline or complete):
                    for sql in (q, form):
                        checked_report(args.binary, path, sql, doc)
                records.append(dict(sql=q, canonical=form, status=doc["status"], sqlstate=state,
                                    diagnostic=doc.get("diagnostic", {}).get("code")))
        counts = Counter(r["status"] for r in records)
        expected = (dict(valid=8, invalid=56, unsupported=9) if args.baseline else
                    dict(valid=14, invalid=59) if complete else dict(valid=9, invalid=58, unsupported=6))
        require(counts == expected, (role, complete, counts))
        result["closed" if complete else "original"] = dict(counts=counts, records=records)
        print(role, "closed" if complete else "original", counts, flush=True)
    require(replay.ledgers(db, cases) == facts, ("unexpected catalog change", role))
    return result


def closed(db, replay, cases):
    env = replay.ledgers(db, cases)[OBJECT]
    env["operatorObjectState"]["schemas"] = replay.authority(db)["schemas"]
    return env


def boundaries(args, path, replay, db, cases, prior):
    # The same names are now present but inaccessible. A grant changes the
    # result again. Only the added schema inventory identifies denied USAGE.
    subset = [row for row, r in zip(cases, prior, strict=True)
              if r["status"] == "unsupported" and ("no_such_schema." in row[0] or "testns." in row[0])]
    require(len(subset) == 6, "namespace cohort")
    db.execute("RESET ROLE")
    db.execute("CREATE SCHEMA no_such_schema")
    db.execute("CREATE SCHEMA testns")
    db.execute("SET ROLE operator_user")
    results = {}
    for grant in (False, True):
        if grant:
            db.execute("RESET ROLE")
            db.execute("GRANT USAGE ON SCHEMA no_such_schema, testns TO operator_user")
            db.execute("SET ROLE operator_user")
        env = closed(db, replay, cases)
        if not grant:
            partial = replay.ledgers(db, cases)[OBJECT]
            for q, _, _, doc in outputs(args, path, subset, partial):
                deferred(doc, q)
        states = {}
        for q, form, kind, doc in outputs(args, path, subset, env):
            state = ("42883" if "testns." in q else "00000") if grant else "42501"
            require(replay.native(db, q) == replay.native(db, form) == state, ("schema USAGE", grant, q))
            decided(doc, q, state, kind, env["operatorObjectState"])
            states[q] = state
        results["granted" if grant else "denied"] = states
    return results


def observe(db, replay, cases, query):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(query, prepare=True)
            return "00000", closed(db, replay, cases)["operatorObjectState"]
    except psycopg.Error as err:
        return err.sqlstate, None


def controls(args, path, db, replay, cases, extras):
    db.execute("RESET ROLE")
    db.execute("CREATE SCHEMA hidden")
    db.execute("GRANT CREATE ON SCHEMA public TO operator_user")
    db.execute("SET ROLE operator_user")
    db.execute("CREATE OPERATOR public.##-## (RIGHTARG=int, FUNCTION=int4um)")
    db.execute("CREATE AGGREGATE public.probe(integer) (SFUNC=int4pl, STYPE=integer)")
    population = cases + extras
    env = closed(db, replay, population)
    before = env["operatorObjectState"]
    records = []
    for (sql, expected), (q, form, kind, doc) in zip(CONTROLS, outputs(args, path, extras, env), strict=True):
        left = observe(db, replay, population, q)
        require(q == sql and left == observe(db, replay, population, form) and left[0] == expected, ("live", q))
        state, after = left
        decided(doc, q, state, kind, before, after)
        for text in (q, form):
            checked_report(args.binary, path, text, doc)
        records.append(dict(sql=q, canonical=form, sqlstate=state, changed=after is not None and after != before))
    require(sum(row["changed"] for row in records) == 3 and closed(db, replay, population) == env,
            "expected two prefix operator and one aggregate deletions")
    # Closed schemas do not establish signature coverage. Contradictions in
    # the schema list must also prevent the construction of any successor.
    for key, query in [
        ("closedTypes", "DROP AGGREGATE IF EXISTS foo(no_such_type)"),
        ("closedFunctions", "DROP AGGREGATE IF EXISTS foo(int)"),
        ("closedOperators", "DROP OPERATOR IF EXISTS public.##-##(NONE,int)"),
        ("schemas", "DROP AGGREGATE IF EXISTS hidden.foo(int)"),
    ]:
        partial = deepcopy(env)
        obj = partial["operatorObjectState"]
        (obj if key in obj else obj["catalog"])[key] = []
        deferred(typed(args.binary, path, [query], partial)[0]["static"], query)
    return records


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    replay, archive = frozen()
    before = digest(args.binary)
    report = dict(parserSha256=before, postgres=160015, baseline=args.baseline, priorSha256=RECORD_HASH)
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "schema.json"
        cases, extras = reviewed(args, path, replay, archive)
        with local_cluster(args.local_bin) as db:
            db.execute("CREATE ROLE operator_user NOLOGIN")
            db.execute("GRANT USAGE ON SCHEMA public TO operator_user")
            report["bootstrap"] = replay_role(args, path, db, replay, archive, cases, "bootstrap")
            db.execute("SET ROLE operator_user")
            report["ordinary"] = replay_role(args, path, db, replay, archive, cases, "ordinary")
            require(report["bootstrap"] == report["ordinary"], "role comparison")
            if not args.baseline:
                report["schemaAccess"] = boundaries(args, path, replay, db, cases, archive["ordinary"]["records"])
                report["controls"] = controls(args, path, db, replay, cases, extras)
                print("Schema access and 26 lookup controls passed", flush=True)
    require(before == digest(args.binary), "parser changed")
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
