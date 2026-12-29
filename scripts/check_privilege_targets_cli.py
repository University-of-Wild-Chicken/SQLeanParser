#!/usr/bin/env python3
"""Compare missing GRANT and REVOKE targets on a disposable PostgreSQL 16.15 cluster."""
import argparse
from collections import Counter
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_production_pairs_cli import probes
from check_vendored_postgresql_cli import collect

EMPTY = {"tables": []}
MISSING = "acl.missing_relation"
COMMAND = re.compile(r"^\s*(?:GRANT|REVOKE)\b", re.I)

# The first index maps 536 upstream slices to the 318 ordinary object
# privilege commands, excluding raw errors, role grants and extended ACLs.
OBJECTS = [
    (0, 0), (2, 2), (10, 47), (63, 63), (66, 79), (103, 134), (139, 194), (196, 196),
    (199, 205), (218, 229), (231, 261), (264, 266), (268, 282), (349, 350), (353, 354),
    (374, 386), (406, 406), (408, 409), (412, 419), (431, 431), (435, 448), (457, 482), (499, 535),
]
RELATIONS = [
    (0, 0), (12, 12), (14, 39), (51, 61), (63, 82), (85, 117), (119, 174), (210, 213),
    (217, 217), (220, 223), (225, 228), (230, 231), (238, 261), (281, 281), (283, 317),
]
GENERATED = [(0, 8), (19, 27), (38, 47), (58, 67), (78, 86)]
# Freeze both SQL spellings before dispatch, the prior reports, the
# unchanged reports, the inferred target paths and each native SQLSTATE.
UPSTREAM_PINS = (
    "96d7078448f71d5468cf3442c6a39d76c00af1055850847da0acbe0b9ff0f203",
    "bced89d39335be61e8e1d9dd2c18ad91dd9f904cb6ecebfa97372afdac4bdeb1",
    "047ce073784cf9c2c8e2c918f1b34b573c8530a5741d27a3e32a3e8c126996d8",
    "16333007a7fb88ad47b9261d26a9aa285413f59309733f2533c8a1c819e9c6e6",
    "d8b276041333aa58fd20000a9120601062fb7fc11ecfb3a59104c02d86a692e8",
)
PAIR_PINS = (
    "a236dd542fe1d38ff8395da5119952f97e91de18eb56aa8f7053bdae2e603bb7",
    "fe40590ef6ce21e57ad44b926998e1fe618892fbd8ecc5c87448f3f2e6fc479b",
    "4f3b820c8d7cb9915072c7f61a1201e63518f8119c89d49cde25b674054a839c",
    "ad415975e3b8e1a64c32a0b1ae14d2248175108574e85f200f84747de796c2c9",
    "eb13c619e6e0793a9599a822300324e2ff3a3e4b5a99ad2d5b685b5537545f99",
)


def indices(spans):
    return [i for a, b in spans for i in range(a, b + 1)]


def corpus():
    commit, _, texts, _ = collect()
    all_commands = sorted(q for q in texts if COMMAND.match(q))
    require(commit == COMMIT and len(all_commands) == 536 and
            digest(all_commands) == "219d3feb822f5179626af42e7c3d2022d6a19fbff21752376d080ecc86312d2f",
            "changed upstream grant and revoke slices")
    commands = [all_commands[i] for i in indices(OBJECTS)]
    require(len(commands) == 318 and
            digest(commands) == "4d150e1d64124892c2fdd7f13a86ab8d4cd7fa5887a8ebcd1a01ad02f30472e9",
            "changed object privilege statements")
    return commands


def changed():
    commands = corpus()
    return {commands[i]: ("invalid", MISSING) for i in indices(RELATIONS)}


def observe(db, sql):
    import psycopg
    require(COMMAND.match(sql) and ";" not in sql.strip().removesuffix(";"), ("unexpected ACL command", sql))
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql, prepare=True)
    except psycopg.Error as exc:
        return exc.sqlstate
    return "00000"


def missing(row, name):
    proof = row["staticContract"]
    target = proof["target"]
    require(row["status"] == proof["status"] == "invalid" and
            row["refutation"] == "closed-privilege-target" and row["evidence"] == "none" and
            code(row) == proof["obstruction"] == MISSING and proof["resolution"] == "closed-relations" and
            proof["kind"] == "object-privilege-prerequisites" and proof["stage"] == "catalog-check" and
            proof["obligations"] == [] and row["externalConditions"] == proof["conditions"] and
            proof["conditions"] and target["catalog"] == "pg_class" and target["kind"] in ("TABLE", "SEQUENCE") and
            proof["missingRelation"] == name and name in target["paths"] and
            not any(k.startswith("output") for k in row) and "objectAclAction" not in row, row)


def pending(row):
    proof = row["staticContract"]
    require(row["status"] == proof["status"] == "unsupported" and code(row) == "acl.state" and
            proof["kind"] == "object-privilege-prerequisites" and proof["resolution"] == "registration" and
            proof["obligations"] == [{"field": "privilegeState", "type": "PrivilegeContract.State"}] and
            "missingRelation" not in proof and "refutation" not in row, row)


def replay(args, path, db, generated):
    if generated:
        from check_object_privilege_pairs_cli import RANGES
        grammar = probes()
        queries = [grammar[i]["sql"] for i in indices(RANGES)]
        require(len(queries) == 87 and
                digest(queries) == "92c66810b2523d2a5cec54f16839de10caf24110e5f1ffc49d92603ca35eaaa8",
                "changed generated grant and revoke commands")
        pins, resolved = PAIR_PINS, set(indices(GENERATED))
    else:
        queries, pins, resolved = corpus(), UPSTREAM_PINS, set(indices(RELATIONS))
    rendered, rows = paired(args.binary, path, EMPTY, queries)
    pairs = [(i, sql, rendered[i]) for i, sql in enumerate(queries)]
    require(digest(pairs) == pins[0], "unreviewed commands or rendering")
    if args.baseline:
        require(digest(rows) == pins[1], "unexpected prior ACL results")
    from check_direct_acl_actions_cli import IDS, check_action
    effects = set() if args.baseline or generated else set(IDS)
    unchanged = "c44ea40bb26178f13693c6e70373df426d0239903c238352a09ac18ab08912c6" if effects else pins[2]
    from check_privilege_lookup_cli import previous, restore
    lookups = set() if args.baseline else set(range(len(rows))) - resolved - effects
    require(len(lookups) == (0 if args.baseline else 40 if generated else 29), len(lookups))
    require(not effects & resolved and
            digest([(i, previous(r) if i in lookups else r) for i, r in enumerate(rows)
                    if i not in resolved | effects]) == unchanged,
            "previous registration obligations changed")
    targets, states = [], []
    for i, sql, canonical in pairs:
        row = rows[i]
        if i in resolved:
            target = row["staticContract"]["target"]["paths"][0]
            targets.append((i, target))
            if not args.baseline:
                missing(row, target)
        if i in effects:
            check_action(row)
        elif args.baseline:
            pending(row)
        state = observe(db, sql)
        if i in lookups:
            pending(restore(row, state))
        require(state == observe(db, canonical), ("native ACL drift", i, sql))
        states.append((i, state))
    require(digest(targets) == pins[3] and digest(states) == pins[4], "changed required names or native errors")
    errors = Counter(state for i, state in states if i in resolved)
    require(errors == ({"42P01": 47} if generated else {"42P01": 219, "3F000": 3, "42704": 1}), errors)
    direct(args.binary, path, pairs, rows)
    require((rendered, rows) == paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), queries),
            "empty variable list changed privilege requirements")
    return errors


def controls(args, path, db):
    def table(name):
        return dict(tables=[dict(name=name, columns=[dict(name="i", type="int")])])

    def case(env, sql, target=None, state=None):
        (canonical,), (row,) = paired(args.binary, path, env, [sql])
        direct(args.binary, path, [(0, sql, canonical)], [row])
        if target and not args.baseline:
            missing(row, target)
        elif not args.baseline and env == EMPTY and "targetAnalysis" in row:
            evidence = row["targetAnalysis"]
            require(evidence["phase"] == "required" and evidence["sqlstate"] == state
                    and row["status"] == "invalid" and code(row) == "postgresql." + state
                    and row["externalConditions"], (sql, row))
            _, (prior,) = paired(args.binary, path, dict(EMPTY, rawModeVariables=["other"]), [sql])
            pending(dict(prior, staticContract=row["staticContract"]))
            require(prior["diagnostic"] == row["priorDiagnostic"]
                    and "targetAnalysis" not in prior, (sql, prior, row))
        elif not args.baseline and env == EMPTY and state and sql in (
            "GRANT ALL ON ALL TABLES IN SCHEMA public TO PUBLIC",
            "REVOKE ALL ON ALL SEQUENCES IN SCHEMA public FROM PUBLIC",
            "GRANT SELECT ON pg_proc TO CURRENT_USER", "GRANT USAGE ON TYPE t TO PUBLIC",
            "GRANT SELECT ON pg_catalog.t TO PUBLIC",
        ):
            from check_privilege_lookup_cli import restore
            pending(restore(row, state))
        else:
            pending(row)
        if state:
            require(observe(db, sql) == observe(db, canonical) == state, (sql, state, observe(db, sql)))

    case(EMPTY, "GRANT ALL ON ALL TABLES IN SCHEMA public TO PUBLIC", state="00000")
    case(EMPTY, "REVOKE ALL ON ALL SEQUENCES IN SCHEMA public FROM PUBLIC", state="00000")
    case(EMPTY, "GRANT SELECT ON missing TO gone GRANTED BY absent", ["missing"], "42704")
    case(EMPTY, "REVOKE SELECT(i) ON app.t FROM CURRENT_USER", ["app", "t"], "3F000")
    case(EMPTY, 'GRANT ALL ON "Mixed Case" TO PUBLIC', ["Mixed Case"], "42P01")
    case(EMPTY, "GRANT SELECT ON postgres.public.t TO PUBLIC", state="42P01")
    case(EMPTY, "GRANT SELECT ON pg_proc TO CURRENT_USER", state="00000")
    case(EMPTY, "GRANT SELECT ON pg_temp.t TO PUBLIC", state="3F000")
    case(EMPTY, "GRANT SELECT ON information_schema.t TO PUBLIC", state="42P01")
    case(EMPTY, "GRANT SELECT ON pg_catalog.t TO PUBLIC", state="42P01")
    case(EMPTY, "GRANT USAGE ON TYPE t TO PUBLIC", state="42704")
    with db.transaction(force_rollback=True):
        db.execute("CREATE SCHEMA private")
        db.execute("CREATE ROLE limited")
        db.execute("SET LOCAL ROLE limited")
        case(EMPTY, "GRANT SELECT ON private.t TO PUBLIC", ["private", "t"], "42501")
    db.execute("CREATE TABLE t(i int)")
    case(table("t"), "GRANT SELECT(i) ON t TO PUBLIC", state="00000")
    case(table("t"), "GRANT SELECT ON t,absent,t TO PUBLIC", ["absent"], "42P01")
    case(table("t"), "REVOKE ALL ON t,public.absent FROM CURRENT_USER", ["public", "absent"], "42P01")
    case(table("t"), "GRANT ALL ON app.t TO PUBLIC", state="3F000")
    case(table("t"), "GRANT USAGE ON SEQUENCE t TO PUBLIC", state="42809")
    case(table("t"), "GRANT ALL ON pg_proc,u TO PUBLIC", ["u"], "42P01")
    for fields in [dict(primaryKey=["i"]), dict(namedKeys={"u": ["i"]})]:
        env = table("t")
        env["tables"][0].update(fields)
        case(env, "GRANT SELECT ON u TO PUBLIC")
    with db.transaction(force_rollback=True):
        db.execute("CREATE SEQUENCE s")
        # The TABLE spelling accepts a sequence, including its USAGE privilege.
        for kind in ("TABLE", "SEQUENCE"):
            case(table("s"), f"GRANT USAGE ON {kind} s TO PUBLIC", state="00000")
        case(table("s"), "REVOKE ALL ON SEQUENCE s,u FROM PUBLIC", ["u"], "42P01")
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP TABLE pg_description(i int)")
        case(table("pg_description"), "GRANT UPDATE(i) ON pg_description TO PUBLIC", state="00000")
    long = "x" * 63
    db.execute("CREATE TABLE " + long + "(i int)")
    case(table(long), "GRANT ALL ON " + long + "abc TO PUBLIC", state="00000")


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
    print("PostgreSQL 16.15 object privileges", "baseline" if args.baseline else "refuted",
          "upstream", dict(upstream), "generated", dict(generated))


if __name__ == "__main__":
    main()
