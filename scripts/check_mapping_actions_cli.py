#!/usr/bin/env python3
"""Check conditional USER MAPPING effects against PostgreSQL 16.15.

Only the reviewed source/canonical commands execute. All test wrappers are
local, with no handler or validator. No foreign connections are opened.
"""
import argparse
from copy import deepcopy
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct
from check_domain_production_pairs_cli import digest, typed
from check_foreign_catalog_cli import PROFILE
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import corpus
from foreign_action_checks import apply_edits, expected_edits, replay_actions

IDS = (*range(2202, 2234), *range(7892, 7913), *range(7914, 7941), *range(10331, 10368), 28912)
PAIRS = "a0f3433c3e8a98ea7845121ce139868229b81ad7934f3e0e4b2bd3786c7ab72e"
TREES = "968b285c4271cf8e5ced18e8e80ee68a85449076b18760c97909a04cb2ecb5ee"
PRIOR = "d6a4b368b0217b62490ad9738c2528cee6c4bdb5c5291ffda4ab1de8f94601c1"
NATIVE = "d1d30843587bf29f697801f5aa0a180b645e04746aabd40b94d15b5cd2b8098d"
CONTROL_PAIRS = "3663c0fce7a3becc09525d1c7116809db7cc6b9f928144240495ccd86baac453"
CONTROLS = [
    "CREATE USER MAPPING FOR CURRENT_USER SERVER probe OPTIONS (opt 'first', x 'second')",
    "CREATE USER MAPPING IF NOT EXISTS FOR PUBLIC SERVER probe OPTIONS (opt 'a', opt 'b')",
    "ALTER USER MAPPING FOR CURRENT_USER SERVER probe OPTIONS (DROP opt, ADD opt 'z', SET opt 'new')",
    "DROP USER MAPPING IF EXISTS FOR PUBLIC SERVER probe",
    "DROP USER MAPPING IF EXISTS FOR SESSION_USER SERVER probe",
    "DROP USER MAPPING IF EXISTS FOR missing_role SERVER probe",
    "DROP USER MAPPING IF EXISTS FOR CURRENT_ROLE SERVER probe",
    "ALTER USER MAPPING FOR PUBLIC SERVER probe OPTIONS (DROP absent)",
    "CREATE USER MAPPING FOR PUBLIC SERVER probe OPTIONS (v 'text')",
    "CREATE USER MAPPING FOR CURRENT_USER SERVER probe OPTIONS (k 'one',k 'two')",
    'CREATE USER MAPPING FOR "public" SERVER probe',
    """CREATE USER MAPPING FOR CURRENT_USER SERVER probe OPTIONS ("a=b" 'x')""",
]


def changed():
    texts = corpus()
    return {texts[i]: ("valid", None) for i in IDS}


def expected(tree):
    (kind, args), = tree["foreignDDL"]["command"].items()
    role = args["role"]
    if isinstance(role, dict):
        target = dict(name=role["named"]["name"])
    else:
        target = {"publicRole": "PUBLIC", "currentUser": "CURRENT_USER",
                  "currentRole": "CURRENT_USER", "sessionUser": "SESSION_USER"}[role]
    insert = kind == "mappingCreate"
    guarded = args.get("ifExists", False) or args.get("ifNotExists", False)
    missing = "skip" if args.get("ifExists", False) else "42704"
    found = ("skip" if guarded else "42710") if insert else ("update" if kind == "mappingAlter" else "remove")
    edits = expected_edits(args)
    return dict(operation="insert" if insert else found, role=target, server=args["server"],
                authorizedBy=["superuser", "server-owner", "self-with-usage"],
                missingRoleOrServer=missing, permissionBeforeMapping=insert, denied="42501",
                missingMapping="insert" if insert else missing, existingMapping=found, edits=edits)


def check_action(row, tree):
    plan = row["staticContract"]
    effect = expected(tree)
    guarded = "skip" in (effect["missingRoleOrServer"], effect["existingMapping"])
    require(row["profile"] == PROFILE and row["status"] == plan["status"] == "valid"
            and row["evidence"] == "declarative-derivation" and row["typePrecision"] == "exact"
            and row["outputColumns"] == row["outputCollations"] == []
            and not {"diagnostic", "catalogUnchanged", "outputCatalog", "outputForeignState"} & row.keys()
            and plan["kind"] == "foreign-prerequisites" and plan["stage"] == "catalog-check"
            and plan["resolution"] == "conditional-user-mapping" and plan["effect"] == effect
            and plan["conditions"] == row["externalConditions"] and "validator" in plan["conditions"][1]
            and plan["name"] == effect["server"] and plan["guarded"] == guarded and not plan["namedFunctions"]
            and plan["options"] == [v["key"] for v in effect["edits"]]
            and plan["action"] == {"insert": "create", "update": "alter", "remove": "drop"}[effect["operation"]] + "-mapping"
            and plan["obligations"] == [dict(field="foreignState", type="ForeignContract.State")], row)
    return plan["effect"]


def review(args, path):
    texts = corpus()
    rows = [(i, texts[i]) for i in IDS] + list(enumerate(CONTROLS, 40000))
    docs = typed(args.binary, path, [q for i, q in rows], dict(tables=[]))
    pairs = [(i, q, r["canonical"]) for (i, q), r in zip(rows, docs, strict=True)]
    n = len(IDS)
    require(n == 118 and digest(pairs[:n]) == PAIRS and digest([doc["ast"] for doc in docs[:n]]) == TREES
            and digest([(q, c) for i, q, c in pairs[n:]]) == CONTROL_PAIRS, "unreviewed mapping DDL")
    if args.baseline:
        require(digest([doc["static"] for doc in docs[:n]]) == PRIOR, "changed prior mapping reports")
    other = typed(args.binary, path, [c for i, q, c in pairs], dict(tables=[], rawModeVariables=[]))
    records = []
    for (i, sql, form), left, right in zip(pairs, docs, other, strict=True):
        require(all(left[k] == right[k] for k in ("ast", "canonical", "static")), ("mapping round trip", i))
        row, tree = left["static"], left["ast"]
        if i == 40009:
            require(row["status"] == "invalid" and code(row) == "foreign.conflict", row)
            continue
        if i == 40011 or args.baseline:
            if not args.baseline:
                from check_initial_control_principals_cli import earlier_foreign
                row = earlier_foreign(row, "foreign-dependency", "42704")
            require(row["status"] == "unsupported" and code(row) == "foreign.catalog"
                    and "effect" not in row["staticContract"], (sql, row))
            if i == 40011:
                continue
            effect = expected(tree)
        else:
            effect = check_action(row, tree)
        records.append(dict(index=i, sql=sql, canonical=form, effect=effect,
                            command=next(iter(tree["foreignDDL"]["command"].values()))))
    path.write_text('{"tables":[]}')
    direct(args.binary, path, pairs, [doc["static"] for doc in docs])
    return records[:n], records[n:]


def bound(role, state):
    if isinstance(role, dict):
        return role["name"]
    return {"PUBLIC": None, "CURRENT_USER": state["actor"], "SESSION_USER": state["sessionUser"]}[role]


def evaluate(record, before):
    """Apply only the emitted patch, reading literal values from their typed slots."""
    effect = record["effect"]
    role = bound(effect["role"], before)
    name = effect["server"]
    server = next((s for s in before["servers"] if s["name"] == name), None)
    if not server or (role is not None and role not in before["roles"]):
        return ("00000", before) if effect["missingRoleOrServer"] == "skip" else (effect["missingRoleOrServer"], None)
    after = deepcopy(before)
    rows = after["mappings"]
    row = next((r for r in rows if r["role"] == role and r["server"] == name), None)
    if effect["permissionBeforeMapping"] or row is not None:
        if not (before["superuser"] or server["owner"] == before["actor"]
                or (server["usage"] and before["actor"] == role)):
            return effect["denied"], None
    action = effect["existingMapping"] if row else effect["missingMapping"]
    if action == "skip":
        return "00000", before
    if action in {"42710", "42704"}:
        return action, None
    if action == "remove":
        rows.remove(row)
        return "00000", after
    if action == "insert":
        row = dict(role=role, server=name, options=[])
        rows.append(row)
    return apply_edits(record, row, after)


def boundaries(args, path, db):
    from check_foreign_production_pairs_cli import foreign
    for extra in (dict(rawModeVariables=["x"]), dict(routineRegistry=dict(searchPath=["public"], definitions=[]))):
        item, = typed(args.binary, path, CONTROLS[:1], dict(tables=[], **extra))
        row = item["static"]
        require(row["status"] == "unsupported" and code(row) == "foreign.catalog"
                and "effect" not in row.get("staticContract", {}), row)
    # This synthetic snapshot has a validator. Do not call it. A guarded
    # skip bypasses validation, but editing the existing mapping needs it.
    catalog = foreign(db)
    wrapper, = catalog["wrappers"]
    wrapper["validator"] = ["pg_catalog", "postgresql_fdw_validator"]
    skip, update = [r["static"] for r in typed(args.binary, path, CONTROLS[1:3],
                                               dict(tables=[], foreignState=catalog))]
    require(skip["status"] == "valid" and skip["catalogUnchanged"] and skip["outputForeignState"] == catalog, skip)
    require(update["status"] == "unsupported" and code(update) == "foreign.validator"
            and "outputForeignState" not in update, update)


def replay(args, path, db, records, label):
    return replay_actions(args, path, db, records, label, evaluate)


def exercise(args, path, db, records, controls):
    from psycopg import sql
    role = sql.Identifier
    stages = {"empty": replay(args, path, db, records, "empty")}
    db.execute("CREATE FOREIGN DATA WRAPPER inert")
    names = {r["effect"]["server"] for r in records}
    for name in sorted(names):
        db.execute(sql.SQL("CREATE SERVER {} FOREIGN DATA WRAPPER inert").format(role(name)))
    keys = {(r["effect"]["server"], bound(r["effect"]["role"], dict(actor="sqlean_test", sessionUser="sqlean_test")))
            for r in records}
    for name in sorted({n for _, n in keys if n and n != "sqlean_test"}):
        db.execute(sql.SQL("CREATE ROLE {} NOLOGIN").format(role(name)))
    stages["servers"] = replay(args, path, db, records, "servers")
    keyed = """ OPTIONS (username 'u', password 'p', password_required 'false', "user" 'value', keep 'x')"""
    for label, options in [("mapped", ""), ("keys", keyed)]:
        with db.transaction(force_rollback=True):
            for server, user in sorted(keys, key=str):
                db.execute(sql.SQL("CREATE USER MAPPING FOR {} SERVER {}" + options).format(
                    role(user) if user else sql.SQL("PUBLIC"), role(server)))
            stages[label] = replay(args, path, db, records, label)
    require(all("00000" in r["native"].values() for r in records), "missing success for a mapping")
    db.execute("CREATE SERVER probe FOREIGN DATA WRAPPER inert")
    db.execute("CREATE ROLE limited NOLOGIN")
    replay(args, path, db, controls, "owner")
    db.execute("CREATE USER MAPPING FOR PUBLIC SERVER probe OPTIONS (opt 'public')")
    db.execute("CREATE USER MAPPING FOR CURRENT_USER SERVER probe OPTIONS (opt 'super')")
    db.execute("CREATE USER MAPPING FOR limited SERVER probe OPTIONS (opt 'one', keep 'y')")
    replay(args, path, db, controls, "occupied")
    boundaries(args, path, db)
    for label in ("denied", "usage"):
        if label == "usage":
            db.execute("GRANT USAGE ON FOREIGN SERVER probe TO limited")
        with db.transaction(force_rollback=True):
            db.execute("SET LOCAL ROLE limited")
            replay(args, path, db, controls, label)
    return stages


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    sha = hashlib.sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as temp:
        path = Path(temp) / "snapshot.json"
        records, controls = review(args, path)
        with local_cluster(args.local_bin) as db, db.transaction(force_rollback=True):
            require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
            stages = exercise(args, path, db, records, controls)
    require(sha == hashlib.sha256(args.binary.read_bytes()).hexdigest(), "binary drift")
    outcomes = [(r["index"], r["native"]) for r in records + controls]
    require(hashlib.sha256(json.dumps(outcomes, separators=(",", ":"), sort_keys=True).encode()).hexdigest()
            == NATIVE, "mapping SQLSTATE drift")
    report = dict(parserSha256=sha, postgres=160015, baseline=args.baseline, pairSha256=PAIRS,
                  treeSha256=TREES, nativeSha256=NATIVE, stages=stages, records=records, controls=controls)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("118 user mappings, PostgreSQL 16.15 source and canonical outcomes", stages)


if __name__ == "__main__":
    main()
