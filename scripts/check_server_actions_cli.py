#!/usr/bin/env python3
"""Compare conditional CREATE and ALTER SERVER effects to PostgreSQL 16.15.

The replay uses isolated, inert wrappers without handlers or validators.
Only reviewed DDL pairs are executed. No foreign connections are opened.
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

IDS = (*range(806, 846), 850, 851, 853, 854, 856, 858, 860, 861, 862, 865, 866,
       *range(868, 872), *range(4968, 5010), *range(25343, 25349), 27189, 27190)
PAIRS = "c803cd1dafa13f78ba75fb21d4f08b2469978253e13ea914ef094d2a02f57add"
TREES = "7ff8716c95a767c4dd94131b4af0fb2f40f05f5ae469a6f6532c7944177984cb"
PRIOR = "78cefc1d0a4683b36ea1a973ece325b27e4c7251c7e8edfb725fc04ff7ec891f"
CONTROL_PAIRS = "edb7afaf0be61905914bb67d043cfec0be65647051bdb3b0ce55246c13a52637"
NATIVE = "c3e4fe9d6f52f0e3ef07e711442c280d78296e69523111e642a302a5abde404e"
CONTROLS = [
    "CREATE SERVER probe TYPE 'kind' VERSION '1.0' FOREIGN DATA WRAPPER inert OPTIONS (mode 'a=b')",
    "CREATE SERVER IF NOT EXISTS probe FOREIGN DATA WRAPPER absent",
    "CREATE SERVER IF NOT EXISTS probe FOREIGN DATA WRAPPER inert OPTIONS (k 'x', k 'y')",
    "CREATE SERVER probe FOREIGN DATA WRAPPER absent",
    "ALTER SERVER probe VERSION NULL",
    "ALTER SERVER probe VERSION ''",
    "ALTER SERVER probe OPTIONS (SET mode 'new')",
    "ALTER SERVER probe VERSION NULL OPTIONS (DROP mode, ADD mode 'new', SET mode 'last')",
    "ALTER SERVER probe OPTIONS (ADD keep 'duplicate')",
    "ALTER SERVER probe VERSION '2.0' OPTIONS (DROP absent)",
    "CREATE SERVER fresh FOREIGN DATA WRAPPER inert",
    "CREATE SERVER fresh FOREIGN DATA WRAPPER inert OPTIONS (x 'a', y 'b')",
    "ALTER SERVER probe OPTIONS (DROP mode, SET mode 'bad')",
    """CREATE SERVER probe FOREIGN DATA WRAPPER inert OPTIONS ("a=b" 'x')""",
]


def changed():
    texts = corpus()
    return {texts[i]: ("valid", None) for i in IDS}


def expected(tree, canonical):
    (kind, cmd), = tree["foreignDDL"]["command"].items()
    edits = expected_edits(cmd)
    effect = dict(server=cmd["name"], version=cmd["version"], edits=edits, denied="42501", missingWrapper="42704")
    if kind == "serverCreate":
        effect.update(operation="insert", wrapper=cmd["wrapper"], owner="current-user", kind=cmd["kind"],
                      authorizedBy=["superuser", "wrapper-usage"], missingServer="insert",
                      existingServer="skip" if cmd["ifNotExists"] else "42710", checkValidator=True)
    else:
        require(kind == "serverAlter", kind)
        # The AST's nested option has two different null cases in JSON.
        # Check the distinction against the pinned canonical prefix.
        prefix = 'ALTER SERVER "' + cmd["name"].replace('"', '""') + '" VERSION '
        effect.update(operation="update", replaceVersion=canonical.startswith(prefix),
                      authorizedBy=["superuser", "server-owner"], existingServer="update",
                      missingServer="42704", checkValidator=bool(edits))
    return effect


def check_action(row, tree, canonical):
    plan = row["staticContract"]
    effect = expected(tree, canonical)
    require(row["profile"] == PROFILE and row["status"] == plan["status"] == "valid"
            and row["evidence"] == "declarative-derivation" and row["typePrecision"] == "exact"
            and row["outputColumns"] == row["outputCollations"] == []
            and not {"diagnostic", "catalogUnchanged", "outputCatalog", "outputForeignState"} & row.keys()
            and plan["kind"] == "foreign-prerequisites" and plan["stage"] == "catalog-check"
            and plan["resolution"] == "conditional-foreign-server" and plan["effect"] == effect
            and plan["conditions"] == row["externalConditions"] and "validator" in plan["conditions"][1]
            and plan["name"] == effect["server"] and plan["guarded"] == (effect["existingServer"] == "skip")
            and not plan["namedFunctions"] and plan["options"] == [v["key"] for v in effect["edits"]]
            and plan["action"] == ("create-server" if effect["operation"] == "insert" else "alter-server")
            and plan["obligations"] == [dict(field="foreignState", type="ForeignContract.State")], row)
    return plan["effect"]


def review(args, path):
    texts = corpus()
    rows = [(i, texts[i]) for i in IDS] + list(enumerate(CONTROLS, 40000))
    docs = typed(args.binary, path, [q for i, q in rows], dict(tables=[]))
    pairs = [(i, q, r["canonical"]) for (i, q), r in zip(rows, docs, strict=True)]
    n = len(IDS)
    require(n == 105 and digest(pairs[:n]) == PAIRS and digest([doc["ast"] for doc in docs[:n]]) == TREES
            and digest(pairs[n:]) == CONTROL_PAIRS, "unreviewed server DDL")
    if args.baseline:
        require(digest([doc["static"] for doc in docs[:n]]) == PRIOR, "changed prior server reports")
    other = typed(args.binary, path, [c for i, q, c in pairs], dict(tables=[], rawModeVariables=[]))
    records = []
    for (i, sql, form), left, right in zip(pairs, docs, other, strict=True):
        require(all(left[k] == right[k] for k in ("ast", "canonical", "static")), ("server round trip", i))
        row, tree = left["static"], left["ast"]
        if i == 40012:
            require(row["status"] == "invalid" and code(row) == "foreign.conflict", row)
            continue
        if i == 40013 or args.baseline:
            if not args.baseline:
                from check_initial_control_principals_cli import earlier_foreign
                row = earlier_foreign(row, "foreign-dependency", "42704")
            require(row["status"] == "unsupported" and code(row) == "foreign.catalog"
                    and "effect" not in row["staticContract"], (sql, row))
            if i == 40013:
                continue
            effect = expected(tree, form)
        else:
            effect = check_action(row, tree, form)
        records.append(dict(index=i, sql=sql, canonical=form, effect=effect,
                            command=next(iter(tree["foreignDDL"]["command"].values()))))
    path.write_text('{"tables":[]}')
    direct(args.binary, path, pairs, [doc["static"] for doc in docs])
    return records[:n], records[n:]


def evaluate(record, before):
    """Interpret the emitted patch using only its typed literal indices."""
    effect = record["effect"]
    after = deepcopy(before)
    existing = next((s for s in after["servers"] if s["name"] == effect["server"]), None)
    operation = effect["existingServer"] if existing else effect["missingServer"]
    if operation == "skip":
        return "00000", before
    if operation in ("42704", "42710"):
        return operation, None
    name = existing["wrapper"] if existing else effect["wrapper"]
    wrapper = next((w for w in before["wrappers"] if w["name"] == name), None)
    if not wrapper:
        return effect["missingWrapper"], None
    if not (before["superuser"] or (existing["owner"] == before["actor"] if existing else wrapper["usage"])):
        return effect["denied"], None
    if operation == "insert":
        existing = dict(name=effect["server"], owner=before["actor"], wrapper=name, kind=effect["kind"],
                        version=effect["version"], options=[], usage=True)
        after["servers"].append(existing)
    elif effect["replaceVersion"]:
        existing["version"] = effect["version"]
    code, result = apply_edits(record, existing, after)
    if code == "00000" and effect["checkValidator"] and wrapper["validator"] is not None:
        return "foreign.validator", None
    return code, result


def boundaries(args, path, db, controls):
    from check_foreign_production_pairs_cli import foreign
    for extra in (dict(rawModeVariables=["x"]), dict(routineRegistry=dict(searchPath=["public"], definitions=[]))):
        item, = typed(args.binary, path, CONTROLS[:1], dict(tables=[], **extra))
        row = item["static"]
        require(row["status"] == "unsupported" and code(row) == "foreign.catalog"
                and "effect" not in row.get("staticContract", {}), row)
    # A synthetic validator is never executed. Skips and version-only
    # paths bypass it. Key conflicts fail before validation.
    catalog = foreign(db)
    wrapper = next(w for w in catalog["wrappers"] if w["name"] == "inert")
    wrapper["validator"] = ["pg_catalog", "postgresql_fdw_validator"]
    cases = [(2, "00000"), (4, "00000"), (6, "foreign.validator"), (10, "foreign.validator"),
             (8, "42710"), (9, "42704")]
    for spelling in ("sql", "canonical"):
        queries = [controls[i][spelling] for i, state in cases]
        docs = typed(args.binary, path, queries, dict(tables=[], foreignState=catalog))
        for (i, state), doc in zip(cases, docs, strict=True):
            row = doc["static"]
            predicted, after = evaluate(controls[i], catalog)
            require(predicted == state, (i, predicted))
            if state == "00000":
                require(row["status"] == "valid" and row["outputForeignState"] == after
                        and row.get("catalogUnchanged", False) == (i == 2), row)
            else:
                diagnosis = ("unsupported", state) if state == "foreign.validator" else ("invalid", "postgresql." + state)
                require((row["status"], code(row)) == diagnosis and "outputForeignState" not in row, row)


def revoked_owner(args, path, db, control):
    from check_foreign_production_pairs_cli import foreign, observe
    with db.transaction(force_rollback=True):
        db.execute("CREATE ROLE former_admin SUPERUSER NOLOGIN")
        db.execute("ALTER FOREIGN DATA WRAPPER inert OWNER TO former_admin")
        db.execute("REVOKE USAGE ON FOREIGN DATA WRAPPER inert FROM former_admin")
        db.execute("ALTER ROLE former_admin NOSUPERUSER")
        db.execute("SET LOCAL ROLE former_admin")
        state = foreign(db)
        wrapper = next(w for w in state["wrappers"] if w["name"] == "inert")
        require(wrapper["owner"] == state["actor"] and not wrapper["usage"] and not state["superuser"], wrapper)
        forms = [control["sql"], control["canonical"]]
        for text, doc in zip(forms, typed(args.binary, path, forms, dict(tables=[], foreignState=state)), strict=True):
            result = doc["static"]
            require(observe(db, text) == evaluate(control, state) == ("42501", None), text)
            if args.baseline:
                require(result["status"] == "valid", result)
            else:
                require(result["status"] == "invalid" and code(result) == "postgresql.42501"
                        and "outputForeignState" not in result, result)
        control["native"]["revokedOwner"] = "42501"


def exercise(args, path, db, records, controls):
    from psycopg import sql

    def replay(rows, label):
        return replay_actions(args, path, db, rows, label, evaluate)

    stages = {"empty": replay(records, "empty")}
    wrappers = {row["effect"]["wrapper"] for row in records if row["effect"]["operation"] == "insert"}
    for name in sorted(wrappers | {"inert"}):
        db.execute(sql.SQL("CREATE FOREIGN DATA WRAPPER {}").format(sql.Identifier(name)))
    stages["wrappers"] = replay(records, "wrappers")
    names = {row["effect"]["server"] for row in records}
    keys = {name: set() for name in names}
    for row in records:
        if row["effect"]["operation"] == "update":
            for edit in row["effect"]["edits"]:
                if edit["requiresPresent"]:
                    keys[row["effect"]["server"]].add(edit["key"])
    for label in ("servers", "keys"):
        with db.transaction(force_rollback=True):
            for name in sorted(names):
                options = ["keep"] + (sorted(keys[name]) if label == "keys" else [])
                entries = sql.SQL(", ").join(sql.SQL("{} 'old'").format(sql.Identifier(k)) for k in options)
                db.execute(sql.SQL("CREATE SERVER {} TYPE 'test' VERSION '1' FOREIGN DATA WRAPPER inert "
                                   "OPTIONS ({})").format(sql.Identifier(name), entries))
            db.execute("CREATE USER MAPPING FOR PUBLIC SERVER s8 OPTIONS (mode 'x')")
            stages[label] = replay(records, label)
    require(all("00000" in r["native"].values() for r in records), "server action without a native success")
    replay(controls, "fresh")
    db.execute("CREATE SERVER probe TYPE 'old' VERSION '1' FOREIGN DATA WRAPPER inert "
               "OPTIONS (mode 'old', keep 'y')")
    db.execute("CREATE ROLE limited NOLOGIN")
    replay(controls, "occupied")
    boundaries(args, path, db, controls)
    revoked_owner(args, path, db, controls[10])
    for label in ("denied", "usage", "owner"):
        if label == "usage":
            db.execute("GRANT USAGE ON FOREIGN DATA WRAPPER inert TO limited")
        if label == "owner":
            db.execute("ALTER SERVER probe OWNER TO limited")
        with db.transaction(force_rollback=True):
            db.execute("SET LOCAL ROLE limited")
            replay(controls, label)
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
            == NATIVE, "server SQLSTATE drift")
    report = dict(parserSha256=sha, postgres=160015, baseline=args.baseline, pairSha256=PAIRS,
                  treeSha256=TREES, nativeSha256=NATIVE, stages=stages, records=records, controls=controls)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("105 foreign servers, PostgreSQL 16.15 source and canonical outcomes", stages)


if __name__ == "__main__":
    main()
