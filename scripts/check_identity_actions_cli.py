#!/usr/bin/env python3
"""Replay PostgreSQL 16.15 authorization and role changes with partial identities."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import digest
from check_assurance_cli import EXE
from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_session_setting_pairs_cli import compare, read, snapshot
from check_vendored_guc_contracts import conditional_action

AUTH = "session_authorization"
FIELDS = ("role", AUTH, "is_superuser")
SUBJECTS = ("settings_reader", "settings_member", "settings_grantee", "sqlean_test", "absent_role")
RESET_ROLE = dict(kind="restoreIdentity", sessionAuthorization=False)
RESET_BOTH = dict(kind="restoreIdentity", sessionAuthorization=True)
CLEAR = dict(kind="selectRole", name="none")


def cases():
    for scope in ("", "SESSION ", "LOCAL "):
        prefix = "SET " + scope
        for suffix, effect in [
            ("ROLE NONE", CLEAR), ("ROLE TO DEFAULT", RESET_ROLE),
            ('"role" TO DEFAULT', RESET_ROLE), ('"role" TO none, settings_member', "22023"),
            ("SESSION AUTHORIZATION DEFAULT", RESET_BOTH),
            ("session_authorization TO DEFAULT", RESET_BOTH),
            ('"SESSION_AUTHORIZATION" TO settings_grantee, missing', "22023"),
        ]:
            yield prefix + suffix, effect
        for name in SUBJECTS:
            yield prefix + "ROLE " + name, (False, name)
            yield prefix + "SESSION AUTHORIZATION " + name, (True, name)
    yield "RESET ROLE", RESET_ROLE
    yield "RESET SESSION AUTHORIZATION", RESET_BOTH
    yield 'RESET "SESSION_AUTHORIZATION"', RESET_BOTH


def projection(base, images):
    login, actor = images[AUTH], images["role"]
    if actor == "none":
        actor = login
    roles = base["roles"]
    acting = next(r for r in roles if r["name"] == actor)
    return dict(roles=[r["name"] for r in roles], currentUser=actor, sessionUser=login,
                settableRoles=acting["settable"], databaseCreate=acting["superuser"], namespaces=[])


def predict(effect, schema):
    if not isinstance(effect, tuple):
        return effect
    auth, name = effect
    if schema is None:
        return None
    if name not in schema["roles"]:
        return "22023"
    if auth or (schema["currentUser"] != schema["sessionUser"] and name != schema["sessionUser"]):
        return None
    if name not in schema["settableRoles"] and name != schema["sessionUser"]:
        return "42501"
    return dict(kind="selectRole", name=name)


def native(cluster, login, phase, setup, q, end):
    import psycopg
    notices = []
    with psycopg.connect(host=cluster.info.host, port=cluster.info.port, dbname=cluster.info.dbname,
                         user=login, autocommit=True, prepare_threshold=None) as db:
        if phase != "idle":
            db.execute("BEGIN")
        if phase == "snapshot":
            db.execute("SELECT 1")
        for step in setup:
            db.execute(step)
        db.add_notice_handler(lambda n: notices.append(n.message_primary))
        try:
            cursor = db.execute(q)
        except psycopg.Error as err:
            return [err.sqlstate]
        now = read(db)
        if phase != "idle":
            db.execute(end)
        return ["00000", [], cursor.statusmessage, notices, now, read(db), []]


def observe(cluster, login, phase, setup, q, c):
    def run(end):
        left, right = [native(cluster, login, phase, setup, text, end) for text in (q, c)]
        require(left == right, ("native rendering", login, q, c))
        return left
    commit = run("COMMIT")
    if commit[0] != "00000":
        return commit
    rollback = run("ROLLBACK") if phase != "idle" else commit
    require(commit[:5] == rollback[:5], (phase, setup, q))
    return commit + [rollback[5]]


def check(row, outcome, sql, expected):
    if expected is None:
        require(row["status"] == "unsupported", ("open identity", sql, row))
        return
    state = expected if isinstance(expected, str) else "00000"
    status = "valid" if state == "00000" else "invalid"
    require(outcome[0] == state and row["status"] == status, (sql, outcome[0], expected, row))
    plan = row["staticContract"]
    require(plan["resolution"] == "identity-action" and not plan["obligations"] and plan["status"] == status
            and (plan["scope"] == "localScope") == sql.startswith("SET LOCAL ")
            and row["externalConditions"] == plan["conditions"] and "outputSessionSettings" not in row,
            (sql, row))
    if status == "valid":
        require(row["commandTag"] == plan["operation"] == outcome[2] and plan["action"] == expected
                and row["resultRows"] == row["outputColumns"] == [], (sql, expected, row))
    else:
        require(row["diagnostic"]["code"] == "postgresql." + state and row["refutation"] == "identity-action"
                and plan["action"] == dict(kind="refuse", sqlState=state), (sql, expected, row))


def replay(args, path, texts, forms, schema):
    left, right = [typed(args.binary, path, queries, schema) for queries in (texts, forms)]
    for q, c, x, y in zip(texts, forms, left, right, strict=True):
        require(x["canonical"] == y["canonical"] == c and x["ast"] == y["ast"] and x["static"] == y["static"],
                ("typed round trip", q))
    return [x["static"] for x in left]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    texts, effects = zip(*cases(), strict=True)
    contexts = [
        ("sqlean_test", "idle", [], False),
        ("sqlean_test", "active", ["SET LOCAL SESSION AUTHORIZATION settings_reader"], False),
        ("settings_reader", "snapshot", [], False),
        ("settings_reader", "active", ["SET ROLE settings_member"], False),
        ("sqlean_test", "active", ["SET SESSION AUTHORIZATION settings_grantee"], True),
        ("sqlean_test", "snapshot", ["SET ROLE NONE", "SET LOCAL ROLE settings_member"], True),
        ("sqlean_test", "idle", ["SET SESSION AUTHORIZATION settings_reader"], True),
    ]
    evidence, guards, cached, prior_errors = [], 0, 0, Counter()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        base = snapshot(db, args.local_bin)
        db.execute("ALTER ROLE settings_reader LOGIN")
        path = Path(tmp) / "input.json"
        forms = [r["canonical"] for r in typed(args.binary, path, texts, dict(tables=[]))]
        for index, (login, phase, setup, altered) in enumerate(contexts):
            if altered and not contexts[index - 1][3]:
                db.execute("ALTER ROLE sqlean_test SET role TO settings_reader")
            before = observe(db, login, phase, setup, "SHOW role", "SHOW role")
            env = dict(deepcopy(base), phase="idle" if phase == "idle" else "active", authenticated=login,
                       snapshotTaken=phase == "snapshot")
            for entry in env["entries"]:
                key = entry["name"].lower()
                if key in FIELDS:
                    reset = {"role": "settings_reader" if altered else "none", AUTH: login,
                             "is_superuser": "on" if login == "sqlean_test" and not altered else "off"}
                    entry["reset"]["display"] = reset[key]
                    for name, n in [("current", 4), ("onCommit", 5), ("onRollback", 7)]:
                        entry[name]["display"] = before[n][key]
            with ThreadPoolExecutor(3) as pool:
                results = list(pool.map(lambda pair: observe(db, login, phase, setup, *pair),
                                        zip(texts, forms, strict=True)))
            full = replay(args, path, texts, forms, dict(tables=[], sessionSettings=env))
            for q, effect, row, obs in zip(texts, effects, full, results, strict=True):
                # The prior implementation cleared the cached default role or
                # rechecked SET rights when restoring a saved binding.
                if altered and effect in (RESET_ROLE, RESET_BOTH):
                    cached += 1
                    if args.baseline:
                        if row["status"] == "invalid":
                            require(row["diagnostic"]["code"] == "postgresql.42501" and obs[0] == "00000", q)
                            prior_errors["privilege"] += 1
                            continue
                        entries = {e["name"]: e for e in row["outputSessionSettings"]["entries"]}
                        if any(entries["role"][label]["display"] != obs[t]["role"] for label, t in
                               [("current", 4), ("onCommit", 5), ("onRollback", 7)]):
                            require(effect == RESET_BOTH and obs[0] == "00000", q)
                            prior_errors["role"] += 1
                            continue
                compare(row, env, obs, (login, phase, setup, q))
            schema = projection(base, before[4])
            for view in ([None, schema] if index == 0 else [schema]):
                state = dict(tables=[]) if view is None else dict(tables=[], schemaState=view)
                rows = replay(args, path, texts, forms, state)
                sample = {}
                for i, (q, c, effect, row, obs) in enumerate(zip(texts, forms, effects, rows, results, strict=True)):
                    answer = predict(effect, view)
                    if view is None and isinstance(effect, tuple) and not args.baseline:
                        plan = row["staticContract"]
                        require(row["status"] == "valid" and plan["resolution"] == "conditional-identity"
                                and plan["action"] == conditional_action(*effect) and plan["obligations"]
                                and "outputSessionSettings" not in row
                                and obs[0] == ("22023" if effect[1] == "absent_role" else "00000"),
                                ("identity checks require a session", q, row, obs))
                        guards += 1
                        continue
                    check(row, obs, q, None if args.baseline else answer)
                    if answer is None:
                        guards += 1
                        continue
                    sample.setdefault(str(answer), ((i, q, c), row))
                    evidence.append([index, view is None, q, c, answer, obs[0],
                                     [[im[n] for n in FIELDS] for im in obs if isinstance(im, dict)]])
                if not args.baseline:
                    pairs, selected = zip(*sample.values(), strict=True)
                    direct(args.binary, path, pairs, selected)
    counts = dict(sorted(Counter(r[5] for r in evidence).items()))
    if args.baseline:
        require(prior_errors == {"role": 22, "privilege": 7}, ("cached default baseline", prior_errors))
    require(len(evidence) == 300 and counts == {"00000": 183, "22023": 90, "42501": 27}
            and guards == 132 and cached == 45
            and digest(evidence) == "a65f1e700119e0572d951dbd4c67bc8e5c0aec5b8ebc55b79935546f03cd5019",
            ("identity replay drift", counts, guards, cached, digest(evidence)))
    print("Identity actions", len(evidence), counts, "guards", guards, "cached", cached, digest(evidence))


if __name__ == "__main__":
    main()
