#!/usr/bin/env python3
"""Compare conditional SET ROLE and SET SESSION AUTHORIZATION with PostgreSQL 16.15."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import corpus
from check_vendored_guc_contracts import conditional_action


IDS = (23797, *range(23844, 23904), *range(23905, 23980), 23982, 23983, 23984,
       *range(37455, 37464), 37465, *range(37478, 37488))
SOURCES = "cb646aa8d86bc7862537d9a371de6ac429cf4242248f91868f400341957861f6"
PAIRS = "1ea0f90e59095162f92f241b6d8fc53024e2bc10bbfa4e71099f88e7876a0e61"
TREES = "3ebb691a68f6bc3e670db3db4e9f237f662b306c0138fc65a3f32bbf3bd6c313"
PRIOR = "fed1ee23e19ebb02293f553e82073bdcdf5d202812e7198f073b00dc941fbb48"
CONTROL_PAIRS = "686a98908b2d9e637d99cc0a1c5999c556e8f623004ef6838debcaf270718840"
CONTROL_TREES = "1aebd6e45777758dbddc8175b21e302ae0f4182c41598474f710da1967cdfeed"
CONTROL_PRIOR = "bfa3a44b02cd6ad3af36be35d7be1c771ed356c26668c0c955838d29fd067241"
ADMIN, LOGIN, ACTOR, BRIDGE = "sqlean_test", "named_login", "named_actor", "named_bridge"
BUILTIN = {"pg_database_owner", "pg_monitor", "pg_read_all_settings", "pg_read_all_stats", "pg_signal_backend"}
UPSTREAM = {
    "fresh": {"22023": 153, "42501": 6},
    "admin": {"00000": 159},
    "inherited": {"42501": 159},
    "switched": {"00000": 81, "42501": 78},
    "settable": {"00000": 73, "42501": 86},
}
CONTROLS = [
    ('SET ROLE "Case Role"', False, 'Case Role', 'implicit'),
    ('SET SESSION ROLE "Case Role"', False, 'Case Role', 'session'),
    ('SET LOCAL ROLE "Case Role"', False, 'Case Role', 'localScope'),
    ('SET LOCAL SESSION AUTHORIZATION "Case Role"', True, 'Case Role', 'localScope'),
    ("SET SESSION AUTHORIZATION 'Case Role'", True, 'Case Role', 'implicit'),
    ("SET LOCAL role TO 'Case Role'", False, 'Case Role', 'localScope'),
    ("SET session_authorization TO 'Case Role'", True, 'Case Role', 'implicit'),
    ('SET ROLE named_login', False, 'named_login', 'implicit'),
    ('SET LOCAL SESSION AUTHORIZATION named_login', True, 'named_login', 'localScope'),
    ('SET ROLE sqlean_test', False, 'sqlean_test', 'implicit'),
    ('SET SESSION AUTHORIZATION sqlean_test', True, 'sqlean_test', 'implicit'),
]


def sources():
    rows = corpus()
    texts = [rows[i] for i in IDS]
    require(len(texts) == len(set(texts)) == 159 and digest(texts) == SOURCES, "assignment cohort drift")
    return texts


def changed():
    return {sql: ("valid", None) for sql in sources()}


def declarations():
    """Read the reviewed SQL independently of either parser's target selection."""
    rows = []
    for sql in sources():
        m = re.fullmatch(r"SET\s+(?:(SESSION|LOCAL)\s+)?(ROLE|SESSION AUTHORIZATION)\s+"
                         r"(?:TO\s+)?'?([a-z_0-9]+)'?;", sql, re.I)
        require(m, ("unreviewed assignment", sql))
        scope = {"": "implicit", "SESSION": "session", "LOCAL": "localScope"}[(m[1] or "").upper()]
        rows.append((sql, m[2].upper() == "SESSION AUTHORIZATION", m[3].lower(), scope))
    names = {name for _, _, name, _ in rows}
    require(len(names) == 141 and {x for x in names if not x.startswith("regress_")} == BUILTIN and
            sum(auth for _, auth, _, _ in rows) == 81, "unexpected role names")
    return rows + CONTROLS


def check_plan(doc, sql, auth, name, scope, baseline):
    plan = doc["staticContract"]
    require(doc["assurance"] == "declarative" and doc["profile"] == "sqlean-pg16-guc-v0.1" and
            plan["scope"] == scope and plan["operation"] == "SET" and
            plan["settings"] == ["session_authorization" if auth else "role"] and
            plan["input"] == {"kind": "values", "arity": 1} and
            plan["obligations"] == [dict(field="sessionSettings", type="SessionGucContract.State")] and
            plan["kind"] == "session-setting-prerequisites" and plan["stage"] == "catalog-check" and
            not {"outputSessionSettings", "catalogUnchanged", "outputCatalog", "warnings"} & doc.keys(), (sql, doc))
    if baseline:
        require(doc["status"] == plan["status"] == "unsupported" and doc["diagnostic"]["code"] == "guc_catalog"
                and plan["resolution"] == "registration" and "action" not in plan, (sql, doc))
        return
    require(doc["status"] == plan["status"] == "valid" and doc["evidence"] == "declarative-derivation"
            and doc["typePrecision"] == "exact" and doc["outputColumns"] == doc["resultRows"] == []
            and doc["commandTag"] == "SET" and "diagnostic" not in doc and
            plan["resolution"] == "conditional-identity" and plan["action"] == conditional_action(auth, name)
            and doc["externalConditions"] == plan["conditions"] and len(plan["conditions"]) == 5
            and "22023" in plan["conditions"][-2] and "42501" in plan["conditions"][-1], (sql, doc))


def review(args, path):
    rows = declarations()
    queries = [q for q, *_ in rows]
    left = typed(args.binary, path, queries, {"tables": []})
    pairs = [(q, a["canonical"]) for q, a in zip(queries, left, strict=True)]
    trees = [a["ast"] for a in left]
    docs = [a["static"] for a in left]
    n = len(IDS)
    require(digest(pairs[:n]) == PAIRS and digest(pairs[n:]) == CONTROL_PAIRS and
            digest(trees[:n]) == TREES and digest(trees[n:]) == CONTROL_TREES, "unreviewed SQL or tree")
    if args.baseline:
        require(digest(docs[:n]) == PRIOR and digest(docs[n:]) == CONTROL_PRIOR, "baseline decision drift")
    right = typed(args.binary, path, [form for _, form in pairs], {"tables": [], "rawModeVariables": []})
    for (q, auth, name, scope), a, b in zip(rows, left, right, strict=True):
        require(all(a[k] == b[k] for k in ("canonical", "ast", "static")), ("rendering", q))
        check_plan(a["static"], q, auth, name, scope, args.baseline)
    direct(args.binary, path, [(i, q, form) for i, (q, form) in enumerate(pairs)], docs)
    return [dict(sql=q, canonical=form, authorization=auth, target=name, scope=scope, static=doc)
            for (q, auth, name, scope), (_, form), doc in zip(rows, pairs, docs, strict=True)]


def boundaries(args, path):
    # A richer inventory must keep its own concrete refusal, success or
    # deferral. It cannot fall back to the compact assignment effect.
    queries = [CONTROLS[i][0] for i in (0, 4, 7, 8)]
    base = dict(sessionUser=LOGIN, currentUser=LOGIN, settableRoles=[LOGIN],
                databaseCreate=False, namespaces=[])
    for env, expected in [
        ({"tables": [], "extra": True}, [None] * 4),
        ({"tables": [], "schemaState": dict(base, roles=[LOGIN, ADMIN])},
         ["22023", "22023", "00000", None]),
        ({"tables": [], "schemaState": dict(base, roles=[LOGIN, ADMIN, "Case Role"])},
         ["42501", None, "00000", None]),
    ]:
        reports = typed(args.binary, path, queries, env)
        for q, code, row in zip(queries, expected, reports, strict=True):
            doc = row["static"]
            if code is None:
                require(doc["status"] == "unsupported" and "staticContract" not in doc, (q, doc))
                continue
            plan = doc["staticContract"]
            require(plan["resolution"] == "identity-action", (q, doc))
            if code == "00000":
                require(doc["status"] == "valid" and plan["action"] == dict(kind="selectRole", name=LOGIN),
                        (q, doc))
            else:
                require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + code and
                        plan["action"] == dict(kind="refuse", sqlState=code), (q, doc))
    controls = [
        ("SET ROLE NONE", dict(kind="selectRole", name="none")),
        ("RESET ROLE", dict(kind="restoreIdentity", sessionAuthorization=False)),
        ("SET ROLE TO DEFAULT", dict(kind="restoreIdentity", sessionAuthorization=False)),
        ("SET SESSION AUTHORIZATION DEFAULT", dict(kind="restoreIdentity", sessionAuthorization=True)),
        ('SET "role" TO foo,bar', dict(kind="refuse", sqlState="22023")),
    ]
    replies = typed(args.binary, path, [q for q, _ in controls], {"tables": []})
    for (q, expected), row in zip(controls, replies, strict=True):
        plan = row["static"]["staticContract"]
        require(plan["resolution"] == "identity-action" and plan["action"] == expected, (q, plan))


def image(db):
    return db.execute("""SELECT session_user, current_user, current_setting('role'),
                                current_setting('is_superuser')""").fetchone()


def observe(db, query, before, success, local, expected):
    import psycopg
    # With LOCAL both COMMIT and ROLLBACK must restore the previous identity.
    images = {}
    for end in (["ROLLBACK", "COMMIT"] if expected == "00000" else ["ROLLBACK"]):
        require(image(db) == before, ("wrong initial identity", query, before, image(db)))
        db.execute("BEGIN")
        state = "00000"
        try:
            tag = db.execute(query, prepare=True).statusmessage
        except psycopg.Error as error:
            state = error.sqlstate
        require(state == expected, (query, before, end, expected, state))
        if state == "00000":
            images["during"] = image(db)
            require(tag == "SET" and images["during"] == success, (query, "inside", before, images, success))
        db.execute(end)
        after = before if local or end == "ROLLBACK" else success
        images[end.lower()] = image(db)
        require(images[end.lower()] == after, (query, end, images, after))
    return dict(sqlstate=state, **images)


def scenario(admin, rows, login, session, effective, label):
    import psycopg
    observations = []
    known = {name: su for name, su in admin.execute("SELECT rolname, rolsuper FROM pg_roles")}
    rights = {name for name, in admin.execute("SELECT rolname FROM pg_roles WHERE pg_has_role(%s, oid,'SET')",
                                              (session,))}
    before = (session, effective, "none" if session == effective else effective,
              "on" if known[effective] else "off")
    with psycopg.connect(host=admin.info.host, port=admin.info.port, dbname=admin.info.dbname,
                         user=login, autocommit=True, prepare_threshold=None) as db:
        require(db.execute("SELECT session_user,current_user").fetchone() == (login, login), login)
        for row in rows:
            name, auth = row["target"], row["authorization"]
            allowed = (known[login] or name == login) if auth else name in rights
            expected = "22023" if name not in known else "00000" if allowed else "42501"
            success = (name if auth else session, name, "none" if auth else name,
                       "on" if known.get(name) else "off")
            results = []
            for text in (row["sql"], row["canonical"]):
                db.execute("RESET SESSION AUTHORIZATION")
                db.execute("RESET ROLE")
                if session != login:
                    db.execute("SET SESSION AUTHORIZATION named_login")
                if effective != session:
                    db.execute("SET ROLE named_actor")
                results.append(observe(db, text, before, success, row["scope"] == "localScope", expected))
            require(results[0] == results[1], ("native rendering", row["sql"], results))
            observations.append(results[0])
    counts = Counter(r["sqlstate"] for r in observations[:len(IDS)])
    require(counts == UPSTREAM[label], ("native cohort drift", label, counts))
    print(label, counts, flush=True)
    return dict(login=login, before=before, upstream=counts, observations=observations)


def native(args, rows):
    from psycopg.sql import SQL, Identifier
    out = {}
    with local_cluster(args.local_bin) as db:
        db.execute("CREATE ROLE named_login LOGIN")
        db.execute("CREATE ROLE named_actor NOLOGIN")
        db.execute(f"CREATE ROLE {BRIDGE} NOLOGIN")
        db.execute("GRANT named_actor TO named_login WITH SET TRUE, INHERIT FALSE")
        out["fresh"] = scenario(db, rows, LOGIN, LOGIN, ACTOR, "fresh")
        names = sorted({r["target"] for r in rows} - BUILTIN - {ADMIN, LOGIN})
        require(len(names) == 137 and all(n.startswith("regress_") or n == "Case Role" for n in names), names)
        for name in names:
            db.execute(SQL("CREATE ROLE {} NOLOGIN").format(Identifier(name)))
        out["admin"] = scenario(db, rows, ADMIN, ADMIN, ACTOR, "admin")
        roles = SQL(", ").join(map(Identifier, names))
        db.execute(SQL("GRANT {} TO named_login WITH INHERIT TRUE, SET FALSE").format(roles))
        verify_rights(db, names, True, False)
        out["inherited"] = scenario(db, rows, LOGIN, LOGIN, ACTOR, "inherited")
        out["switched"] = scenario(db, rows, ADMIN, LOGIN, ACTOR, "switched")
        db.execute(SQL("REVOKE {} FROM named_login").format(roles))
        db.execute(SQL("GRANT {} TO named_bridge WITH INHERIT FALSE, SET TRUE").format(roles))
        db.execute("GRANT named_bridge TO named_login WITH INHERIT FALSE, SET TRUE")
        verify_rights(db, names, False, True)
        out["settable"] = scenario(db, rows, LOGIN, LOGIN, ACTOR, "settable")
    return out


def verify_rights(db, names, inherit, settable):
    rows = db.execute("""SELECT rolname, pg_has_role('named_login',oid,'USAGE'),
                           pg_has_role('named_login',oid,'SET'), pg_has_role('named_actor',oid,'SET')
                         FROM pg_roles WHERE rolname = ANY(%s)""", (names,)).fetchall()
    require(len(rows) == len(names) and all(row[1:] == (inherit, settable, False) for row in rows),
            ("unexpected membership graph", rows[:2]))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    before = sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as tmp:
        rows = review(args, Path(tmp) / "schema.json")
        boundaries(args, Path(tmp) / "schema.json")
        results = native(args, rows)
    require(before == sha256(args.binary.read_bytes()).hexdigest(), "binary changed")
    if args.report_json:
        report = dict(parserSha256=before, baseline=args.baseline, postgres=160015,
                      imageFields=["session_user", "current_user", "role", "is_superuser"],
                      indices=IDS, cases=rows, scenarios=results)
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
