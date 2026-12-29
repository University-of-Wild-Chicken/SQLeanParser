#!/usr/bin/env python3
"""Compare the expanded object and column ACLs of 87 PostgreSQL 16.15 grammar pairs."""

import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import digest
from check_assurance_cli import EXE
from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_object_privileges_cli import PROFILE, SIMPLE_CATALOGS, projection, sorted_state
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes


RANGES = [
    (107, 107),
    (125, 125),
    (436, 436),
    (3181, 3188),
    (3192, 3194),
    (3196, 3200),
    (3204, 3214),
    (3218, 3220),
    (3223, 3227),
    (3231, 3242),
    (3246, 3248),
    (3251, 3255),
    (3259, 3265),
    (3291, 3295),
    (3299, 3306),
    (3310, 3318),
]
REVIEWED = "a0095f11b8ff4aa688280258abe680e2e88a470eaf1c2101073ef368cde7a77f"
ABSENT = "630e1cf4a91b0772cf883f65da1ad860fd95e6b52aa75928aceb7d74f485ca98"
CATALOGS = dict(table="pg_class", sequence="pg_class", typeName="pg_type", domain="pg_type")
CATALOGS.update({k: rel for k, rel, *_ in SIMPLE_CATALOGS})
CLOSED = [[cat, "witness_1"] for cat in sorted(set(CATALOGS.values()))]
SETUP = {
    "main": """CREATE ROLE witness_1; CREATE SCHEMA witness_1;
    CREATE TABLE public.witness_1(witness_1 int, extra text);
    CREATE TABLE witness_1.t(x int); CREATE SEQUENCE witness_1.seq;
    CREATE TRUSTED LANGUAGE witness_1 HANDLER plpgsql_call_handler;
    CREATE FOREIGN DATA WRAPPER witness_1; CREATE SERVER witness_1 FOREIGN DATA WRAPPER witness_1""",
    "sequence": "CREATE SEQUENCE public.witness_1",
    "domain": "CREATE DOMAIN public.witness_1 AS integer",
    "typeName": "CREATE TYPE public.witness_1 AS ENUM ('a','b')",
}
SEED = """GRANT SELECT ON witness_1 TO witness_1 WITH GRANT OPTION;
    GRANT ALL ON witness_1 TO CURRENT_ROLE WITH GRANT OPTION;
    GRANT ALL (witness_1) ON witness_1 TO CURRENT_ROLE WITH GRANT OPTION;
    GRANT SELECT (extra) ON witness_1 TO witness_1"""
REGISTRY = """
SELECT CASE relkind WHEN 'S' THEN 'sequence' ELSE 'table' END AS kind,relname AS name,
  relnamespace::regnamespace::text AS schema,relowner AS owner,
  coalesce(relacl,acldefault(CASE relkind WHEN 'S' THEN 's' ELSE 'r' END::"char",relowner)) AS acl,
  ARRAY(SELECT attname::text FROM pg_attribute WHERE attrelid=c.oid AND attnum>0 AND NOT attisdropped ORDER BY attnum)
  AS columns FROM pg_class c WHERE relkind IN ('r','S') AND
  (relnamespace=to_regnamespace('witness_1') OR (relnamespace='public'::regnamespace AND relname='witness_1'))
UNION ALL SELECT CASE typtype WHEN 'd' THEN 'domain' ELSE 'typeName' END,typname,'public',typowner,
  coalesce(typacl,acldefault('T',typowner)),'{}' FROM pg_type WHERE typnamespace='public'::regnamespace
   AND typname='witness_1' AND typtype IN ('e','d')
"""
for kind, relation, field, _, owner, acl, tag in SIMPLE_CATALOGS:
    REGISTRY += f""" UNION ALL SELECT '{kind}',{field},NULL,{owner},coalesce({acl},acldefault('{tag}',{owner})),'{{}}'
        FROM {relation} WHERE {field}='witness_1'"""
STATE = """SELECT json_build_object('database',current_database(),'currentUser',current_user,'sessionUser',session_user,
  'roles', ARRAY(SELECT rolname FROM pg_roles WHERE rolname IN (current_user,session_user,'witness_1') ORDER BY 1),
  'namespaces',ARRAY(SELECT nspname FROM pg_namespace ORDER BY 1),'searchPath',current_schemas(true),
  'usableSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE') ORDER BY 1))"""


def snapshot(db):
    (rows,) = db.execute(projection(REGISTRY)).fetchone()
    (ctx,) = db.execute(STATE).fetchone()
    require(ctx["searchPath"] == ["pg_catalog", "public"], ctx)
    return sorted_state(dict(ctx, acl=rows["acl"] or [], objects=rows["objects"] or []))


def observe(db, sql):
    import psycopg

    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            return "00000", snapshot(db)
    except psycopg.Error as exc:
        return exc.sqlstate, None


def role(r):
    if isinstance(r, dict):
        return r["named"]
    return {
        "currentRole": "CURRENT_ROLE",
        "currentUser": "CURRENT_USER",
        "sessionUser": "SESSION_USER",
        "publicRole": "PUBLIC",
        None: None,
    }[r]


def binding(cmd, report):
    target = cmd["targets"]
    if "objects" in target:
        kind = target["objects"]["kind"]
        scope = dict(paths=[[r["name"]] for r in target["objects"]["refs"]])
        group = kind if kind in SETUP else "main"
    else:
        kind = "sequence" if target["inSchemas"]["sequences"] else "table"
        scope = dict(schemas=target["inSchemas"]["schemas"])
        group = "main"
    sql_kind = {
        "typeName": "TYPE",
        "foreignWrapper": "FOREIGN DATA WRAPPER",
        "foreignServer": "FOREIGN SERVER",
    }.get(kind, kind.upper())
    require(report["target"] == dict(scope, catalog=CATALOGS[kind], kind=sql_kind), (cmd, report))
    edit, payload = next(iter(cmd["edit"].items()))
    require(
        report["edit"] == dict(payload, operation=edit)
        and report["grantor"] == role(cmd["grantor"])
        and report["grantees"] == list(map(role, cmd["grantees"])),
        (cmd, report),
    )
    rights = cmd["privileges"]
    selected = (
        dict(all=True, columns=rights["all"]["columns"])
        if "all" in rights
        else dict(all=False, items=rights["listed"]["privileges"])
    )
    require(report["privileges"] == selected, (cmd, report))
    return group


def verify(binary, path, forms, env, expected=None):
    from check_privilege_targets_cli import missing, pending
    from check_privilege_lookup_cli import generated

    left = typed(binary, path, [q for i, q in forms], env)
    pairs = [(i, q, row["canonical"]) for (i, q), row in zip(forms, left, strict=True)]
    right = typed(binary, path, [c for _, _, c in pairs], env)
    groups = {k: [] for k in SETUP}
    controls = []
    checked = []
    for (i, q, c), a, b in zip(pairs, left, right, strict=True):
        require(
            a["ast"] == b["ast"] and a["canonical"] == b["canonical"] == c and a["static"] == b["static"],
            ("round trip", i),
        )
        row = a["static"]
        require(row["profile"] == PROFILE and row["assurance"] == "declarative", (i, row))
        command = a["ast"]["objectPrivileges"]["command"]
        if expected is None:
            # Direct relation exclusions precede conditional stock lookups.
            kind = command["targets"].get("objects", {}).get("kind")
            if kind in ("table", "sequence"):
                missing(row, ["witness_1"])
            else:
                pending(generated(i, row))
                require(row["evidence"] == "none" and row["staticContract"]["stage"] == "catalog-check"
                        and row["staticContract"]["conditions"] and not any(k.startswith("output") for k in row),
                        (i, row))
            groups[binding(command, row["staticContract"])].append((i, q))
        else:
            require("staticContract" not in row, ("incorrect fallback", i, row))
            code, after = expected[i]
            if code == "00000":
                require(row["status"] == "valid", (i, row.get("diagnostic")))
                require(sorted_state(row["outputPrivilegeState"]) == after, ("expanded ACL", i, q))
            else:
                status, diag = (
                    ("unsupported", code) if code.startswith("acl.") else ("invalid", "postgresql." + code)
                )
                require(
                    row["status"] == status
                    and row["diagnostic"]["code"] == diag
                    and row["evidence"] == "none"
                    and not any(k.startswith("output") for k in row),
                    (i, diag, row),
                )
        if i in {107, 125, 436, 3186, 3192, 3193, 3198, 3205, 3233, 3264, 3316}:
            controls.append((i, q, c))
            checked.append(row)
    direct(binary, path, controls, checked)
    return pairs, groups


def replay(binary, path, db, pairs, forms, absent=False):
    before = snapshot(db)
    env = dict(tables=[], privilegeState=before)
    if absent:
        require(not before["objects"] and not before["acl"], "unexpected target")
        env["closedPrivilegeNames"] = CLOSED
    expected = {}
    canonical = {i: c for i, q, c in pairs}
    for i, q in forms:
        result = observe(db, q)
        require(result == observe(db, canonical[i]), ("native round trip", i))
        require((result[0] != "00000") == absent, ("native result", i, result[0]))
        expected[i] = result
    if absent:
        require(digest(sorted((i, r[0]) for i, r in expected.items())) == ABSENT, "native missing-name states")
    verified, _ = verify(binary, path, forms, env, expected)
    require(all(c == canonical[i] for i, q, c in verified), "catalog changed rendering")
    return Counter(result[0] for result in expected.values())


def controls(binary, path, db, forms):
    env = dict(tables=[], privilegeState=snapshot(db))
    probes = [(i, q) for i, q in forms if i in {107, 3199}]
    for names in [None, [], [["pg_language", "witness_1"]], [["pg_class", "witness_1"]] * 2]:
        schema = env if names is None else dict(env, closedPrivilegeNames=names)
        verify(binary, path, probes, schema, {i: ("acl.targets", None) for i, q in probes})
    for extra, status in [
        ({"privilegeState": {}}, "invalid"),
        ({"unregistered": True}, "unsupported"),
        ({"closedPrivilegeNames": CLOSED}, "unsupported"),
    ]:
        for item in typed(binary, path, [q for _, q in probes], dict(tables=[], **extra)):
            row = item["static"]
            require(
                row["status"] == status
                and row["diagnostic"]["code"] == "acl.state"
                and "staticContract" not in row,
                ("inventory precedence", row),
            )
    # A later missing name cannot stand in for the first target.
    verify(
        binary,
        path,
        [(0, "GRANT ALL ON open_name,witness_1 TO CURRENT_ROLE")],
        dict(env, closedPrivilegeNames=CLOSED),
        {0: ("acl.targets", None)},
    )
    with db.transaction(force_rollback=True):
        db.execute("CREATE TABLE witness_1(n integer)")
        schema = dict(env, privilegeState=snapshot(db), closedPrivilegeNames=[["pg_class", "witness_1"]])
        wrong = [(i, q) for i, q in forms if i == 3186]
        require(observe(db, wrong[0][1])[0] == "42809", "wrong object kind")
        verify(binary, path, wrong, schema, {3186: ("acl.targets", None)})
        schema["closedPrivilegeNames"] = [["pg_class", "missing"], ["pg_namespace", "missing"]]
        ordered = [
            (1, "GRANT ALL ON TABLE witness_1,missing TO missing_role"),
            (2, "GRANT ALL ON TABLE missing.tab TO CURRENT_ROLE"),
            (3, "REVOKE SELECT ON ALL TABLES IN SCHEMA public,missing FROM missing_role"),
        ]
        outcomes = {1: ("42P01", None), 2: ("3F000", None), 3: ("3F000", None)}
        pairs, _ = verify(binary, path, ordered, schema, outcomes)
        for i, q, c in pairs:
            require(observe(db, q) == observe(db, c) == outcomes[i], ("ordered target errors", q))
        db.execute(
            """CREATE ROLE witness_1;
               GRANT SELECT ON witness_1 TO witness_1 WITH GRANT OPTION;
               SET LOCAL ROLE witness_1;
               GRANT SELECT ON witness_1 TO PUBLIC;
               RESET ROLE"""
        )
        # A delegated PUBLIC grant is outside the direct-owner transition.
        delegated = [(i, q) for i, q in forms if i == 125]
        schema = dict(env, privilegeState=snapshot(db))
        pairs, _ = verify(binary, path, delegated, schema, {125: ("acl.grant_chain", None)})
        for _, q, c in pairs:
            require(observe(db, q)[0] == observe(db, c)[0] == "00000", "delegated chain")


def masks(binary, path, db):
    # Missing targets and grantees may preempt the privilege mask error.
    rows = [
        ("GRANT CREATE ON ALL TABLES IN SCHEMA witness_1 TO CURRENT_ROLE", "3F000", "0LP01"),
        ("GRANT bogus ON TABLE witness_1 TO CURRENT_ROLE", "42P01", "42601"),
        ("REVOKE ALL (x) ON SEQUENCE witness_1.seq FROM CURRENT_ROLE", "3F000", "0LP01"),
        ("GRANT USAGE (x) ON LANGUAGE witness_1 TO CURRENT_ROLE", "42704", "0LP01"),
        ("GRANT INSERT ON SEQUENCE witness_1.seq TO CURRENT_ROLE", "3F000", "0LP01"),
        ("GRANT CREATE ON TABLE witness_1 TO missing_role", "42P01", "42704"),
    ]
    forms = [(i, q) for i, (q, _, _) in enumerate(rows)]
    left = typed(binary, path, [q for i, q in forms], dict(tables=[]))
    pairs = [(i, q, r["canonical"]) for (i, q), r in zip(forms, left, strict=True)]
    right = typed(binary, path, [c for _, _, c in pairs], dict(tables=[]))
    for (i, q, c), a, b in zip(pairs, left, right, strict=True):
        row = a["static"]
        require(a["ast"] == b["ast"] and b["canonical"] == c and b["static"] == row, ("mask rendering", i))
        require(
            row["status"] == "invalid"
            and row["diagnostic"]["code"] == "acl.privilege"
            and row["refutation"] == "object-privilege"
            and row["staticContract"]["resolution"] == "privilege-refutation"
            and row["staticContract"]["status"] == "invalid",
            ("mask precedence", i, row),
        )
    direct(binary, path, pairs, [r["static"] for r in left])
    for present in [False, True]:
        with db.transaction(force_rollback=True):
            if present:
                db.execute(SETUP["main"])
            env = dict(tables=[], privilegeState=snapshot(db))
            if not present:
                env["closedPrivilegeNames"] = CLOSED
            expected = {}
            for i, q, c in pairs:
                code = rows[i][2 if present else 1]
                require(observe(db, q) == observe(db, c) == (code, None), ("native mask", q, code))
                expected[i] = (code, None)
            verify(binary, path, forms, env, expected)
    with db.transaction(force_rollback=True):
        db.execute("CREATE SCHEMA witness_1")
        q = "GRANT TRIGGER(x) ON ALL TABLES IN SCHEMA witness_1 TO CURRENT_ROLE"
        require(observe(db, q)[0] == "00000", "empty expansion")
        row = typed(binary, path, [q], dict(tables=[]))[0]["static"]
        # The freshly created schema above is absent from the displayed
        # inventory. The grant fails before examining its column privileges.
        from check_privilege_lookup_cli import restore
        restore(row, "3F000")


def main():
    import psycopg

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    source = probes()
    ids = [i for a, b in RANGES for i in range(a, b + 1)]
    require(len(ids) == len(set(ids)) == 87 and all(source[i]["mode"] == "default" for i in ids), ids)
    forms = [(i, source[i]["sql"]) for i in ids]
    with TemporaryDirectory() as work:
        path = Path(work) / "input.json"
        pairs, groups = verify(args.binary, path, forms, dict(tables=[], rawModeVariables=[]))
        require(digest(pairs) == REVIEWED and all(groups.values()), "unreviewed object privilege pairs")
        # The database and tablespace are top-level operations confined to
        # this postmaster. All tested grants and revocations are rolled back.
        with TemporaryDirectory() as location, local_cluster(args.local_bin) as db:
            counts = replay(args.binary, path, db, pairs, forms, True)
            controls(args.binary, path, db, forms)
            masks(args.binary, path, db)
            db.execute("CREATE DATABASE witness_1")
            db.execute(
                psycopg.sql.SQL("CREATE TABLESPACE witness_1 LOCATION {}").format(psycopg.sql.Literal(location))
            )
            for k, setup in SETUP.items():
                with db.transaction(force_rollback=True):
                    db.execute(setup)
                    counts.update(replay(args.binary, path, db, pairs, groups[k]))
                    if k == "main":
                        db.execute(SEED)
                        seeded = [
                            (i, q)
                            for i, q in forms
                            if i in {125, 436, 3207, 3209, 3233, 3234, 3235, 3237, 3261, 3262}
                        ]
                        counts.update(replay(args.binary, path, db, pairs, seeded))
            db.execute("DROP TABLESPACE witness_1")
            db.execute("DROP DATABASE witness_1")
    print(
        f"Passed 87 object privilege pairs, ten seeded owner revocations and open-name controls, both spellings.",
        dict(counts),
    )


if __name__ == "__main__":
    main()
