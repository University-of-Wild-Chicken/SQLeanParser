#!/usr/bin/env python3
"""Replay SET ROLE and SET SESSION AUTHORIZATION after independent changes of principal."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import digest
from check_assurance_cli import EXE
from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import typed
from check_identity_actions_cli import check, replay
from check_initial_database_transitions_cli import local_cluster
from check_membership_cli import FREE, SNAP
from check_named_identity_effects_cli import check_plan, declarations
from check_postgresql_grammar_cli import require
from check_vendored_postgresql_cli import collect

# The fixture makes no claim about DROP dependencies. Membership edges,
# effective SET, ADMIN, and database CREATE are read from the live cluster.
SNAPSHOT = SNAP.replace(FREE, "ARRAY[]::text[]")
PATTERN = re.compile(r"SET\s+(?:(?:LOCAL|SESSION)\s+)?(ROLE|SESSION\s+AUTHORIZATION)\s+"
                     r"(?:TO\s+)?'?([a-z_0-9]+)'?;", re.I)


def upstream():
    rows = sorted(q for q in collect()[2] if (m := PATTERN.fullmatch(q)) and m[2].lower() != "default")
    require(len(rows) == 159 and digest(rows) == "cb646aa8d86bc7862537d9a371de6ac429cf4242248f91868f400341957861f6",
            "identity cohort changed")
    return [(q, m[1].lower() != "role", m[2]) for q in rows if (m := PATTERN.fullmatch(q))]


def sample():
    for scope in ("", "SESSION ", "LOCAL "):
        for name in ("m_reader", "m_bridge", "m_target", "m_blocked", "m_inherited", "m_absent",
                     "sqlean_test", "pg_database_owner", "m_peer"):
            yield "SET " + scope + "ROLE " + name, False, name
            yield "SET " + scope + "SESSION AUTHORIZATION " + name, True, name
    yield """SET "role" TO 'm_target'""", False, "m_target"
    yield "SET session_authorization TO 'm_target'", True, "m_target"
    yield "SET ROLE NONE", False, "none"
    yield "RESET ROLE", False, None
    yield "RESET SESSION AUTHORIZATION", True, None


def images(conn):
    return conn.execute("""SELECT current_user, session_user, current_setting('role'),
                       current_setting('session_authorization'), current_setting('is_superuser')""").fetchone()


def native(conn, sql, before):
    import psycopg
    try:
        with conn.transaction(force_rollback=True):
            result = conn.execute(sql, prepare=True)
            return "00000", images(conn), result.statusmessage
    except psycopg.Error as exc:
        require(exc.sqlstate in {"42501", "22023"}, (sql, exc))
        return exc.sqlstate, before, None
    finally:
        require(images(conn) == before, ("identity rollback", sql))


def exercise(args, path, db, login, steps, tests, upstream_cases=False):
    import psycopg
    with psycopg.connect(host=db.info.host, port=db.info.port, dbname=db.info.dbname,
                         user=login, autocommit=True, prepare_threshold=None) as conn:
        for sql in steps:
            conn.execute(sql)
        env = dict(conn.execute(SNAPSHOT).fetchone()[0], sessionLogin=login)
        before = images(conn)
        texts = [q for q, _, _ in tests]
        compact = typed(args.binary, path, texts, dict(tables=[]))
        if upstream_cases:
            plans = {sql: (auth, target, scope) for sql, auth, target, scope in declarations()}
            for (q, auth, target), item in zip(tests, compact, strict=True):
                expected_auth, expected_name, scope = plans[q]
                require((auth, target) == (expected_auth, expected_name), ("identity target", q))
                if args.baseline:
                    require(item["static"]["status"] == "unsupported", ("prior compact identity", q))
                else:
                    check_plan(item["static"], q, auth, target, scope, baseline=False)
        forms = [r["canonical"] for r in compact]
        reports = replay(args, path, texts, forms, env)
        records = []
        for (q, auth, target), rendered, row in zip(tests, forms, reports, strict=True):
            outcome = native(conn, q, before)
            require(outcome == native(conn, rendered, before), (q, rendered, outcome))
            code, after, tag = outcome
            if code == "00000":
                session = (target or login) if auth else before[1]
                role = "none" if auth else target or "none"
                actor = session if role == "none" else role
                is_super = "on" if actor == "sqlean_test" else "off"
                require(after == (actor, session, role, session, is_super), (q, outcome))
                action = (dict(kind="restoreIdentity", sessionAuthorization=auth) if target is None
                          else dict(kind="sessionAuthorization" if auth else "selectRole", name=target))
            else:
                action = code
            if args.baseline:
                require(row["status"] == "unsupported", (q, row))
            else:
                check(row, outcome, q, action)
                require("sessionLogin" in row["externalConditions"][-1], (q, row))
            records.append((login, steps, before, q, rendered, code, after, tag))
        if not upstream_cases and not args.baseline:
            indices = [0, 1, 4, 6, 9, 10, 12, 13, 27, 34, 40, 52, 54, 55, 56, 57, 58]
            direct(args.binary, path, [(i, texts[i], forms[i]) for i in indices], [reports[i] for i in indices])
        return env, records


def guard_inputs(args, path, env):
    session = env["schemaState"]["sessionUser"]
    auth = "SET SESSION AUTHORIZATION m_target"
    role = "SET ROLE m_target"
    missing = deepcopy(env)
    del missing["sessionLogin"]
    edges = env["roleCatalog"]["memberships"]["edges"]
    probes = [(missing, auth), (dict(env, sessionLogin="m_absent"), auth),
              (dict(env, sessionLogin="m_target"), auth), (dict(env, sessionLogin=False), auth),
              (dict(env, rawModeVariables=["role"]), role), (dict(env, other=[]), role)]
    for mutation in ("session", "graph", "duplicate", "settable"):
        bad = deepcopy(env)
        roles = bad["roleCatalog"]
        if mutation == "session":
            roles["entries"] = [e for e in roles["entries"] if e["name"] != session]
        elif mutation == "graph":
            del roles["memberships"]
        elif mutation == "duplicate":
            roles["memberships"]["edges"].append(edges[0])
        else:
            bad["schemaState"]["settableRoles"] = []
        probes.append((bad, role))
    for schema, q in probes:
        row = typed(args.binary, path, [q], schema)[0]["static"]
        require(row["status"] == "unsupported", (q, row))
    # Unknown login only blocks requests which really consult it.
    reports = typed(args.binary, path, [role, "SET SESSION AUTHORIZATION m_absent"], missing)
    statuses = [r["static"]["status"] for r in reports]
    require(statuses == (["unsupported"] * 2 if args.baseline else ["valid", "invalid"]), statuses)
    return len(probes)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    original, focused = upstream(), list(sample())
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        path = Path(tmp) / "schema.json"
        db.execute("""CREATE ROLE m_reader LOGIN;
            CREATE ROLE m_bridge;
            CREATE ROLE m_peer;
            ALTER DATABASE postgres OWNER TO m_reader;
            GRANT m_peer TO m_reader WITH INHERIT FALSE, SET TRUE;
            CREATE ROLE m_target;
            CREATE ROLE m_blocked;
            CREATE ROLE m_inherited;
            GRANT m_bridge TO m_reader WITH INHERIT FALSE, SET TRUE;
            GRANT m_target TO m_bridge WITH INHERIT FALSE, SET TRUE;
            GRANT m_blocked TO m_bridge WITH INHERIT TRUE, SET FALSE;
            GRANT m_inherited TO m_reader WITH INHERIT TRUE, SET FALSE, ADMIN TRUE""")
        switched = ["SET SESSION AUTHORIZATION m_reader", "SET ROLE m_bridge"]
        records = []
        for login, steps in [("m_reader", []), ("m_reader", ["SET ROLE m_bridge"]),
                             ("sqlean_test", ["SET ROLE m_bridge"]), ("sqlean_test", switched)]:
            env, batch = exercise(args, path, db, login, steps, focused)
            records.extend(batch)
        guards = guard_inputs(args, path, env)
        # Bind every upstream name. The installed targets and grants are
        # synthetic. The exact SQL texts are from the verified source spans.
        names = sorted({name for _, _, name in original if name.startswith("regress_")})
        for index, name in enumerate(names):
            db.execute(f"CREATE ROLE {name}")
            if index % 4 == 0:
                db.execute(f"GRANT {name} TO m_bridge WITH SET TRUE, INHERIT FALSE")
        _, bound = exercise(args, path, db, "sqlean_test", switched, original, True)
        records.extend(bound)
    counts = dict(sorted(Counter(r[5] for r in records).items()))
    sources = dict(sorted(Counter(r[5] for r in bound).items()))
    require(len(records) == 395 and counts == {"00000": 241, "22023": 24, "42501": 130}
            and sources == {"00000": 100, "42501": 59} and guards == 10
            and digest(records) == "0c983d77bb3f2f5ae1a11faab3ca3eab2524d1ab9ee0545f07534a58a28041ba",
            (sources, counts, guards, digest(records)))
    print("Membership identities", len(original), sources, len(records), counts, guards, digest(records))


if __name__ == "__main__":
    main()
