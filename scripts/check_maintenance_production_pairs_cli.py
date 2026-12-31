#!/usr/bin/env python3
"""Compare Maintenance grammar pairs against isolated PostgreSQL 16.15 catalogs."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes

IDS = [4827, 4832, 4852, 4853, 4855, 4856]
PIN = "b2b0b33a278e03e72c752ff0ee3b49ce9b1c183418d382327f49cb09ebf9b844"
EXCLUDED = set()
OUTCOMES = {
    "absent": "0aca88c1ac4f295096dd432028a6e8f7c8c9af9e57b88254fb60c4133ece32ca",
    "owner": "ee4d4b164a384db3c104304316e4562089576b9c234d950915f7d82069184c6f",
    "missing_column": "c8d200370dfa4985e3579bb062bf83b0ffd90a4d178cdaf78fe2ff80000bd67d",
    "superuser": "c8d200370dfa4985e3579bb062bf83b0ffd90a4d178cdaf78fe2ff80000bd67d",
    "observer": "738ecf9405a2c87ccd8117268e811a50f5d98b84058e9074779ae6f205d8d2bf",
    "database_owner": "c8d200370dfa4985e3579bb062bf83b0ffd90a4d178cdaf78fe2ff80000bd67d",
    "inherited_owner": "c8d200370dfa4985e3579bb062bf83b0ffd90a4d178cdaf78fe2ff80000bd67d"
}


def authorize(pairs):
    if digest(pairs) != PIN or [i for i, _, _ in pairs] != IDS:
        raise AssertionError("Unreviewed Maintenance statements")


def scenarios(db):
    assert db.autocommit
    db.execute("""CREATE ROLE maintenance_observer;
        CREATE ROLE maintenance_db_owner;
        CREATE ROLE maintenance_member;
        GRANT maintenance_db_owner TO maintenance_member""")
    yield "absent", db
    db.execute("CREATE TABLE witness_1(witness_1 int); INSERT INTO witness_1 SELECT generate_series(1,40)")
    yield "owner", db
    assert db.execute("""SELECT attname FROM pg_stats
        WHERE tablename='witness_1' AND schemaname='public'""").fetchall() == [("witness_1",)]
    db.execute("ALTER TABLE witness_1 RENAME COLUMN witness_1 TO k")
    yield "missing_column", db
    db.execute("ALTER TABLE witness_1 OWNER TO maintenance_observer")
    yield "superuser", db
    db.execute("ALTER TABLE witness_1 OWNER TO sqlean_test; SET ROLE maintenance_observer")
    yield "observer", db
    db.execute("RESET ROLE")
    db.execute("ALTER DATABASE postgres OWNER TO maintenance_db_owner")
    db.execute("SET ROLE maintenance_db_owner")
    yield "database_owner", db
    db.execute("RESET ROLE; SET ROLE maintenance_member")
    yield "inherited_owner", db


def inventory(db):
    actor, session, database, superuser, search, owner = db.execute("""
        SELECT current_user,session_user,current_database(),rolsuper,current_schemas(true),pg_get_userbyid(datdba)
        FROM pg_roles CROSS JOIN pg_database WHERE rolname=current_user AND datname=current_database()""").fetchone()
    roles = ["sqlean_test", "maintenance_observer", "maintenance_db_owner", "maintenance_member"]
    memberships = [role for role in roles if db.execute("SELECT pg_has_role(%s,'USAGE')", (role,)).fetchone()[0]]
    namespaces = [name for name, in db.execute("SELECT nspname FROM pg_namespace ORDER BY nspname")]
    objects = [dict(id=dict(kind="database", schema=None, name=database), owner=owner, columns=[])]
    for rel, actor_name, columns in db.execute("""SELECT c.relname,pg_get_userbyid(c.relowner),
        array_agg(a.attname ORDER BY a.attnum) FROM pg_class c JOIN pg_attribute a ON a.attrelid=c.oid
        WHERE relnamespace='public'::regnamespace AND relname='witness_1' AND relkind='r'
        AND a.attnum>0 AND NOT a.attisdropped GROUP BY c.relname,c.relowner"""):
        objects.append(dict(id=dict(kind="table", schema="public", name=rel), owner=actor_name, columns=columns))
    return dict(tables=[], privilegeState=dict(database=database, currentUser=actor, sessionUser=session, roles=roles,
                namespaces=namespaces, usableSchemas=search, searchPath=search, objects=objects, acl=[]),
                maintenanceAccess=dict(superuser=superuser, ownedRoles=memberships, closedRelations=["witness_1"]))


def controls(mode, state):
    if mode == "owner":
        text = "ANALYZE witness_1(witness_1,witness_1)"
        for key in ("maintenanceAccess", "privilegeState"):
            yield text, {k: v for k, v in state.items() if k != key}, "unsupported"
        partial = deepcopy(state)
        partial["maintenanceAccess"]["closedRelations"] = []
        yield text, partial, "unsupported"
        malformed = deepcopy(state)
        malformed["maintenanceAccess"]["ownedRoles"] = []
        yield text, malformed, "invalid"


def observe(db, sql):
    assert db.autocommit
    notices = []

    def record(diag):
        if diag.severity_nonlocalized == "WARNING":
            notices.append(diag.sqlstate)

    db.add_notice_handler(record)
    try:
        db.execute(sql)
        code = "00000"
    except psycopg.Error as exc:
        code = exc.sqlstate
    finally:
        db.remove_notice_handler(record)
    return code, notices


def conditional(doc, table, vacuum, analyze):
    """An ordinary relation may be processed or skipped, depending on authority."""
    target = dict(kind="table", schema="public", name=table)
    work = dict(relation=target, columns=[])
    yes = dict(analyze=analyze, maintenanceWork=[work], skippedMaintenance=[])
    no = dict(analyze=analyze, maintenanceWork=[], skippedMaintenance=[target], warning="01000")
    require(doc["profile"] == "sqlean-pg16-supplied-maintenance-v0.1" and doc["status"] == "valid"
            and doc["assurance"] == "declarative" and doc["evidence"] == "declarative-derivation"
            and doc["outputColumns"] == doc["outputCollations"] == [] and doc["typePrecision"] == "exact"
            and doc["externalConditions"] and doc["catalogUnchanged"] is True
            and {"outputCatalog", "maintenanceWork", "skippedMaintenance", "diagnostic"}.isdisjoint(doc)
            and doc["conditionalMaintenance"] == dict(vacuum=vacuum, ifEligible=yes, otherwise=no), doc)


def compact(i, item, absent):
    doc = item["static"]
    if not absent and i in (4827, 4832):
        conditional(doc, "witness_1", i == 4827, i != 4827)
        return
    contract = doc["staticContract"]
    assert contract["kind"] == "maintenance-target-prerequisites"
    assert contract["command"] == item["ast"]["maintenance"]["command"]
    if absent:
        assert doc["status"] == "invalid" and doc["diagnostic"]["code"] == "maintenance.missing_relation", i
        assert doc["refutation"] == "closed-maintenance-target" and contract["obligations"] == []
        assert contract["resolution"] == "closed-relations" and contract["missingRelation"] == ["witness_1"]
    else:
        assert {"privilegeState", "maintenanceAccess", "owner-or-warning"}.issubset(contract["obligations"])
        assert doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "maintenance.catalog"
    assert "maintenanceWork" not in doc and "skippedMaintenance" not in doc


def compare(i, doc, observed):
    code, warnings = observed
    assert "staticContract" not in doc
    if code != "00000":
        assert doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + code, (i, code, doc)
        assert "maintenanceWork" not in doc and "skippedMaintenance" not in doc
        return
    assert doc["status"] == "valid" and doc["analyze"] == (i != 4827), (i, doc)
    relation = dict(kind="table", schema="public", name="witness_1")
    count = {4855: 2, 4856: 3}.get(i, 1)
    if warnings:
        assert warnings == ["01000"] * count and doc["skippedMaintenance"] == [relation] * count
        assert doc["maintenanceWork"] == []
    else:
        assert i != 4853
        columns = ["witness_1"] if i == 4852 else []
        assert doc["skippedMaintenance"] == []
        assert doc["maintenanceWork"] == [dict(relation=relation, columns=columns)] * count


def run(path, db):
    catalog = probes() + probes(True)
    assert all(catalog[i]["mode"] == "default" for i in IDS)
    sql = [catalog[i]["sql"] for i in IDS]
    left = typed(EXE, path, sql, {"tables": []})
    canonical = [r["canonical"] for r in left]
    pairs = list(zip(IDS, sql, canonical, strict=True))
    authorize(pairs)
    right = typed(EXE, path, canonical, {"tables": [], "rawModeVariables": []})
    for (i, s, _), a, b in zip(pairs, left, right, strict=True):
        assert a["ast"] == b["ast"] and a["static"] == b["static"], i
        compact(i, a, True)
        checked_report(EXE, path, s, a["static"])
    represented = {"tables": [{"name": "witness_1", "columns": [{"name": "witness_1", "type": "int"}]}]}
    present = typed(EXE, path, sql + canonical, represented)
    for i, text, item in zip(IDS * 2, sql + canonical, present, strict=True):
        compact(i, item, False)
        if i in (4827, 4832):
            checked_report(EXE, path, text, item["static"])
    for n, (_, s, _) in enumerate(pairs):
        assert present[n]["static"] == present[n+len(IDS)]["static"], s
    fresh = typed(EXE, path, sql + canonical, None)
    successes = set()
    for mode, conn in scenarios(db):
        state = inventory(conn)
        for text, env, expected in controls(mode, state):
            item, = typed(EXE, path, [text], env)
            assert item["static"]["status"] == expected
        left = typed(EXE, path, sql, state)
        right = typed(EXE, path, canonical, state)
        results = []
        for n, ((i, s, c), a, b) in enumerate(zip(pairs, left, right, strict=True)):
            actual = observe(conn, s)
            assert actual == observe(conn, c) and a["static"] == b["static"], (mode, i)
            compare(i, a["static"], actual)
            if mode == "absent":
                for doc in (fresh[n]["static"], fresh[n+len(IDS)]["static"]):
                    assert doc["status"] == a["static"]["status"] and "staticContract" not in doc, (i, doc)
                    if actual[0] != "00000":
                        assert doc["diagnostic"]["code"] == "postgresql." + actual[0], (i, doc, actual)
            if i in set(IDS):
                checked_report(EXE, path, c, a["static"])
            if actual[0] == "00000":
                successes.add(i)
            results.append((i, actual[0]))
        assert inventory(conn) == state and digest(results) == OUTCOMES[mode], mode
        print("Maintenance", mode, dict(Counter(code for _, code in results)))
    assert successes == set(IDS) - EXCLUDED, successes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        run(Path(tmp) / "schema.json", db)


if __name__ == "__main__":
    main()

