#!/usr/bin/env python3
"""Compare Event trigger grammar pairs against isolated PostgreSQL 16.15 catalogs."""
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
from check_postgresql_production_pairs_cli import probes

IDS = [15, 82, 317, *range(2573, 2578), *range(2579, 2585), *range(2586, 2594)]
PIN = "357d47b3ef1627be7eee24abbc96a2d81518be2498e085eef25de77264fc859c"
EXCLUDED = set(IDS) - {15, 2591, 2592, 2593}
OUTCOMES = {
    "absent": "e0e090d13e64385e8ae51bc1f6e06fefb2dfb2b0f21939c0dd38a0bd99cb2a26",
    "enabled": "ad993f754ea85887c2d8cbbb281a7aa34d39033331c663208d028927f0fd3df7",
    "disabled": "ad993f754ea85887c2d8cbbb281a7aa34d39033331c663208d028927f0fd3df7",
    "observer": "573ac062aa925921b3d203ec226a07f3df51ad18979ddc6b0718d39826654898"
}


def authorize(pairs):
    if digest(pairs) != PIN or [i for i, _, _ in pairs] != IDS:
        raise AssertionError("Unreviewed Event trigger statements")


def scenarios(db):
    yield "absent", db
    with db.transaction(force_rollback=True):
        db.execute("""CREATE ROLE event_observer;
            CREATE FUNCTION public.witness_1() RETURNS event_trigger LANGUAGE plpgsql AS 'BEGIN END';
            CREATE EVENT TRIGGER witness_1 ON ddl_command_end EXECUTE FUNCTION public.witness_1()""")
        yield "enabled", db
        db.execute("ALTER EVENT TRIGGER witness_1 DISABLE")
        yield "disabled", db
        db.execute("SET LOCAL ROLE event_observer")
        yield "observer", db


def inventory(db):
    actor, superuser, search = db.execute("""SELECT current_user,rolsuper,current_schemas(true)
        FROM pg_roles WHERE rolname=current_user""").fetchone()
    funcs = [row for row, in db.execute("""SELECT json_build_object('schema',nspname,'name',proname,
        'eventResult',prorettype='event_trigger'::regtype) FROM pg_proc JOIN pg_namespace n
        ON pronamespace=n.oid WHERE nspname='public' AND pronargs=0 AND proname='witness_1'""")]
    triggers = [row for row, in db.execute("""SELECT json_build_object('name',evtname,
        'owner',pg_get_userbyid(evtowner),'event',evtevent,'filters',coalesce(evttags,'{}'),
        'function',json_build_object('schema',nspname,'name',proname,
        'eventResult',prorettype='event_trigger'::regtype),'mode',CASE evtenabled
        WHEN 'O' THEN 'origin' WHEN 'R' THEN 'replica' WHEN 'A' THEN 'always' ELSE 'disabled' END)
        FROM pg_event_trigger JOIN pg_proc p ON p.oid=evtfoid JOIN pg_namespace n ON n.oid=p.pronamespace""")]
    return dict(tables=[], eventTriggerState=dict(actor=actor, superuser=superuser, searchPath=search,
                usableSchemas=search, functions=funcs, triggers=triggers))


def controls(mode, state):
    if mode == "enabled":
        text = "ALTER EVENT TRIGGER witness_1 DISABLE"
        dup = deepcopy(state)
        rows = dup["eventTriggerState"]["triggers"]
        rows.append(rows[0])
        yield text, dup, "invalid"
        yield text, dict(tables=[], unrelated=[]), "unsupported"


def observe(db, sql):
    with db.transaction(force_rollback=True):
        try:
            db.execute(sql)
        except psycopg.Error as exc:
            return exc.sqlstate, None
        return "00000", inventory(db)


def compact(i, item):
    doc = item["static"]
    spec = doc["staticContract"]
    (op, attrs), = item["ast"]["eventTrigger"]["command"].items()
    assert spec["kind"] == "event-trigger-prerequisites" and spec["operation"] == op
    assert "eventTriggerState" in spec["obligations"] and spec["conditions"]
    assert all(spec[k] == v for k, v in attrs.items())
    assert "outputEventTriggerState" not in doc
    if i in EXCLUDED:
        assert doc["status"] == "invalid" and doc["refutation"] == "all-event-catalogs"
        assert spec["obstruction"] == doc["diagnostic"]["code"] == "event_trigger.event"
    else:
        from check_event_registration_cli import GENERATED
        assert i in GENERATED and doc["status"] == "valid" and doc["externalConditions"]
        registration = doc["eventRegistration"]
        trigger, = registration["before"]["triggers"]
        updated, = registration["after"]["triggers"]
        assert not registration["sqlstate"] and updated == dict(trigger, mode=attrs["mode"])
        assert spec["obstruction"] is None


def compare(i, doc, observed):
    code, after = observed
    assert "staticContract" not in doc
    if code == "00000":
        assert doc["status"] == "valid" and doc["outputEventTriggerState"] == after["eventTriggerState"], (i, doc)
    else:
        assert doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + code, (i, code, doc)
        assert "outputEventTriggerState" not in doc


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
        compact(i, a)
        checked_report(EXE, path, s, a["static"])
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
            if i in {15, 82, 317, 2589, 2591, 2592, 2593}:
                checked_report(EXE, path, c, a["static"])
            if actual[0] == "00000":
                successes.add(i)
            results.append((i, actual[0]))
        assert inventory(conn) == state and digest(results) == OUTCOMES[mode], mode
        print("Event trigger", mode, dict(Counter(code for _, code in results)))
    assert successes == set(IDS) - EXCLUDED, successes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        run(Path(tmp) / "schema.json", db)


if __name__ == "__main__":
    main()

