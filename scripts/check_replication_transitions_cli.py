#!/usr/bin/env python3
"""Replay catalog-local publication and subscription edits on isolated PostgreSQL 16.15."""
from functools import cache
import json
from pathlib import Path

import initial_local_inputs
from check_definition_prerequisites_cli import code, paired
from check_postgresql_grammar_cli import require
from transition_replay import changed_inputs, execute, replay, verdict


INDICES = [
    539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 550, 551, 552, 581, 582, 621, 622, 626, 628, 629,
    631, 634, 635, 647, 650, 653, 659, 886, 887, 889, 890, 892, 893, 895, 896, 897, 900, 904, 906, 907,
    908, 909, 910, 912, 913, 914, 915, 916, 918, 919, 921, 922, 924, 925, 926, 929, 4430, 4431, 4433,
    4434, 4440, 4441, 4442, 4443, 4444, 4445, 4446, 4447, 4448, 4450, 4451, 4452, 4453, 4455, 4456, 4458,
    4465, 4466, 4467, 4469, 4476, 4477, 4478, 4479, 4480, 4481, 4483, 4487, 4491, 4506, 4508, 4512, 4513,
    5111, 5112, 5113, 5115, 5116, 5118, 5119, 5121, 5123, 5124, 5126, 5131, 5140, 5142, 5144, 9514, 9515,
    9516, 9517, 9518, 9519,
]
GENERATED = [
    42, 70, 98, 255, 256, 257, 258, 259, 302, 354, 4546, 4547, 4548, 4564, 4584, 4585, 4586, 4587,
]
ERRORS = {
    "08006": [5144],
    "22023": [4487],
    "3F000": [539, 542, 545, 4446, 4448, 4481, 4512, 4513],
    "42704": [544, 628, 650],
    "42710": [540, 659, 889],
    "42P17": [893, 896],
    "55000": [897, 900, 918, 924, 925],
}
GENERATED_ERRORS = {
    "3F000": [4546, 4547, 4548],
    "42710": [4564],
    "42P17": [257],
    "55000": [42, 255, 256, 258],
}
PAIRS = "224691d31ae7b917020014f5b72586c47c90334e1ea19fb1837b5d06b657883e"
TREES = "690756f27ea5bd3e81e4663c0eabdeb3e38fc612591781240303062a1651cf60"
PRIOR = "3ddb036be86edef991c961ea2795ffc9ad697cca3f5af31eafcb9ee3f150c2de"
NATIVE = "633918236ef33fdc5b7cedb915667477ecc9a9994a10a8caca33e7b4423fe1d7"
SCHEMAS = ("sch1", "sch2", "pub_test", "testpub_rf_schema2", "pubme", "pubme2", "addr_nsp",
           "CURRENT_SCHEMA", "alter1", "alter2", "pub_test2", "pub_test1", "testpub_rf_schema1")
NAMESPACES = ["information_schema", "pg_catalog", "pg_toast", "public", *SCHEMAS]


def seed(db, op, args):
    from psycopg import sql
    for name in SCHEMAS:
        db.execute(sql.SQL("CREATE SCHEMA {}").format(sql.Identifier(name)))
    require(db.execute("""SELECT array_agg(nspname::text ORDER BY nspname), current_schema(),
                          current_schemas(true) FROM pg_namespace""").fetchone() ==
            (sorted(NAMESPACES), "public", ["pg_catalog", "public"]), "schema premise changed")
    target = sql.Identifier(args["name"])
    if op in ("publicationOptions", "publicationMembers"):
        db.execute(sql.SQL("CREATE PUBLICATION {} FOR TABLES IN SCHEMA public,pub_test1").format(target))
    if op.startswith("subscription") and op != "subscriptionCreate":
        db.execute(sql.SQL("CREATE SUBSCRIPTION {} CONNECTION 'dbname=offline' "
                           "PUBLICATION testpub1,testpub2,remote WITH (connect=false,slot_name=NONE)").format(target))


def catalog(db, connection):
    pubs = db.execute("""
        SELECT json_build_object('name',p.pubname,'owner',pg_get_userbyid(p.pubowner),
          'allTables',p.puballtables,'insert',p.pubinsert,'update',p.pubupdate,
          'delete',p.pubdelete,'truncate',p.pubtruncate,'viaRoot',p.pubviaroot,
          'schemas',ARRAY(SELECT nspname FROM pg_publication_namespace m JOIN pg_namespace n
                          ON n.oid=m.pnnspid WHERE m.pnpubid=p.oid ORDER BY nspname),
          'members',ARRAY(SELECT prrelid FROM pg_publication_rel WHERE prpubid=p.oid))
        FROM pg_publication p""").fetchall()
    subs = db.execute("""
        SELECT json_build_object('name',s.subname,'owner',pg_get_userbyid(s.subowner),
          'publications',s.subpublications,'slotName',s.subslotname,'enabled',s.subenabled,'binary',s.subbinary,
          'passwordRequired',s.subpasswordrequired,'synchronousCommit',s.subsynccommit,
          'wal',json_build_object('skip',pg_wal_lsn_diff(s.subskiplsn,'0/0'),
             'origin',coalesce(pg_wal_lsn_diff(pg_replication_origin_progress(o.roname,false),'0/0'),0)),
          'syncing',EXISTS(SELECT FROM pg_subscription_rel sr WHERE sr.srsubid=s.oid),
          'localOptions',json_build_object('origin',s.suborigin,'streaming',
             CASE s.substream WHEN 't' THEN 'on' WHEN 'f' THEN 'off' WHEN 'p' THEN 'parallel' END,
             'twoPhase',CASE s.subtwophasestate WHEN 'd' THEN 'disabled' WHEN 'p' THEN 'pending' WHEN 'e' THEN 'enabled' END,
             'disableOnError',s.subdisableonerr,'runAsOwner',s.subrunasowner)), s.subconninfo = %s
        FROM pg_subscription s JOIN pg_replication_origin o ON o.roname='pg_'||s.oid::text
        WHERE s.subdbid=(SELECT oid FROM pg_database WHERE datname=current_database())""", (connection,)).fetchall()
    require(db.execute("""SELECT NOT EXISTS (SELECT FROM pg_replication_slots)
        AND NOT EXISTS (SELECT FROM pg_stat_subscription WHERE pid IS NOT NULL)
        AND (SELECT count(*) FROM pg_subscription)=%s AND (SELECT count(*) FROM pg_replication_origin)=%s""",
                       (len(subs), len(subs))).fetchone()[0], "unexpected worker, slot or replication origin")
    require(all(ok and not s["enabled"] and not s["syncing"] for s, ok in subs), "connection or worker drift")
    return dict(publications=[p for p, in pubs], subscriptions=[s for s, _ in subs])


@cache
def invalid_port(bins):
    kind = "CreateSubscriptionStmt"
    src, form, code, _ = initial_local_inputs.PAIRS[kind]
    record = dict(nativeNodeOrState=kind, sql=src, canonical=form,
                  emptyCatalogContract=dict(profile=initial_local_inputs.PROFILE,
                                            status="invalid", code="postgresql." + code))
    return initial_local_inputs.replay([bins / "psql"], record)


def observe(db, ast, query):
    (op, args), = ast["replicationDDL"]["command"].items()
    if op == "subscriptionCreate" and args["connection"] == "port=-1":
        src, form, *_ = initial_local_inputs.PAIRS["CreateSubscriptionStmt"]
        require(query in (src, form), "unexpected invalid-port spelling")
        bins = db.execute("SELECT setting FROM pg_config WHERE name='BINDIR'").fetchone()[0]
        empty = catalog(db, None)
        state = invalid_port(Path(bins))[(src, form).index(query)]["sqlstate"]
        return dict(before=empty, state=state, after=empty, connectionChanged=False)
    if op == "subscriptionCreate":
        require(any(o["name"] == "connect" and o["value"] == "false" for o in args["options"]),
                "publisher contact excluded")
    with db.transaction(force_rollback=True):
        seed(db, op, args)
        before = catalog(db, "dbname=offline")
        require(all(s["slotName"] is None for s in before["subscriptions"]), "subscription must be slotless")
        state = execute(db, query)
        conn = args.get("connection", "dbname=offline") if state == "00000" else "dbname=offline"
        after = catalog(db, conn)
        # Both inventories contain at most one row. Compare the stored value
        # against the seeded one without emitting connection strings.
        changed = (len(before["subscriptions"]) != len(after["subscriptions"]) or
                   db.execute("SELECT EXISTS (SELECT FROM pg_subscription "
                              "WHERE subconninfo <> 'dbname=offline')").fetchone()[0])
        require(state == "00000" or (before == after and not changed), "failed edit changed the inventory")
        return dict(before=before, state=state, after=after, connectionChanged=changed)


def previous(row):
    reason = dict(code="replication.catalog", message="Supply the local publication and subscription catalog")
    return dict(assurance="declarative", diagnostic=reason, evidence="none", profile=row["profile"],
                staticContract=row["staticContract"], status="unsupported")


def changed():
    return changed_inputs(INDICES, ERRORS)


def check_decision(row, state):
    effect = row["replicationTransition"]
    require((row["status"], code(row)) == verdict(state) and row["externalConditions"]
            and (effect["sqlstate"] or "00000") == state and "outputReplicationState" not in row
            and row["staticContract"]["obstruction"] is None and "refutation" not in row, row)
    same = effect["before"] == effect["after"] and not effect["connectionChanged"]
    if state == "00000":
        require(row.get("catalogUnchanged", False) == same, row)
    else:
        require(same, "failed transition changed the inventory")


def generated(i, row):
    require(i in GENERATED, i)
    check_decision(row, next((state for state, ids in GENERATED_ERRORS.items() if i in ids), "00000"))


def inspect(row, native):
    check_decision(row, native["state"])
    effect = row["replicationTransition"]
    require(effect["before"] == native["before"] and effect["after"] == native["after"]
            and effect["schemas"] == NAMESPACES and effect["connectionChanged"] == native["connectionChanged"],
            (effect, native))
    require("regress_fakepassword" not in json.dumps(row), "connection text in static evidence")


def controls(args, db, path):
    require(catalog(db, None) == dict(publications=[], subscriptions=[]), "escaped rollback")
    # These commands only reach the static checker. Do not attempt a connection.
    queries = ["CREATE SUBSCRIPTION candidate CONNECTION 'dbname=publisher' PUBLICATION example",
               "CREATE SUBSCRIPTION candidate CONNECTION 'host=other' PUBLICATION example WITH (connect=false)",
               "ALTER SUBSCRIPTION candidate CONNECTION 'host=other'",
               "ALTER SUBSCRIPTION candidate SET (run_as_owner=true,streaming=parallel)"]
    queries.extend(["CREATE SUBSCRIPTION candidate CONNECTION 'host=a port=1' PUBLICATION example WITH (connect=false)",
                    "CREATE SUBSCRIPTION candidate CONNECTION 'port=65536' PUBLICATION example WITH (connect=false)"])
    _, rows = paired(args.binary, path, {"tables": []}, queries)
    require(rows[0]["stage"] == "publisher-connection" and "subscriptionRequest" in rows[0]
            and "outputReplicationState" not in rows[0] and "replicationTransition" not in rows[0], rows[0])
    check_decision(rows[1], "00000")
    if args.baseline:
        require(all(r == previous(r) for r in rows[2:]), "unexpected baseline registration")
    else:
        # ALTER cannot infer an existing subscription in the empty initial
        # catalog. Disconnected CREATE parses keywords without opening a port.
        expected = [("subscription-connection", "42704", []), ("subscription-options", "42704", []),
                    ("detached-subscription", "00000", ["host", "port"]),
                    ("detached-subscription", "00000", ["port"])]
        for row, (rule, state, keys) in zip(rows[2:], expected, strict=True):
            fact = row["publisherAnalysis"]
            require(row["profile"] == "sqlean-pg16-stock-publisher-analysis-v0.1"
                    and row["priorDiagnostic"] == previous(row)["diagnostic"]
                    and "replicationState" in row["staticContract"]["obligations"] and row["externalConditions"]
                    and (fact["rule"], fact["sqlstate"], fact["connectionKeys"]) == (rule, state, keys)
                    and (row["status"], code(row)) == verdict(state) and "replicationTransition" not in row,
                    "wrong initial subscription rule")
            if state == "00000":
                sub = fact["effect"]
                require(row["catalogUnchanged"] is False and sub["name"] == sub["slotName"] == "candidate"
                        and not sub["enabled"] and not sub["syncing"] and sub["publications"] == ["example"],
                        "detached subscription effect")
            else:
                require(fact["effect"] is None and "catalogUnchanged" not in row, "unexpected subscription change")
        _, richer = paired(args.binary, path, dict(tables=[], rawModeVariables=["v"]), queries[2:])
        require(all(r["status"] == "unsupported" and code(r) == "replication.catalog"
                    and "publisherAnalysis" not in r for r in richer), "stock replication escaped profile")
    _, rows = paired(args.binary, path, {"tables": [], "extra": True}, queries[:2])
    require(all("subscriptionRequest" not in r and "replicationTransition" not in r for r in rows),
            "extra metadata ignored")
    for env in [dict(tables=[dict(name="u", columns=[dict(name="c", type="int")])]),
                dict(tables=[], rawModeVariables=["x"]), dict(tables=[], extra=True), dict(tables=[], replicationState={})]:
        _, rows = paired(args.binary, path, env, ["CREATE PUBLICATION p", "ALTER SUBSCRIPTION s ENABLE"])
        require(all("replicationTransition" not in r and r["status"] != "valid" for r in rows),
                "supplied metadata discarded")
    known = dict(actor="sqlean_test", database="postgres", superuser=True, databaseCreate=True,
                 mayCreateSubscription=True, ownedRoles=["sqlean_test"], schemas=["public"],
                 usableSchemas=["public"], searchPath=["public"], currentSchema="public",
                 relations=[], publications=[], subscriptions=[])
    _, rows = paired(args.binary, path, dict(tables=[], replicationState=known),
                     ["ALTER PUBLICATION p ADD TABLES IN SCHEMA public", "DROP SUBSCRIPTION s"])
    require(all(r["status"] == "invalid" and code(r) == "postgresql.42704" and "replicationTransition" not in r
                for r in rows), "missing supplied target silently created")


if __name__ == "__main__":
    replay(__doc__, INDICES, GENERATED, (PAIRS, TREES, PRIOR, NATIVE), previous, changed(),
           observe, inspect, controls)
