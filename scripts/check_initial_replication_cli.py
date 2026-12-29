#!/usr/bin/env python3
"""Compare PG16.15 publication and local subscription decisions.

Only the pinned statements below and the separately reviewed corpus can reach
Execute. Roll back every operation except independently rejected libpq
syntax, which PostgreSQL checks only outside a transaction block.
"""
import argparse
from contextlib import nullcontext
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_replication_cli import PROFILE, sorted_inventory


NODES = {"CreatePublicationStmt", "AlterPublicationStmt", "CreateSubscriptionStmt",
         "AlterSubscriptionStmt", "DropSubscriptionStmt"}
# Both spellings of 241 publication and subscription lookup commands,
# plus 22 password-free CREATEs with an explicit false connect option.
REVIEWED = "da79d2739e3c737d2806392bfa5b729bdc89ab85bbfe29737d71c15086b71395"
# Five conflicting slot options, three malformed connection strings,
# and one explicitly disconnected, synthetic upstream regression fixture.
LOCAL_REVIEWED = "f5b929da9f16c4f62f7a5d0edc572fdae04ae1376a905ec66608d7f5011ea016"
INITIAL = "01644f3ea09a46d98dc3ea621804ec13216e01b5abc6be6b6429a3bb21e43de2"
_authorized = {}


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def fingerprint(state):
    return sha(json.dumps(state, sort_keys=True, separators=(",", ":")))


def is_replication(row):
    return row["nativeNodeOrState"] in NODES and row["emptyCatalogContract"]["profile"] == PROFILE


def disconnected(text):
    return (bool(re.match(r"""(?i)\s*CREATE\s+SUBSCRIPTION\s+"?\w+"?\s+CONNECTION\s+'(?:dbname=[A-Za-z0-9_-]+)?'\s+PUBLICATION\b""", text))
            and bool(re.search(r"""(?i)[(,]\s*"?connect"?\s*=\s*'?false'?\s*[,)]""", text))
            and not re.search(r"(?i)\bpassword\b|[;\\]", text.strip().removesuffix(";")))


def local_mode(text):
    """Recognize only reviewed options that cannot contact a publisher.

    The ordinary disconnected cases retain their original independent pin.
    Additional syntax errors must match both before execution and in evidence.
    """
    m = re.fullmatch(r"""CREATE SUBSCRIPTION ("?)[a-z_0-9]+\1 CONNECTION '([^'\\;]*)' PUBLICATION """
                     r'("?)[a-z_0-9]+\3(?: WITH \(([^();\\]+)\))?;?', text)
    if not m:
        return None
    info, opts = m[2], m[4]
    if info in {"testconn", "i_dont_exist=param", "bad_keyword", "bad_keyword=value"}:
        if opts in (None, "create_slot", '"create_slot"'):
            return "malformed"
        return None
    if info in {"dbname=regress_doesnotexist password=regress_fakepassword",
                "dbname=missing password=synthetic_only"}:
        if opts in ("connect = false", "connect=false", "\"connect\" = 'false'"):
            return "synthetic"
        return None
    if not opts or not re.fullmatch(r"dbname=[a-z_0-9]+", info):
        return None
    options = {}
    for opt in opts.split(","):
        match = re.fullmatch(r"""\s*("?)(slot_name|enabled|create_slot)\1\s*=\s*('?)(NONE|none|false|true)\3""", opt)
        if not match or match[2] in options:
            return None
        key, value = match[2], match[4].lower()
        if (key == "slot_name") != (value == "none"):
            return None
        options[key] = value
    if options.get("slot_name") == "none" and any(options.get(k) != "false" for k in ("enabled", "create_slot")):
        return "slot-conflict"
    return None


def check_malformed(conn, text):
    """libpq parses the literal independently and makes no connection.

    CREATE SUBSCRIPTION with create_slot=true would return 25001 inside
    BEGIN. Only these independently rejected strings can run top level.
    """
    import psycopg
    from psycopg.conninfo import conninfo_to_dict
    require(local_mode(text) == "malformed" and conn.autocommit and conn.info.transaction_status == 0 and
            conn.info.server_version == 160015 and Path(conn.info.host).is_absolute() and
            Path(conn.info.host).parent.name.startswith("sqlean-pg-") and
            conn.execute("SHOW listen_addresses").fetchone() == ("",), "expected private idle PG16.15")
    try:
        conninfo_to_dict(text.split("'")[1])
    except psycopg.ProgrammingError:
        return
    raise AssertionError("well-formed connection info cannot reach standalone dispatch")


def authorize(rows):
    _authorized.clear()
    pairs, local = [], []
    for row in rows:
        if row["native"] != "accepted" or not is_replication(row):
            continue
        node, source, canonical = row["nativeNodeOrState"], row["sql"], row["canonical"]
        if node == "CreateSubscriptionStmt" and not (disconnected(source) and disconnected(canonical)):
            mode = local_mode(source)
            if mode and mode == local_mode(canonical):
                contract = row["emptyCatalogContract"]
                require(contract["status"] == "valid" if mode == "synthetic" else
                        contract["status"] == "invalid" and contract["code"] == "postgresql.42601",
                        "unexpected local subscription decision")
                local.append((node, source, canonical))
                continue
            require(row["emptyCatalogContract"]["status"] == "unsupported",
                    "connected or sensitive subscription requires separate evidence")
            continue
        pairs.append((node, source, canonical))
    reviewed = sorted((node, sha(q), sha(c)) for node, q, c in pairs)
    require(len(pairs) == 263 and sha(json.dumps(reviewed)) == REVIEWED, "unreviewed replication command")
    additional = sorted((node, sha(q), sha(c)) for node, q, c in local)
    require(len(local) == 9 and sha(json.dumps(additional)) == LOCAL_REVIEWED, "changed local subscription probes")
    _authorized.update((text, node) for node, q, c in pairs + local for text in (q, c))


def initial(conn):
    require(conn.autocommit and conn.info.server_version == 160015, "expected a private PG 16.15 cluster")
    clean, state = conn.execute("""
      WITH ns AS (SELECT nspname, oid FROM pg_namespace
                  WHERE nspname !~ '^pg_(toast_)?temp_[0-9]+$')
      SELECT current_user='sqlean_test' AND current_database()='postgres'
         AND current_schema()='public' AND current_setting('wal_level')='replica'
         AND NOT EXISTS (SELECT FROM pg_publication) AND NOT EXISTS (SELECT FROM pg_subscription)
         AND NOT EXISTS (SELECT FROM pg_replication_origin) AND NOT EXISTS (SELECT FROM pg_replication_slots)
         AND NOT EXISTS (SELECT FROM pg_stat_subscription WHERE pid IS NOT NULL)
         AND NOT EXISTS (SELECT FROM pg_event_trigger)
         AND NOT EXISTS (SELECT FROM pg_class WHERE relnamespace='public'::regnamespace
                                                  OR relnamespace=pg_my_temp_schema()),
         json_build_object('actor',current_user,'database',current_database(),
           'superuser',(SELECT rolsuper FROM pg_roles WHERE rolname=current_user),
           'databaseCreate',has_database_privilege(current_database(),'CREATE'),
           'mayCreateSubscription',pg_has_role('pg_create_subscription','USAGE'),
           'ownedRoles',(SELECT json_agg(rolname ORDER BY rolname) FROM pg_roles WHERE pg_has_role(oid,'USAGE')),
           'schemas',(SELECT json_agg(nspname ORDER BY nspname) FROM ns),
           'usableSchemas',(SELECT json_agg(nspname ORDER BY nspname) FROM ns WHERE has_schema_privilege(oid,'USAGE')),
           'currentSchema',current_schema(),
           'searchPath',(SELECT json_agg(n ORDER BY i) FROM unnest(current_schemas(true)) WITH ORDINALITY s(n,i)
                         WHERE n IN (SELECT nspname FROM ns)),
           'relations','[]'::json, 'subscriptions','[]'::json, 'publications','[]'::json)""").fetchone()
    require(clean and fingerprint(state) == INITIAL, "dirty replication inventory")
    return state


def inventory(conn, before, text, *, expected_connection=None):
    """Read the catalog inside the rollback transaction, including the local origin."""
    publications = conn.execute("""
        SELECT json_build_object('name',p.pubname,'owner',pg_get_userbyid(p.pubowner),
          'allTables',p.puballtables,'insert',p.pubinsert,'update',p.pubupdate,
          'delete',p.pubdelete,'truncate',p.pubtruncate,'viaRoot',p.pubviaroot,
          'schemas',ARRAY(SELECT nspname FROM pg_publication_namespace m JOIN pg_namespace n
                          ON n.oid=m.pnnspid WHERE m.pnpubid=p.oid ORDER BY nspname),
          'members',ARRAY(SELECT prrelid FROM pg_publication_rel WHERE prpubid=p.oid))
        FROM pg_publication p""").fetchall()
    subscriptions = conn.execute("""
        SELECT json_build_object('name',s.subname,'owner',pg_get_userbyid(s.subowner),
          'connection',s.subconninfo,'publications',s.subpublications,
          'slotName',s.subslotname,'enabled',s.subenabled,'binary',s.subbinary,
          'passwordRequired',s.subpasswordrequired,
          'wal',json_build_object('skip',pg_wal_lsn_diff(s.subskiplsn,'0/0'),
             'origin',coalesce(pg_wal_lsn_diff(pg_replication_origin_progress(o.roname,false),'0/0'),0)),
          'syncing',EXISTS(SELECT FROM pg_subscription_rel sr WHERE sr.srsubid=s.oid),
          'localOptions',json_build_object('origin',s.suborigin,'streaming',
             CASE s.substream WHEN 't' THEN 'on' WHEN 'f' THEN 'off' WHEN 'p' THEN 'parallel' END,
             'twoPhase',CASE s.subtwophasestate WHEN 'd' THEN 'disabled' WHEN 'p' THEN 'pending' WHEN 'e' THEN 'enabled' END,
             'disableOnError',s.subdisableonerr,'runAsOwner',s.subrunasowner))
        FROM pg_subscription s JOIN pg_replication_origin o ON o.roname='pg_'||s.oid::text
        WHERE s.subdbid=(SELECT oid FROM pg_database WHERE datname=current_database())""").fetchall()
    for sub, in subscriptions:
        # The separate subscription-options driver pins disabled endpoint
        # pairs before execution. Check the stored bytes here as well.
        if expected_connection is not None:
            require(sub["connection"] == expected_connection, "changed connection text")
        else:
            require(disconnected(text) or local_mode(text) == "synthetic", "unexpected subscription form")
        require(not sub["enabled"] and not sub["syncing"], "active subscription")
        if not re.search(r"(?i)\b(origin|streaming|two_phase|disable_on_error|password_required|run_as_owner)\b", text):
            require(sub.pop("localOptions") == {"origin": "any", "streaming": "off", "twoPhase": "disabled",
                                                "disableOnError": False, "runAsOwner": False},
                    "changed PG16 subscription defaults")
    require(conn.execute("""SELECT NOT EXISTS (SELECT FROM pg_replication_slots)
        AND NOT EXISTS (SELECT FROM pg_stat_subscription WHERE pid IS NOT NULL)
        AND (SELECT count(*) FROM pg_subscription)=%s AND (SELECT count(*) FROM pg_replication_origin)=%s""",
                         (len(subscriptions), len(subscriptions))).fetchone()[0], "unexpected worker, slot or origin")
    return sorted_inventory({**before, "publications": [p for p, in publications],
                             "subscriptions": [s for s, in subscriptions]})


def expected_receipt(node, state):
    if state != "00000":
        return {"sqlstate": state, "changed": False, "notices": []}
    notices = {"CreatePublicationStmt": ["wal-level"], "CreateSubscriptionStmt": ["disconnected"],
               "DropSubscriptionStmt": ["missing"]}
    return {"sqlstate": state, "changed": node != "DropSubscriptionStmt", "notices": notices[node]}


def probe(conn, text, contract, expected):
    import psycopg
    node = _authorized.get(text)
    require(node in NODES and contract["profile"] == PROFILE, "unreviewed replication statement")
    mode = local_mode(text) if node == "CreateSubscriptionStmt" else None
    require(node != "CreateSubscriptionStmt" or disconnected(text) or
            (mode == "synthetic" and expected == "00000") or
            (mode in ("malformed", "slot-conflict") and expected == "42601"), "connection attempts are excluded")
    if mode in ("malformed", "slot-conflict"):
        require(contract["status"] == "invalid" and contract["diagnostic"]["code"] == "postgresql.42601",
                "expected local subscription rejection")
    before = initial(conn)
    notices = []

    def notice(d):
        if d.severity_nonlocalized == "WARNING" and d.sqlstate == "55000" and "wal_level" in d.message_primary:
            notices.append("wal-level")
        elif d.severity_nonlocalized == "WARNING" and d.sqlstate == "01000" and d.message_primary == "subscription was created, but is not connected":
            notices.append("disconnected")
        elif d.severity_nonlocalized == "NOTICE" and d.sqlstate == "00000" and d.message_primary.endswith("does not exist, skipping"):
            notices.append("missing")
        else:
            notices.append("unexpected")

    conn.add_notice_handler(notice)
    try:
        if mode == "malformed":
            check_malformed(conn, text)
        with nullcontext() if mode == "malformed" else conn.transaction(force_rollback=True):
            if mode != "malformed":
                conn.execute("SET LOCAL statement_timeout='3s'")
            try:
                conn.execute(text, prepare=True)
            except psycopg.Error as exc:
                require(exc.sqlstate == expected and contract["status"] == "invalid"
                        and contract["diagnostic"]["code"] == "postgresql." + expected,
                        ("unexpected replication refusal", sha(text), expected, exc.sqlstate))
                if mode == "malformed":
                    require(exc.diag.message_primary.startswith("invalid connection string syntax:"),
                            "expected local libpq syntax failure")
                elif mode == "slot-conflict":
                    require("slot_name = NONE" in exc.diag.message_primary, "expected local slot option conflict")
                after = before
            else:
                require(expected == "00000" and contract["status"] == "valid"
                        and contract["outputColumns"] == [] and contract["outputCollations"] == [],
                        ("unexpected replication success", sha(text)))
                after = inventory(conn, before, text)
                require(sorted_inventory(contract["outputReplicationState"]) == after
                        and contract.get("catalogUnchanged", False) is (before == after),
                        ("wrong local replication successor", sha(text)))
    finally:
        conn.remove_notice_handler(notice)
    require(initial(conn) == before, "replication transaction escaped rollback")
    info = {"sqlstate": expected, "changed": before != after, "notices": notices}
    require(info == expected_receipt(node, expected), ("unexpected replication notice", sha(text), info))
    return {"replication": {**info, "beforeSha256": INITIAL, "afterSha256": fingerprint(after)}}


def validate(receipt, row):
    state = receipt["sourceSqlstate"]
    node = row["nativeNodeOrState"]
    info = dict(receipt.get("replication", {}))
    after = info.pop("afterSha256", "")
    require(info.pop("beforeSha256", "") == INITIAL and re.fullmatch("[a-f0-9]{64}", after)
            and info.get("changed") is (after != INITIAL), "malformed replication catalog evidence")
    require(is_replication(row) and info == expected_receipt(node, state),
            "changed replication receipt")
    if node == "CreateSubscriptionStmt":
        mode = local_mode(row["sql"])
        if mode:
            require(mode == local_mode(row["canonical"]) and state == ("00000" if mode == "synthetic" else "42601"),
                    "changed local subscription observation")
            if mode == "synthetic":
                stored = ("a49f36f54312dcc9899f4c6b973fe8144f01040b9ab46bdcee68151cd2ae49a6"
                          if "synthetic_only" in row["sql"] else
                          "e0d2e9fdba90eb5467c93d226322a3c2b5b9966b5a12d04df78c0b9c7a6f53f1")
                require(after == stored, "changed local disconnected subscription")
        else:
            require(disconnected(row["sql"]) and disconnected(row["canonical"]), "unreviewed subscription receipt")


# Both spellings are literal reviewed inputs. The contract-only boundary cases
# below never reach a backend.
CASES = [
    ("CreateSubscriptionStmt", "42601",
     "CREATE SUBSCRIPTION demo CONNECTION 'bad_keyword' PUBLICATION remote",
     """CREATE SUBSCRIPTION "demo" CONNECTION 'bad_keyword' PUBLICATION "remote";"""),
    ("CreateSubscriptionStmt", "42601",
     "CREATE SUBSCRIPTION demo CONNECTION 'bad_keyword=value' PUBLICATION remote WITH (create_slot)",
     """CREATE SUBSCRIPTION "demo" CONNECTION 'bad_keyword=value' PUBLICATION "remote" WITH ("create_slot");"""),
    ("CreateSubscriptionStmt", "42601",
     "CREATE SUBSCRIPTION demo CONNECTION 'dbname=missing' PUBLICATION remote WITH (slot_name=none)",
     """CREATE SUBSCRIPTION "demo" CONNECTION 'dbname=missing' PUBLICATION "remote" WITH ("slot_name" = 'none');"""),
    ("CreateSubscriptionStmt", "42601",
     "CREATE SUBSCRIPTION demo CONNECTION 'dbname=missing' PUBLICATION remote WITH (enabled=false,slot_name=none)",
     """CREATE SUBSCRIPTION "demo" CONNECTION 'dbname=missing' PUBLICATION "remote" WITH ("enabled" = 'false', "slot_name" = 'none');"""),
    ("CreateSubscriptionStmt", "42601",
     "CREATE SUBSCRIPTION demo CONNECTION 'dbname=missing' PUBLICATION remote WITH (create_slot=false,slot_name=none)",
     """CREATE SUBSCRIPTION "demo" CONNECTION 'dbname=missing' PUBLICATION "remote" WITH ("create_slot" = 'false', "slot_name" = 'none');"""),
    ("CreateSubscriptionStmt", "42601",
     "CREATE SUBSCRIPTION demo CONNECTION 'dbname=missing' PUBLICATION remote WITH (enabled=false,create_slot=true,slot_name=none)",
     """CREATE SUBSCRIPTION "demo" CONNECTION 'dbname=missing' PUBLICATION "remote" WITH ("enabled" = 'false', "create_slot" = 'true', "slot_name" = 'none');"""),
    ("CreateSubscriptionStmt", "00000",
     "CREATE SUBSCRIPTION demo CONNECTION 'dbname=missing password=synthetic_only' PUBLICATION remote WITH (connect=false)",
     """CREATE SUBSCRIPTION "demo" CONNECTION 'dbname=missing password=synthetic_only' PUBLICATION "remote" WITH ("connect" = 'false');"""),
    ("CreatePublicationStmt", "00000", "CREATE PUBLICATION demo",
     'CREATE PUBLICATION "demo";'),
    ("CreatePublicationStmt", "00000", "CREATE PUBLICATION demo FOR TABLES IN SCHEMA CURRENT_SCHEMA",
     'CREATE PUBLICATION "demo" FOR TABLES IN SCHEMA CURRENT_SCHEMA;'),
    ("CreatePublicationStmt", "3F000", "CREATE PUBLICATION demo FOR TABLE missing, TABLES IN SCHEMA gone",
     'CREATE PUBLICATION "demo" FOR TABLE "missing", TABLES IN SCHEMA "gone";'),
    ("CreatePublicationStmt", "42P01", "CREATE PUBLICATION demo FOR TABLE public.missing",
     'CREATE PUBLICATION "demo" FOR TABLE "public"."missing";'),
    ("CreatePublicationStmt", "22023", "CREATE PUBLICATION demo FOR TABLE pg_class",
     'CREATE PUBLICATION "demo" FOR TABLE "pg_class";'),
    ("CreatePublicationStmt", "22023", "CREATE PUBLICATION demo FOR TABLES IN SCHEMA pg_catalog",
     'CREATE PUBLICATION "demo" FOR TABLES IN SCHEMA "pg_catalog";'),
    ("CreatePublicationStmt", "42601", "CREATE PUBLICATION demo WITH (unknown_option)",
     'CREATE PUBLICATION "demo" WITH ("unknown_option");'),
    ("AlterPublicationStmt", "42704", "ALTER PUBLICATION demo ADD TABLE missing",
     'ALTER PUBLICATION "demo" ADD TABLE "missing";'),
    ("AlterSubscriptionStmt", "42704", "ALTER SUBSCRIPTION demo REFRESH PUBLICATION",
     'ALTER SUBSCRIPTION "demo" REFRESH PUBLICATION;'),
    ("DropSubscriptionStmt", "00000", "DROP SUBSCRIPTION IF EXISTS demo",
     'DROP SUBSCRIPTION IF EXISTS "demo";'),
    ("DropSubscriptionStmt", "42704", "DROP SUBSCRIPTION demo",
     'DROP SUBSCRIPTION "demo";'),
    ("CreateSubscriptionStmt", "00000",
     "CREATE SUBSCRIPTION demo CONNECTION '' PUBLICATION remote WITH (connect=false, slot_name=NONE)",
     """CREATE SUBSCRIPTION "demo" CONNECTION '' PUBLICATION "remote" WITH ("connect" = 'false', "slot_name" = 'none');"""),
    ("CreateSubscriptionStmt", "00000",
     "CREATE SUBSCRIPTION demo CONNECTION '' PUBLICATION remote WITH (connect=false, streaming=parallel, two_phase=true)",
     """CREATE SUBSCRIPTION "demo" CONNECTION '' PUBLICATION "remote" WITH ("connect" = 'false', "streaming" = 'parallel', "two_phase" = 'true');"""),
    ("CreateSubscriptionStmt", "22023",
     "CREATE SUBSCRIPTION demo CONNECTION '' PUBLICATION remote WITH (connect=false, origin=other)",
     """CREATE SUBSCRIPTION "demo" CONNECTION '' PUBLICATION "remote" WITH ("connect" = 'false', "origin" = 'other');"""),
    ("CreateSubscriptionStmt", "42601",
     "CREATE SUBSCRIPTION demo CONNECTION '' PUBLICATION remote WITH (connect=false, enabled=true)",
     """CREATE SUBSCRIPTION "demo" CONNECTION '' PUBLICATION "remote" WITH ("connect" = 'false', "enabled" = 'true');"""),
    ("CreateSubscriptionStmt", "42601",
     "CREATE SUBSCRIPTION demo CONNECTION '' PUBLICATION a, a WITH (connect=false, binary=wrong)",
     """CREATE SUBSCRIPTION "demo" CONNECTION '' PUBLICATION "a", "a" WITH ("connect" = 'false', "binary" = 'wrong');"""),
]


def typed(binary, text, schema=None, node="replicationDDL"):
    args = [binary, "--postgres-typed"]
    if schema:
        args.extend(["--schema", schema])
    proc = subprocess.run(args, input=text, text=True, timeout=30, capture_output=True, check=True)
    item, = json.loads(proc.stdout)["statements"]
    require(node in item["ast"], "wrong typed constructor")
    return item["static"], item["canonical"]


def controls(conn, binary, path):
    from check_replication_transitions_cli import check_decision
    # The system-object rule relies on row-type-bearing pg_catalog classes.
    require(conn.execute("""SELECT NOT EXISTS (SELECT FROM pg_class c JOIN pg_type t
        ON c.relname=t.typname AND c.relnamespace=t.typnamespace
        WHERE c.relnamespace='pg_catalog'::regnamespace AND
          (c.relkind NOT IN ('r','v') OR c.reltype <> t.oid))""").fetchone()[0],
        "unexpected catalog relation/type overlap")
    _authorized.clear()
    _authorized.update((text, node) for node, _, q, c in CASES for text in (q, c))
    for node, expected, sql, canonical in CASES:
        original, rendering = typed(binary, sql)
        rendered, again = typed(binary, canonical)
        require(rendering == canonical == again and original == rendered, (sql, rendering, canonical))
        results = [probe(conn, text, contract, expected)
                   for text, contract in ((sql, original), (canonical, rendered))]
        require(results[0] == results[1], "inconsistent native replication results")
        if expected == "00000" and node == "CreateSubscriptionStmt":
            path.write_text(json.dumps({"tables": [], "replicationState": original["outputReplicationState"]}))
            existing, _ = typed(binary, "ALTER SUBSCRIPTION demo REFRESH PUBLICATION", path)
            require(existing["status"] == "invalid" and existing["diagnostic"]["code"] == "postgresql.55000",
                    "explicit subscription was ignored")
    path.write_text('{"tables":[]}')
    missing, _ = typed(binary, "ALTER PUBLICATION demo ADD TABLE missing", path)
    require(missing["status"] == "invalid" and missing["diagnostic"]["code"] == "replication.missing_relation"
            and missing["staticContract"]["missingRelation"] == ["missing"]
            and "outputReplicationState" not in missing, "missing publication table was not checked")
    for text, state in (("CREATE PUBLICATION demo", "00000"),
                        ("ALTER PUBLICATION demo ADD TABLES IN SCHEMA public", "42710"),
                        ("DROP SUBSCRIPTION IF EXISTS demo", "00000")):
        explicit, _ = typed(binary, text, path)
        check_decision(explicit, state)
    for port in ("-1", "-2", "65536", "99999", "0", "-0", "00065536"):
        text = f"CREATE SUBSCRIPTION demo CONNECTION 'port={port}' PUBLICATION remote"
        original, canonical = typed(binary, text)
        require(original["profile"] == "sqlean-pg16-standalone-inputs-v0.1" and
                original["status"] == "invalid" and original["diagnostic"]["code"] == "postgresql.08006" and
                typed(binary, canonical)[0] == original, (text, original))
        check_decision(typed(binary, text, path)[0], "08006")
    # These path and option variations exercise only Lean. Never dispatch them to PostgreSQL.
    for sql in ("CREATE TABLESPACE t1 LOCATION '/no/dev_data-12'",
                "CREATE TABLESPACE t2 LOCATION '/no/place/subdirectory'"):
        original, canonical = typed(binary, sql, node="tablespaceDDL")
        require(original["profile"] == "sqlean-pg16-standalone-inputs-v0.1" and
                original["status"] == "invalid" and original["diagnostic"]["code"] == "postgresql.58P01"
                and any("/no" in c for c in original["externalConditions"])
                and typed(binary, canonical, node="tablespaceDDL")[0] == original, (sql, original))
        compact, _ = typed(binary, sql, path, "tablespaceDDL")
        require(compact["status"] == "invalid" and compact["diagnostic"]["code"] == "postgresql.58P01"
                and compact["clusterLookup"] == {"effect": None, "sqlstate": "58P01"}
                and compact["staticContract"]["kind"] == "tablespace-prerequisites"
                and compact["externalConditions"]
                and typed(binary, canonical, path, "tablespaceDDL")[0] == compact, (sql, compact))
    for sql in ("CREATE TABLESPACE t1 LOCATION '/something_else/missing'",
                "CREATE TABLESPACE t1 LOCATION '/no/../different'",
                "CREATE TABLESPACE t1 OWNER missing LOCATION '/no/test'",
                "CREATE TABLESPACE t1 LOCATION '/no/test' WITH (seq_page_cost=1)"):
        original, _ = typed(binary, sql, node="tablespaceDDL")
        require(original["profile"] != "sqlean-pg16-standalone-inputs-v0.1", (sql, original))
    # Passive publisher plans and index errors have their own independent
    # checks in check_initial_stock_actions_cli.py. Connection strings
    # outside the restricted vocabulary still require an explicit model.
    from check_initial_subscription_options_cli import DECISIONS
    for text in ("CREATE SUBSCRIPTION demo CONNECTION 'host=one host=two' PUBLICATION remote",
                 "CREATE SUBSCRIPTION demo CONNECTION 'dbname=missing password=synthetic_only' PUBLICATION remote",
                 "CREATE SUBSCRIPTION demo CONNECTION 'password=synthetic_only' PUBLICATION remote WITH (connect=false)",
                 "CREATE SUBSCRIPTION demo CONNECTION '' PUBLICATION remote WITH (connect=true,connect=true)",
                 "CREATE PUBLICATION demo FOR TABLE pg_class_oid_index (oid)"):
        boundary, form = typed(binary, text)
        if text.endswith("WITH (connect=false)"):
            fact = boundary["publisherAnalysis"]
            require(boundary == typed(binary, form)[0] and boundary["status"] == "valid"
                    and boundary["priorDiagnostic"]["code"] == "replication.catalog"
                    and boundary["catalogUnchanged"] is False and boundary["externalConditions"]
                    and fact["rule"] == "detached-subscription" and fact["connectionKeys"] == ["password"]
                    and not fact["effect"]["enabled"] and "synthetic_only" not in json.dumps(boundary),
                    "unverified disconnected password option")
            continue
        if "password=synthetic_only" in text:
            # The default startup request has only a local admission proof.
            # Both spellings remain entirely outside the execution probes.
            from check_stock_publisher_entry_cli import previous as prior_request
            require(boundary == typed(binary, form)[0] and
                    prior_request(boundary, False)["status"] == "unsupported", "publisher boundary drift")
            continue
        require(boundary["status"] == DECISIONS.get(text, "unsupported"), "unexpected replication decision")


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory(prefix="sqlean-replication-") as tmp:
        with psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1],
                             dbname="postgres", autocommit=True) as conn:
            controls(conn, args.binary, Path(tmp) / "explicit.json")
    print(f"PASS: {len(CASES)} PG16 replication pairs, local catalog transitions and explicit snapshot precedence")


if __name__ == "__main__":
    main()
