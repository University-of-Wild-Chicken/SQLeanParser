#!/usr/bin/env python3
"""Check local PostgreSQL 16.15 subscription options without publisher I/O.

Only a pinned disconnected spelling can reach execute for a subscription.
The server receives the source through Parse and Describe. A separate
connect=false pair exercises local validation under forced rollback.
"""
import argparse
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from audit_application_contracts import observe
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_initial_expressions_cli import typed
from check_initial_replication_cli import initial, inventory, sorted_inventory
from check_initial_stock_actions_cli import check_local_replication, check_request, check_subscription_exclusion, request
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance

REVIEWED = 'bc454ae4cad1a8bea2acdf9b800834b4ff96a3c448dfccfa9e2125775a40118e'
CASES = [
    ("CREATE SUBSCRIPTION demo CONNECTION 'host=one host=two' PUBLICATION remote",
     "CREATE SUBSCRIPTION demo CONNECTION 'host=one host=two' PUBLICATION remote WITH (connect=false)", 'request'),
    ("CREATE SUBSCRIPTION demo CONNECTION '' PUBLICATION remote WITH (connect=true,connect=true)",
     "CREATE SUBSCRIPTION demo CONNECTION '' PUBLICATION remote WITH (connect=false,connect=false)", '42601'),
    ('CREATE PUBLICATION demo FOR TABLE pg_class_oid_index (oid)',
     'CREATE PUBLICATION demo FOR TABLE pg_class_oid_index (oid)', '42809'),
    ("CREATE SUBSCRIPTION demo CONNECTION 'dbname=missing' PUBLICATION remote WITH (slot_name='Bad')",
     "CREATE SUBSCRIPTION demo CONNECTION 'dbname=missing' PUBLICATION remote WITH (connect=false,slot_name='Bad')", '42602'),
    ("CREATE SUBSCRIPTION demo CONNECTION '' PUBLICATION remote,remote",
     "CREATE SUBSCRIPTION demo CONNECTION '' PUBLICATION remote,remote WITH (connect=false)", '42710'),
    ("CREATE SUBSCRIPTION demo CONNECTION 'port=5432' PUBLICATION remote WITH (run_as_owner=true)",
     "CREATE SUBSCRIPTION demo CONNECTION 'port=5432' PUBLICATION remote WITH (connect=false,run_as_owner=true)", 'request'),
    ("CREATE SUBSCRIPTION demo CONNECTION '' PUBLICATION remote WITH (connect=false,slot_name='NONE')",
     "CREATE SUBSCRIPTION demo CONNECTION '' PUBLICATION remote WITH (connect=false,slot_name='NONE')", '42602'),
    ("CREATE SUBSCRIPTION demo CONNECTION '' PUBLICATION remote WITH (connect=false,slot_name='ok',binary=true)",
     "CREATE SUBSCRIPTION demo CONNECTION '' PUBLICATION remote WITH (connect=false,slot_name='ok',binary=true)", '00000'),
    ("CREATE SUBSCRIPTION trial CONNECTION 'host=first host=second host=last' PUBLICATION test",
     "CREATE SUBSCRIPTION trial CONNECTION 'host=first host=second host=last' PUBLICATION test WITH (connect=false)", 'request'),
    ("CREATE SUBSCRIPTION dupe CONNECTION '' PUBLICATION a,b,a",
     "CREATE SUBSCRIPTION dupe CONNECTION '' PUBLICATION a,b,a WITH (connect=false)", '42710'),
    ("CREATE SUBSCRIPTION s1 CONNECTION '' PUBLICATION z WITH (slot_name='Slot')",
     "CREATE SUBSCRIPTION s1 CONNECTION '' PUBLICATION z WITH (connect=false,slot_name='Slot')", '42602'),
    ("CREATE SUBSCRIPTION s1 CONNECTION '' PUBLICATION z WITH (connect=true,connect=false)",
     "CREATE SUBSCRIPTION s1 CONNECTION '' PUBLICATION z WITH (connect=false,connect=false)", '42601'),
    ("CREATE SUBSCRIPTION sample CONNECTION 'dbname=missing' PUBLICATION p WITH (run_as_owner=false)",
     "CREATE SUBSCRIPTION sample CONNECTION 'dbname=missing' PUBLICATION p WITH (connect=false,run_as_owner=false)", 'request'),
    ("CREATE SUBSCRIPTION sub1 CONNECTION '' PUBLICATION p WITH (binary=false,slot_name='local_1',connect=false)",
     "CREATE SUBSCRIPTION sub1 CONNECTION '' PUBLICATION p WITH (binary=false,slot_name='local_1',connect=false)", '00000'),
    ("CREATE SUBSCRIPTION sub1 CONNECTION '' PUBLICATION p WITH (connect=false,slot_name='None')",
     "CREATE SUBSCRIPTION sub1 CONNECTION '' PUBLICATION p WITH (connect=false,slot_name='None')", '42602'),
    ('CREATE PUBLICATION pub FOR TABLE pg_catalog.pg_proc_oid_index (proname,unknown)',
     'CREATE PUBLICATION pub FOR TABLE pg_catalog.pg_proc_oid_index (proname,unknown)', '42809'),
]
DECISIONS = {q: "valid" if code in ("request", "00000") else "invalid" for q, _, code in CASES}
# Check local libpq parsing independently. The public plan carries the key
# only, and the port number when explicitly supplied.
REQUESTS = {
    CASES[0][0]: (dict(request(key="host"), runAsOwner=False), {"host": "two"}),
    CASES[5][0]: (dict(request(key="port", port=5432), runAsOwner=True), {"port": "5432"}),
    CASES[8][0]: (dict(request("trial", ("test",), key="host"), runAsOwner=False), {"host": "last"}),
    CASES[12][0]: (dict(request("sample", ("p",), key="dbname"), runAsOwner=False), {"dbname": "missing"}),
}


def local(conn, text, code, before, plan):
    import psycopg
    if text.startswith("CREATE SUBSCRIPTION"):
        flags = re.findall(r'''\bconnect"?\s*=\s*'?([a-zA-Z]+)''', text)
        require(flags and set(flags) == {"false"}, "expected only disabled connection options")
    else:
        require(text.startswith("CREATE PUBLICATION"), "unexpected command family")
    try:
        with conn.transaction(force_rollback=True):
            conn.execute(text)
            require(code in ("request", "00000"), ("unexpected native success", text))
            if plan is not None:
                sub, = conn.execute("""
                    SELECT subname,subpublications,subenabled,subslotname,subbinary,subrunasowner
                    FROM pg_subscription
                """).fetchall()
                require(sub == (plan["subscription"], plan["publications"], False, plan["slotName"],
                                plan["binary"], plan["runAsOwner"]), (text, sub))
                require(conn.execute("SELECT NOT EXISTS(TABLE pg_replication_slots)").fetchone() == (True,),
                        "unexpected slot creation")
            return inventory(conn, before, text, expected_connection=text.split("'")[1] if plan else None)
    except psycopg.Error as error:
        require(error.sqlstate == code, (text, error.sqlstate, code))
    return None


def public(binary, sql, result, code, state, plan):
    for tier in ("contract", "checked"):
        reply = assurance(binary, sql, tier)
        if tier == "contract":
            require(reply == result, ("typed/direct mismatch", sql, result, reply))
        if code == "request":
            check_request(reply, plan, tier == "checked")
        elif code == "00000":
            require(reply["status"] == ("valid" if tier == "contract" else "checked") and state and
                    sorted_inventory(reply["outputReplicationState"]) == state, (sql, state, reply))
        else:
            require(reply["status"] == ("invalid" if tier == "contract" else "rejected") and
                    reply["diagnostic"]["code"] == "postgresql." + code and "subscriptionRequest" not in reply and
                    "outputReplicationState" not in reply, (sql, code, reply))


def replay(binary, bins, explicit):
    from psycopg.conninfo import conninfo_to_dict
    from check_replication_transitions_cli import check_decision
    pairs = [(q, typed(binary, q)[1], disconnected, typed(binary, disconnected)[1], code)
             for q, disconnected, code in CASES]
    require(len(pairs) == 16 and digest(encoded(pairs)) == REVIEWED, "subscription pairs changed")
    explicit.write_text('{"tables":[]}')
    with local_cluster(bins) as conn:
        before = initial(conn)
        for q, rendered, disconnected, normalized, code in pairs:
            plan, options = REQUESTS.get(q, (None, None))
            require((code == "request") == (plan is not None), "incomplete publisher controls")
            for sql, disabled in ((q, disconnected), (rendered, normalized)):
                require(observe(conn, sql, {}) == dict(status="described", parameters=[], columns=[]), sql)
                if options is not None:
                    require(conninfo_to_dict(sql.split("'")[1]) == options, "wrong connection option")
                state = local(conn, disabled, code, before, plan)
                require(initial(conn) == before, "replication change survived rollback")
                result, canonical = typed(binary, sql)
                require(canonical == rendered, sql)
                # Only duplicate options and publication names in this set
                # give a refutation independent of the replication catalog.
                obstruction = {"42601": "settings", "42710": "publications"}.get(code)
                for form in (sql, disabled):
                    supplied = typed(binary, form, explicit)[0]
                    if obstruction:
                        check_subscription_exclusion(binary, form, explicit, supplied, obstruction)
                    elif form == disabled and code != "42809":
                        check_decision(supplied, "00000" if code == "request" else code)
                        if code == "request":
                            public(binary, form, typed(binary, form)[0], "00000", state, None)
                    else:
                        check_local_replication(binary, form, explicit, supplied, code, plan)
                public(binary, sql, result, code, state, plan)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        replay(args.binary, args.local_bin, Path(tmp) / "explicit.json")
    print("Passed 16 paired replication controls, including four conditional publisher requests")


if __name__ == "__main__":
    main()
