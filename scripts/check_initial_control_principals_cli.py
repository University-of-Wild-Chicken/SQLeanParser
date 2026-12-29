#!/usr/bin/env python3
"""Check permissions, registration and first lookup against an isolated PostgreSQL 16.15."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments, report
from check_initial_roles_cli import INITIAL, check_initial, comparable, inventory
from check_initial_routine_options_cli import assurance
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require

# No extension installation, handler calls, authentication or persistent edits.
# Both spellings of the synthetic credential controls are pinned before replay.
CASES = [
    ('ALTER GROUP r_free RENAME TO pg_reserved', "role-lookup", "42704"),
    ('ALTER ROLE ALL IN DATABASE postgres RESET enable_hashjoin', "planner-default", "00000"),
    ('ALTER ROLE ALL IN DATABASE postgres SET enable_indexscan TO OFF', "planner-default", "00000"),
    ('ALTER ROLE ALL RESET enable_hashjoin', "planner-default", "00000"),
    ('ALTER ROLE ALL SET enable_hashjoin TO FALSE', "planner-default", "00000"),
    ('ALTER ROLE CURRENT_USER SET TimeZone FROM CURRENT', "current-time-zone", "00000"),
    ('ALTER ROLE SESSION_USER SET enable_hashjoin TO OFF', "planner-default", "00000"),
    ("ALTER ROLE m_b PASSWORD 'role fixture' CONNECTION LIMIT 0 VALID UNTIL '-infinity'", "role-attributes", "42704"),
    ("CREATE ROLE fresh WITH PASSWORD 'role fixture' LOGIN CONNECTION LIMIT +4 VALID UNTIL '2032-02-29T04:05:06Z'", "role-attributes", "00000"),
    ("CREATE USER fresh PASSWORD NULL PASSWORD 'value'", "role-attributes", "42601"),
    ("CREATE USER fresh SYSID 32 SYSID 33 ENCRYPTED PASSWORD '' VALID UNTIL 'infinity'", "role-attributes", "00000"),
    ('CREATE FOREIGN DATA WRAPPER custom HANDLER absent.file_fdw_handler', "wrapper-namespace", "3F000"),
    ('CREATE FOREIGN DATA WRAPPER custom HANDLER app.file_fdw_handler', "wrapper-namespace", "3F000"),
    ('CREATE FOREIGN DATA WRAPPER custom NO HANDLER HANDLER missing', "wrapper-clause", "42601"),
    ('CREATE FOREIGN DATA WRAPPER custom NO VALIDATOR HANDLER file_fdw_handler', "wrapper-routine", "42883"),
    ('CREATE FOREIGN DATA WRAPPER custom VALIDATOR absent.file_fdw_validator', "wrapper-namespace", "3F000"),
    ('CREATE FOREIGN DATA WRAPPER custom VALIDATOR absent.missing HANDLER missing', "wrapper-namespace", "3F000"),
    ('CREATE SERVER probe FOREIGN DATA WRAPPER inert OPTIONS ("a=b" \'x\')', "foreign-dependency", "42704"),
    ('CREATE USER MAPPING FOR CURRENT_USER SERVER probe OPTIONS ("a=b" \'x\')', "foreign-dependency", "42704"),
    ('CREATE FOREIGN TABLE f () INHERITS (present, public.gone) SERVER s0', "foreign-parent", "42P01"),
    ('CREATE FOREIGN TABLE x (LIKE missing INCLUDING ALL) SERVER no_server', "foreign-like", "0A000"),
    ('SELECT a.i FROM postgres.public.missing AS a(i)', "database-range", "42P01"),
    ('TABLE "Postgres".public.missing', "database-range", "0A000"),
    ('TABLE ONLY postgres.r_drop.child', "database-range", "42P01"),
    ('TABLE postgres."missing.schema"."name.with.dots"', "database-range", "42P01"),
    ('TABLE postgres.r_drop.child', "database-range", "42P01"),
    ('ALTER DATABASE some_absent_database CONNECTION LIMIT -2147483648', "database-limit", "42601"),
    ('ALTER DATABASE some_absent_database CONNECTION LIMIT 2147483648', "database-limit", "42601"),
    ('GRANT ALL ON PARAMETER work_mem TO bob GRANTED BY carol', "privilege-lookup", "42704"),
    ('GRANT EXECUTE ON ROUTINE f(int) TO PUBLIC WITH GRANT OPTION', "privilege-lookup", "42883"),
    ('CREATE SCHEMA AUTHORIZATION CURRENT_USER CREATE INDEX ON sqlean_test.tab(id)', "schema-index", "42P01"),
    ('CREATE SCHEMA s CREATE INDEX ON s.tab(id)', "schema-index", "42P01"),
]
PAIRS = "728dfc9474f924168a4e2d0c3192240351700daa051008bc83c5c7eeb2a5e88e"
NATIVE = "b12bd0ad60c0d442ccbe08c8fb99985920b2a54d1ef8f063499dfced52697d77"
AST = "add1a68eac7d2eac605401f07a2028b6dd048dd4f2db5c0e7b5a7eeb1628de15"
RICH = "8d631202d87ffad65d4525d26853fedf8910621002614cf3688ab2f8ae789dac"
# Pin every already decided judgment, and the exact obligations retained by
# the new stock results. Compact mode has a pre-existing file_fdw profile.
PIN = {
    "default": ({0, 1, 2, 3, 4, 6, 17, 18, 21, 22, 23, 24, 25, 28, 29},
                "cb99354f5a2a3a5845854d1fafd3dd86690855618a3f77c5b9c70ca44fc48073",
                "f3d9ab083497b41fa791a0ffee2a7f393b6f60fd861214306821419e59b493be"),
    "compact": ({9, 13, 14, 19, 20, 26, 27, 30, 31},
                "f8b7cf4372895db15f52fa901c4d9ec49efea0b96a3bce0a55fb3782c4319b55",
                "d3800fa77d7f4da038524ebdd077297bda59114337bc4420b48a5a92d49e0bc1"),
}


def observe(db, text, expected):
    """Compare the complete role projection. No credential bytes are read."""
    import psycopg

    try:
        with db.transaction(force_rollback=True):
            cursor = db.execute(text, prepare=True)
            require(expected == "00000" and cursor.statusmessage in ("ALTER ROLE", "CREATE ROLE"),
                    ("unexpected success", sha(text)))
            return inventory(db)
    except psycopg.Error as exc:
        require(exc.sqlstate == expected, (sha(text), exc.sqlstate, expected))
        return None
    finally:
        check_initial(db)


def native(bins, pairs):
    result = []
    with local_cluster(bins.resolve()) as db:
        check_initial(db)
        require(db.execute("""
            SELECT current_setting('TimeZone')='UTC' AND current_setting('password_encryption')='scram-sha-256'
               AND NOT EXISTS (SELECT FROM pg_foreign_data_wrapper)
               AND NOT EXISTS (SELECT FROM pg_foreign_server)
               AND NOT EXISTS (SELECT FROM pg_proc WHERE proname IN
                   ('file_fdw_handler','file_fdw_validator','missing','f'))
               AND NOT EXISTS (SELECT FROM pg_namespace WHERE nspname IN ('absent','app'))
               AND NOT EXISTS (SELECT FROM pg_event_trigger)
        """).fetchone() == (True,), "bootstrap settings or functions changed")
        for pair, (_, _, state) in zip(pairs, CASES, strict=True):
            left, right = (observe(db, sql, state) for sql in pair)
            require(left == right, ("native rendering", sha(pair[0])))
            result.append(left)
    return result


def tiers(binary, sql, path, row):
    require(assurance(binary, sql, "contract", path) == row, ("direct contract", sha(sql)))
    expected = dict(row, assurance="executable")
    if row["status"] == "valid":
        expected.update(status="checked", typePrecision="family", evidence="checker-acceptance")
    else:
        expected.update(status="rejected")
    require(assurance(binary, sql, "checked", path) == expected, ("checked assurance", sha(sql)))


def earlier_foreign(row, rule, code):
    """Preserve the original lookup obligation for the seeded foreign gates."""
    require(row["status"] == "invalid" and row["evidence"] == "none" and row["externalConditions"]
            and row["controlPrincipal"] == dict(rule=rule, sqlstate=code)
            and row["diagnostic"]["code"] == "postgresql." + code
            and row["priorDiagnostic"]["code"] == "foreign.catalog"
            and not any(k.startswith("output") for k in row), row)
    return dict(assurance=row["assurance"], profile=row["profile"], evidence="none", status="unsupported",
                diagnostic=row["priorDiagnostic"], staticContract=row["staticContract"])


def check_result(mode, index, row, after):
    sql, rule, state = CASES[index]
    if index in PIN[mode][0]:
        require("controlPrincipal" not in row, ("earlier judgment replaced", index))
        if index == 14:
            # This earlier success assumes file_fdw installed in public. On
            # the stock cluster the missing handler must instead fail at lookup.
            transition = row["wrapperTransition"]
            require(row["status"] == "valid" and transition["extension"] == "file_fdw"
                    and transition["after"][-1]["handler"] == ["public", "file_fdw_handler"]
                    and state == "42883", transition)
            return None
        require(row["status"] == ("valid" if after else "invalid"), (index, mode))
    else:
        require(row["controlPrincipal"] == dict(rule=rule, sqlstate=state) and row["externalConditions"],
                (index, mode, row))
        if state != "00000":
            require(row["status"] == "invalid" and row["diagnostic"]["code"] == "postgresql." + state
                    and "outputCatalog" not in row and "outputColumns" not in row, (index, mode, row))
    if after:
        require(row["status"] == "valid" and row["outputColumns"] == row["outputCollations"] == []
                and row["catalogUnchanged"] == (fingerprint(after) == INITIAL)
                and comparable(row["outputCatalog"]) == after, ("role catalog", mode, sha(sql)))
    return row.get("controlPrincipal")


def verify(args, mode, path, docs, pairs, observations):
    retained, previous, obligations = PIN[mode]
    require(fingerprint([doc["ast"] for doc in docs]) == AST, ("AST drift", mode))
    rows = [doc["static"] for doc in docs]
    require(fingerprint([r for i, r in enumerate(rows) if i % len(CASES) in retained]) == previous,
            ("earlier decisions", mode))
    prior = [(r["priorDiagnostic"], r.get("staticContract")) for i, r in enumerate(rows)
             if i % len(CASES) not in retained]
    require(fingerprint(prior) == obligations, ("changed obligations", mode, fingerprint(prior)))
    evidence = []
    for i, (pair, after) in enumerate(zip(pairs, observations, strict=True)):
        require(rows[i] == rows[i + len(CASES)] and docs[i]["canonical"] == docs[i + len(CASES)]["canonical"]
                == pair[1], ("round trip", i))
        evidence.append(check_result(mode, i, rows[i], after))
        for text in pair:
            tiers(args.binary, text, path, rows[i])
    return evidence


def main():
    args = arguments()
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "empty.json"
        sql = [q for q, _, _ in CASES]
        source = typed(args.binary, path, sql, None)
        printed = [x["canonical"] for x in source]
        pairs = list(zip(sql, printed, strict=True))
        require(len(set(sql)) == 32 and fingerprint(pairs) == PAIRS, "reviewed statement pairs changed")
        observations = native(args.local_bin, pairs)
        require(fingerprint(observations) == NATIVE, "native role projection changed")
        default = verify(args, "default", None, source + typed(args.binary, path, printed, None),
                         pairs, observations)
        compact = verify(args, "compact", path, typed(args.binary, path, sql + printed, dict(tables=[])),
                         pairs, observations)
        rich = dict(tables=[dict(name="witness", columns=[dict(name="x", type="int")])])
        rows = [x["static"] for x in typed(args.binary, path, sql + printed, rich)]
        require(fingerprint(rows) == RICH, ("changed supplied schema", fingerprint(rows)))
    records = [dict(sqlSha256=sha(q), canonicalSha256=sha(form), sqlstate=state, rule=rule,
                    outputCatalogSha256=fingerprint(after) if after else None, default=fresh, compact=empty)
               for (q, form), (_, rule, state), after, fresh, empty in
               zip(pairs, CASES, observations, default, compact, strict=True)]
    report(args, __file__, records, len(CASES))


if __name__ == "__main__":
    main()
