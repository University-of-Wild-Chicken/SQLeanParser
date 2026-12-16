#!/usr/bin/env python3
"""Check PostgreSQL 16.15 object lookup order and pinned routine properties.

Both source and canonical forms are pinned before using a disposable
cluster. Every command runs in a separate rollback-only transaction.
"""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import ASSURANCE, EXE
from check_initial_routine_options_cli import assurance, fingerprint, typed
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require


PROFILE = "sqlean-pg16-initial-object-alterations-v0.1"
PAIRS = "5cb04c8c9e0a6ef854a5449e3a3d4e00a3832ab21a7a29fe8c827311ffc7167d"

# Previously unresolved default-mode raw grammar cases. Pin the exact
# spellings, including whitespace, independently of a coverage report.
GRAMMAR = [
    ("ALTER COLLATION witness_1 . witness_1 . witness_1 REFRESH VERSION;", "0A000"),
    ("ALTER TYPE witness_1 . witness_1 . witness_1 ADD VALUE 'value_1';", "0A000"),
    ("ALTER FUNCTION CURRENT_SCHEMA STRICT;", "00000"),
    ("ALTER FUNCTION LEFT STRICT;", "00000"),
    ("ALTER FUNCTION LIKE STRICT;", "42725"),
    ("ALTER FUNCTION OVERLAPS STRICT;", "42725"),
    ("ALTER FUNCTION RIGHT STRICT;", "00000"),
    ("ALTER FUNCTION CURRENT_SCHEMA DEPENDS ON EXTENSION witness_1;", "42704"),
    ("ALTER FUNCTION LEFT DEPENDS ON EXTENSION witness_1;", "42704"),
    ("ALTER FUNCTION LIKE DEPENDS ON EXTENSION witness_1;", "42725"),
    ("ALTER FUNCTION OVERLAPS DEPENDS ON EXTENSION witness_1;", "42725"),
    ("ALTER FUNCTION RIGHT DEPENDS ON EXTENSION witness_1;", "42704"),
    ("ALTER PROCEDURE CURRENT_SCHEMA DEPENDS ON EXTENSION witness_1;", "42883"),
    ("ALTER PROCEDURE LEFT DEPENDS ON EXTENSION witness_1;", "42883"),
    ("ALTER AGGREGATE witness_1 ( INT ) OWNER TO CURRENT_ROLE;", "42883"),
    ("ALTER AGGREGATE witness_1 ( ORDER BY INT ) OWNER TO CURRENT_ROLE;", "42883"),
    ("ALTER AGGREGATE witness_1 ( INT ORDER BY INT ) OWNER TO CURRENT_ROLE;", "42883"),
    ("ALTER OPERATOR ~ ( INT , INT ) SET ( witness_1 = NONE );", "42883"),
    ("ALTER OPERATOR ~ ( NONE , INT ) SET ( witness_1 = NONE );", "42601"),
    ("ALTER TYPE witness_1 . witness_1 . witness_1 DROP ATTRIBUTE witness_1;", "0A000"),
    ("ALTER TYPE witness_1 . witness_1 DROP ATTRIBUTE witness_1 , DROP ATTRIBUTE witness_1;", "3F000"),
    ("ALTER STATISTICS witness_1 . witness_1 . witness_1 SET STATISTICS 1;", "0A000"),
    ("ALTER TEXT SEARCH DICTIONARY witness_1 . witness_1 . witness_1 ( witness_1 );", "0A000"),
    ("CREATE CONVERSION witness_1 . witness_1 . witness_1 FOR 'value_1' TO 'value_1' FROM witness_1;", "0A000"),
    ("CREATE DOMAIN witness_1 . witness_1 . witness_1 INT;", "0A000"),
    ("CREATE OPERATOR FAMILY witness_1 . witness_1 . witness_1 USING witness_1;", "0A000"),
    ("CREATE SCHEMA AUTHORIZATION CURRENT_ROLE CREATE SEQUENCE witness_1 CREATE SEQUENCE witness_1;", "42P07"),
    ("CREATE SCHEMA AUTHORIZATION CURRENT_ROLE CREATE INDEX ON witness_1 ( witness_1 );", "42P01"),
    ("CREATE SCHEMA AUTHORIZATION CURRENT_ROLE CREATE TRIGGER witness_1 BEFORE INSERT ON witness_1 EXECUTE FUNCTION witness_1 ( );", "42P01"),
    ("CREATE SCHEMA AUTHORIZATION CURRENT_ROLE GRANT ALL ON witness_1 TO CURRENT_ROLE;", "42P01"),
    ("CREATE STATISTICS ON witness_1 FROM witness_1 *;", "42P01"),
    ("CREATE STATISTICS IF NOT EXISTS witness_1 ON witness_1 FROM witness_1 *;", "42P01"),
    ("CREATE AGGREGATE witness_1 ( * ) ( witness_1 , witness_1 );", "42P13"),
    ("DROP OPERATOR CLASS witness_1 . witness_1 . witness_1 USING witness_1;", "42704"),
    ("DROP OPERATOR FAMILY witness_1 . witness_1 . witness_1 USING witness_1;", "42704"),
]

EXTRA = [
    ('alter function "left" called on null input', "00000"),
    ('alter function pg_catalog."right"(text,integer) called on null input', "00000"),
    ("alter function now() strict", "00000"),
    ("alter function current_database strict", "00000"),
    ("alter function quote_ident(text) strict", "00000"),
    ("alter function pg_backend_pid() strict", "00000"),
    ("alter function pg_catalog.current_schema called on null input", "00000"),
    ("alter procedure overlaps depends on extension absent_dep", "42883"),
    ("alter function overlaps no depends on extension absent_dep", "42725"),
    ("alter function now() no depends on extension absent_dep", "42704"),
    ("drop operator family external_db.ns.op using btree", "0A000"),
    ("drop operator family external_db.ns.op using heap", "55000"),
    ("alter operator ~ (int,bigint) set (bad_key = none)", "42883"),
    ("alter operator + (int,bigint) set (bad_key = none)", "42601"),
    ("create schema authorization current_user create sequence seq1 create sequence seq1", "42P07"),
    ("create schema authorization session_user create index on tx(t)", "42P01"),
    ("alter aggregate total_amount(text order by bigint) owner to current_user", "42883"),
    ("create statistics stats on a,b from tx *", "42P01"),
    ("create domain remote_db.ns.d bool", "0A000"),
]
CASES = GRAMMAR + EXTRA
# Independently identify the intended routine even for an idempotent
# update, where comparing before and after alone would not distinguish it.
UPDATES = {
    "ALTER FUNCTION CURRENT_SCHEMA STRICT;": ("current_schema", True),
    "ALTER FUNCTION LEFT STRICT;": ("left", True),
    "ALTER FUNCTION RIGHT STRICT;": ("right", True),
    'alter function "left" called on null input': ("left", False),
    'alter function pg_catalog."right"(text,integer) called on null input': ("right", False),
    "alter function now() strict": ("now", True),
    "alter function current_database strict": ("current_database", True),
    "alter function quote_ident(text) strict": ("quote_ident", True),
    "alter function pg_backend_pid() strict": ("pg_backend_pid", True),
    "alter function pg_catalog.current_schema called on null input": ("current_schema", False),
}
UNIQUE = {
    "current_database": (861, [], 19),
    "quote_ident": (1282, [25], 25),
    "now": (1299, [], 1184),
    "current_schema": (1402, [], 19),
    "pg_backend_pid": (2026, [], 23),
    "left": (3060, [25, 23], 25),
    "right": (3061, [25, 23], 25),
}
AMBIGUOUS = {
    "like": [1569, 1571, 2007],
    "overlaps": [1271, 1304, 1305, 1306, 1307, 1308, 1309, 1310, 1311, 2041, 2042, 2043, 2044],
}


def spellings(binary):
    pairs = []
    for source, _ in CASES:
        original = typed(binary, source)
        canonical = original["canonical"]
        repeated = typed(binary, canonical)
        require(original["ast"] == repeated["ast"] and canonical == repeated["canonical"],
                ("unstable object syntax", source, canonical))
        pairs.append((source, canonical))
    return pairs


def snapshot(conn):
    rows = conn.execute("SELECT oid, to_jsonb(p) FROM pg_proc p WHERE proname = ANY(%s)",
                        (list(UNIQUE) + list(AMBIGUOUS),)).fetchall()
    return dict(rows)


def inventory(conn):
    require(conn.info.server_version == 160015, "expected PostgreSQL 16.15")
    require(conn.execute("SELECT current_user, current_database()").fetchone()
            == ("sqlean_test", "postgres"), "unexpected database owner")
    require(conn.execute("SELECT extname FROM pg_extension").fetchall() == [("plpgsql",)], "extension set")
    require(not conn.execute("SELECT 1 FROM pg_proc WHERE prokind = 'p'").fetchall(), "unexpected procedure")
    rows = snapshot(conn)
    for name, (oid, inputs, result) in UNIQUE.items():
        hits = [p for p in rows.values() if p["proname"] == name]
        require(hits == [rows[oid]], ("routine multiplicity", name))
        row = hits[0]
        require(row["proowner"] == "10" and row["pronamespace"] == "11" and row["prokind"] == "f" and
                list(map(int, row["proargtypes"])) == inputs and int(row["prorettype"]) == result,
                ("identity", name, row))
    for name, expected in AMBIGUOUS.items():
        actual = sorted(oid for oid, p in rows.items() if p["proname"] == name and p["prokind"] == "f")
        require(actual == expected, ("overload set", name, actual))
    methods = dict(conn.execute("SELECT amname, amtype FROM pg_am").fetchall())
    require(methods == {"heap": "t", **{n: "i" for n in ("brin", "btree", "gin", "gist", "hash", "spgist")}},
            ("access methods", methods))
    keys = conn.execute("""SELECT oprleft, oprright, oprname FROM pg_operator
        WHERE oprleft IN (0, 20, 21, 23) AND oprright IN (20, 21, 23)""").fetchall()
    for left in (0, 20, 21, 23):
        for right in (20, 21, 23):
            actual = {name for l, r, name in keys if l == left and r == right}
            expected = set("+-@~") if left == 0 else set("*+-/<>=") | {"<=", "<>", ">="}
            if left == right:
                expected |= set("#%&|")
            if left and right == 23:
                expected |= {"<<", ">>"}
            require(actual == expected, ("integer operator keys", left, right, actual))
    return rows


def attributes(row):
    require(row["proconfig"] is None and row["prosupport"] == "-", ("support or config", row))
    return {
        "oid": int(row["oid"]), "returnsSet": row["proretset"], "strict": row["proisstrict"],
        "securityDefiner": row["prosecdef"], "leakproof": row["proleakproof"],
        "volatility": {"i": "immutable", "s": "stable"}[row["provolatile"]],
        "parallelSafety": {"u": "unsafe", "r": "restricted", "s": "safe"}[row["proparallel"]],
        "cost": row["procost"], "rows": row["prorows"], "config": [], "support": None, "supportDependency": None,
    }


def native(conn, before, sql, expected):
    import psycopg
    try:
        with conn.transaction(force_rollback=True):
            conn.execute(sql, prepare=False)
            require(expected == "00000", ("unexpected success", sql, expected))
            after = snapshot(conn)
            require(after.keys() == before.keys(), ("changed identities", sql))
            require(all({**after[k], "proisstrict": old["proisstrict"]} == old for k, old in before.items()),
                    ("other property changed", sql))
    except psycopg.Error as exc:
        require(expected != "00000" and exc.sqlstate == expected, ("wrong SQLSTATE", sql, expected, str(exc)))
        after = None
    require(snapshot(conn) == before, ("rollback failed", sql))
    return after


def compare(binary, before, after, sql, state, empty, source):
    item = typed(binary, sql)
    effect = None
    if state == "00000":
        name, strict = UPDATES[source]
        command = item["ast"]["routineProperties"]["command"]
        require(command["identity"]["name"] == name and command["properties"] == [{"strict": {"enabled": strict}}],
                ("wrong routine AST", sql))
        oid, inputs, result = UNIQUE[name]
        require(before[oid]["proisstrict"] and after[oid]["proisstrict"] == strict,
                ("wrong native strictness", sql))
        effect = {"name": name, "inputTypeOids": inputs, "resultTypeOid": result,
                  "before": attributes(before[oid]), "after": attributes(after[oid])}
        require(all(after[k] == before[k] for k in before if k != oid), ("other routine changed", sql))
    for doc, tier in [(item["static"], "contract"), (assurance(binary, sql, "contract"), "contract"),
                      (assurance(binary, sql, "checked"), "checked")]:
        require(doc["profile"] == PROFILE and doc["assurance"] == ASSURANCE[tier] and doc["externalConditions"],
                ("wrong assurance", sql, tier, doc))
        if effect is None:
            require(doc["status"] == ("invalid" if tier == "contract" else "rejected") and
                    doc["diagnostic"]["code"] == "postgresql." + state and doc["evidence"] == "none" and
                    "initialRoutineProperty" not in doc, ("wrong rejection", sql, tier, doc))
        else:
            require(doc["status"] == ("valid" if tier == "contract" else "checked") and
                    doc["evidence"] == ("declarative-derivation" if tier == "contract" else "checker-acceptance") and
                    doc["outputColumns"] == [] and doc["initialRoutineProperty"] == effect and
                    doc["catalogUnchanged"] == (before == after), ("wrong pg_proc effect", sql, tier, doc, effect))
    scoped = assurance(binary, sql, "contract", empty)
    require(scoped["profile"] != PROFILE and "initialRoutineProperty" not in scoped, ("explicit schema", sql, scoped))


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", required=True, type=Path)
    args = parser.parse_args()
    pairs = spellings(args.binary)
    require(len(GRAMMAR) == 35 and len(set(pairs)) == len(CASES) and fingerprint(pairs) == PAIRS,
            "changed grammar inputs or renderings")
    with TemporaryDirectory() as tmp, connection(args) as pg:
        empty = Path(tmp) / "explicit.json"
        empty.write_text('{"tables":[]}')
        with psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres",
                             autocommit=True, options="-c statement_timeout=5000") as conn:
            before = inventory(conn)
            for forms, (source, state) in zip(pairs, CASES, strict=True):
                for sql in forms:
                    after = native(conn, before, sql, state)
                    compare(args.binary, before, after, sql, state, empty, source)
    print(f"PASS: {len(GRAMMAR)} initial object cases and {len(EXTRA)} controls, both forms, rollback verified")


if __name__ == "__main__":
    main()
