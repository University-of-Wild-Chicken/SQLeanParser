#!/usr/bin/env python3
"""Verify independent PostgreSQL 16.15 ownership, address and dependency outcomes.

All reviewed DDL runs under forced rollback in a private temporary cluster.
Concurrent index drops forbid a transaction block. For those only, compare
Parse/Describe and the corresponding protected ordinary index lookup.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_initial_definitions_cli import typed
from check_initial_stock_actions_cli import address, initial, membership, owner, stock
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance


# The first fifteen cases were previously unresolved. Keep this inventory
# independent of the implementation and pin both spellings before execution.
CASES = [
    ("DROP INDEX CONCURRENTLY IF EXISTS pg_type_oid_index", "42501", None),
    ("DROP TABLE IF EXISTS missing,information_schema.tables", "42809", None),
    ("DROP EXTENSION plpgsql CASCADE", "00000", None),
    ("DROP COLLATION IF EXISTS \"en-x-icu\"", "00000", None),
    ("DROP TYPE pg_catalog.pg_roles CASCADE", "2BP01", None),
    ("DROP TEXT SEARCH DICTIONARY english_stem", "2BP01", None),
    ("DROP CONVERSION iso_8859_1_to_utf8,missing", "42704", None),
    ("ALTER LANGUAGE plpgsql OWNER TO pg_monitor", "00000", ('pg_language', 13666)),
    ("ALTER TYPE pg_catalog.int4 OWNER TO pg_monitor", "00000", ('pg_type', 23)),
    ("ALTER SCHEMA public OWNER TO pg_monitor", "00000", ('pg_namespace', 2200)),
    ("ALTER OPERATOR FAMILY integer_ops USING btree OWNER TO pg_monitor", "00000", ('pg_opfamily', 1976)),
    ("ALTER FUNCTION pg_catalog.abs(int) OWNER TO pg_monitor", "00000", ('pg_proc', 1397)),
    ("COMMENT ON TYPE information_schema.unknown IS NULL", "42704", None),
    ("ALTER EXTENSION plpgsql ADD FUNCTION pg_catalog.abs(integer)", "00000", None),
    ("ALTER EXTENSION plpgsql ADD TYPE pg_catalog.text", "00000", None),
    ("ALTER TYPE pg_catalog.text OWNER TO pg_read_all_data", "00000", ('pg_type', 25)),
    ("ALTER FUNCTION pg_catalog.abs(bigint) OWNER TO pg_read_all_settings", "00000", ('pg_proc', 1396)),
    ("ALTER OPERATOR FAMILY integer_ops USING hash OWNER TO pg_read_all_data", "00000", ('pg_opfamily', 1977)),
    ("ALTER SCHEMA public OWNER TO pg_database_owner", "00000", ('pg_namespace', 2200)),
    ("ALTER LANGUAGE sql OWNER TO pg_read_all_stats", "00000", ('pg_language', 14)),
    ("ALTER EXTENSION plpgsql ADD TYPE pg_catalog.int4", "00000", None),
    ("ALTER EXTENSION plpgsql ADD FUNCTION abs(bigint)", "00000", None),
    ("DROP COLLATION pg_catalog.\"fr-x-icu\"", "00000", None),
    ("DROP TEXT SEARCH DICTIONARY pg_catalog.french_stem", "2BP01", None),
    ("DROP CONVERSION iso_8859_1_to_utf8,utf8_to_iso_8859_1", "2BP01", None),
    ("DROP CONVERSION IF EXISTS iso_8859_1_to_utf8,absent", "2BP01", None),
    ("DROP TYPE pg_catalog.pg_class CASCADE", "2BP01", None),
    ("DROP EXTENSION IF EXISTS plpgsql CASCADE", "00000", None),
    ("DROP INDEX CONCURRENTLY pg_catalog.pg_class_oid_index", "42501", None),
    ("DROP INDEX IF EXISTS missing,information_schema.columns", "42809", None),
    ("COMMENT ON TYPE information_schema.missing_type IS 'pending'", "42704", None),
    ("COMMENT ON DOMAIN information_schema.unknown IS NULL", "42704", None),
    ("ALTER LANGUAGE plpgsql OWNER TO no_such_role", "42704", None),
    ("DROP COLLATION IF EXISTS \"C\"", "2BP01", None),
    ("DROP TEXT SEARCH DICTIONARY dutch_stem", "2BP01", None),
    ("ALTER EXTENSION plpgsql ADD TYPE pg_catalog.uuid", "00000", None),
    ("ALTER EXTENSION plpgsql ADD FUNCTION pg_catalog.abs(real)", "00000", None),
    ("ALTER TYPE pg_catalog.int4 OWNER TO CURRENT_USER", "00000", ('pg_type', 23)),
    ("DROP INDEX CONCURRENTLY IF EXISTS pg_type_oid_index CASCADE", "0A000", None),
]

REVIEWED_STATES = {q: "valid" if state == "00000" else "invalid" for q, state, _ in CASES[:15]}
REVIEWED = "b42712f44c8383125700792dd2e032b62c6bb15e0f83ae67e40fefe62e03de8a"
NATIVE = "ab9423529179eec6050a90b26b763529133111e4013cba305303d9773db5293e"


def inventory(conn):
    """All stemming dictionaries have users. Imported ICU collations have none."""
    stock(conn)
    require(conn.execute("""
        SELECT count(*), min(collencoding), max(collencoding), bool_and(oid>=12000),
               count(*) FILTER (WHERE EXISTS(SELECT FROM pg_depend
                 WHERE refclassid='pg_collation'::regclass AND refobjid=c.oid))
        FROM pg_collation c WHERE collnamespace=11 AND collname LIKE '%-x-icu'
    """).fetchone() == (852, -1, -1, True, 0), "unexpected ICU collation layout")
    require(conn.execute("""
        SELECT count(*), count(*) FILTER (WHERE EXISTS(SELECT FROM pg_depend
           WHERE refclassid='pg_ts_dict'::regclass AND refobjid=d.oid AND classid='pg_ts_config'::regclass))
        FROM pg_ts_dict d WHERE dictnamespace=11 AND dictname<>'simple'
    """).fetchone() == (28, 28), "unexpected dictionary dependencies")
    require(conn.execute("""
        SELECT NOT EXISTS(SELECT FROM pg_type
             WHERE typnamespace='information_schema'::regnamespace AND typname IN ('unknown','missing_type'))
           AND (SELECT count(*) FROM pg_class WHERE relnamespace='pg_catalog'::regnamespace AND
                relkind='i' AND relname IN ('pg_type_oid_index','pg_class_oid_index'))=2
           AND (SELECT count(*) FROM pg_class WHERE relnamespace='information_schema'::regnamespace AND
                relkind='v' AND relname IN ('tables','columns'))=2
    """).fetchone() == (True,), "unexpected object kinds")


def collations(conn):
    return set(conn.execute("""
        SELECT n.nspname,c.collname,c.collencoding FROM pg_collation c
        JOIN pg_namespace n ON c.collnamespace=n.oid
    """).fetchall())


def run(conn, text, key):
    import psycopg
    from psycopg import pq
    initial(conn)
    require(";" not in text.removesuffix(";"), "multiple commands")
    concurrent = text.startswith("DROP INDEX CONCURRENTLY ")
    if concurrent:
        # DropStmt checks the CASCADE restriction first. For RESTRICT,
        # only check the protected system index through a rollback-safe
        # counterpart, keeping the concurrent form entirely passive.
        result = conn.pgconn.prepare(b"", text.encode())
        require(result.status == pq.ExecStatus.COMMAND_OK, text)
        result = conn.pgconn.describe_prepared(b"")
        require(result.status == pq.ExecStatus.COMMAND_OK and result.nfields == result.nparams == 0, text)
        if " CASCADE" in text:
            return "0A000", "passive-cascade-guard", None
        text = text.replace(" INDEX CONCURRENTLY ", " INDEX ", 1)
    with conn.transaction(force_rollback=True):
        conn.execute("SET LOCAL statement_timeout='3s'")
        if key:
            old, before_acl = owner(conn, key)
            if key[0] == "pg_type":
                companion = conn.execute("SELECT typarray FROM pg_type WHERE oid=%s", [key[1]]).fetchone()[0]
                require(owner(conn, ("pg_type", companion)) == (old, None), key)
        if " EXTENSION " in text:
            members = membership(conn)
        if text.startswith("DROP COLLATION "):
            original = collations(conn)
        try:
            conn.execute(text, prepare=False)
        except psycopg.Error as exc:
            stage = ("ordinary-index-" if concurrent else "") + exc.diag.source_function
            return exc.sqlstate, stage, None
        if key:
            after, after_acl = owner(conn, key)
            target = address(*key)
            if key[0] == "pg_type" and old != after:
                require(owner(conn, ("pg_type", companion)) == (after, None), key)
                effect = dict(typeOwner=dict(target=target, companion=address("pg_type", companion),
                                             before=old, after=after))
            else:
                effect = dict(owner=dict(target=target, before=old, after=after,
                                         beforeAcl=before_acl, afterAcl=after_acl))
        elif text.startswith("ALTER EXTENSION "):
            current = membership(conn)
            added, = [item for item in current if item not in members]
            require(len(current) == len(members)+1, current)
            effect = dict(addMember=dict(extensionOid=13662, target=added))
        elif text.startswith("DROP EXTENSION "):
            require(conn.execute("""
                SELECT NOT EXISTS(TABLE pg_extension) AND NOT EXISTS(SELECT FROM pg_language WHERE oid=13666)
                AND NOT EXISTS(SELECT FROM pg_proc WHERE oid IN (13663,13664,13665))
                AND NOT EXISTS(SELECT FROM pg_depend WHERE refclassid='pg_extension'::regclass AND refobjid=13662)
            """).fetchone() == (True,), "incomplete extension removal")
            effect = dict(dropExtension=dict(name="plpgsql", oid=13662, members=members))
        elif text.startswith("DROP COLLATION "):
            now = collations(conn)
            require(now < original, text)
            (schema, name, encoding), = original - now
            effect = dict(dropCollation=dict(schema=schema, name=name, encoding=encoding))
        else:
            raise AssertionError(("unexpected success", text))
        return "00000", "rollback", effect


def check(binary, local_bin, empty):
    empty.write_text('{"tables":[]}')
    pairs = [(sql, typed(binary, sql)[1]) for sql, _, _ in CASES]
    require(digest(encoded(pairs)) == REVIEWED, "unreviewed SQL or rendering")
    observed, counts = [], Counter()
    with local_cluster(local_bin) as conn:
        inventory(conn)
        for (sql, canonical), (_, code, key) in zip(pairs, CASES, strict=True):
            first, second = (run(conn, text, key) for text in (sql, canonical))
            require(first == second and first[0] == code, (sql, first, second, code))
            observed.append(first)
        inventory(conn)
    require(digest(encoded(observed)) == NATIVE, ("stock transition changed", digest(encoded(observed))))
    for (sql, canonical), (state, _, effect) in zip(pairs, observed, strict=True):
        for text in (sql, canonical):
            typed_result, stable = typed(binary, text)
            require(canonical == stable, text)
            compact = typed(binary, text, empty)[0]
            if sql == "DROP INDEX CONCURRENTLY IF EXISTS pg_type_oid_index CASCADE":
                require(compact["status"] == "invalid" and compact["diagnostic"]["code"] == "object_drop.impossible"
                        and compact["staticContract"]["kind"] == "object-drop-prerequisites", (text, compact))
            elif sql.startswith(("COMMENT ON TYPE information_schema.", "COMMENT ON DOMAIN information_schema.",
                                 "ALTER LANGUAGE plpgsql OWNER TO no_such_role", "ALTER EXTENSION plpgsql ADD ")):
                from check_stock_addresses_cli import restore
                restore(compact, state)
                if state == "00000":
                    member = compact["addressLookup"]
                    change = effect["addMember"]
                    require(member["kind"] == "membership" and member["extensionOid"] == change["extensionOid"]
                            and all(member[k] == v for k, v in change["target"].items())
                            and not compact["catalogUnchanged"], (text, compact, effect))
            elif sql.startswith("DROP TYPE pg_catalog."):
                from check_object_visibility_cli import restore
                restore(compact, state)
            else:
                from check_initial_standalone_objects_cli import restore as prior_object
                prior_object(compact, state, fresh=typed_result)
            for tier in ("contract", "checked"):
                result = assurance(binary, text, tier)
                if tier == "contract":
                    require(typed_result == result, (text, typed_result, result))
                if state == "00000":
                    expected = "valid" if tier == "contract" else "checked"
                    require(result["status"] == expected and result["externalConditions"] and
                            encoded(result["outputInitialChange"]) == encoded(effect), (text, result, effect))
                    same = "owner" in effect and effect["owner"]["before"] == effect["owner"]["after"]
                    require(result.get("catalogUnchanged", False) == same, (text, result))
                else:
                    expected = "invalid" if tier == "contract" else "rejected"
                    require(result["status"] == expected and result["evidence"] == "none" and
                            result["diagnostic"]["code"] == "postgresql." + state, (text, result, state))
        counts[state] += 1
    passive = sum(sql.startswith("DROP INDEX CONCURRENTLY ") for sql, _ in pairs)
    return dict(states=dict(counts), reviewed_sha256=REVIEWED, observations_sha256=NATIVE,
                rollback_pairs=len(pairs)-passive, passive_concurrent_pairs=passive)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    binary_sha = digest(args.binary.read_bytes())
    with TemporaryDirectory() as tmp:
        report = check(args.binary, args.local_bin, Path(tmp) / "empty.json")
    require(binary_sha == digest(args.binary.read_bytes()), "binary changed during replay")
    print(json.dumps(dict(binary_sha256=binary_sha, **report), sort_keys=True))


if __name__ == "__main__":
    main()
