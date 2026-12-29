#!/usr/bin/env python3
"""Check the first PG16.15 lookup error or the complete projected object change.

The only commands executed are pinned, single-command, rollback-only SQL
in a private temporary cluster. No connected subscription, foreign connection,
extension installation or library loading is exercised by this gate.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
import check_initial_access_cli as access
from check_initial_database_transitions_cli import local_cluster
from check_initial_definitions_cli import typed
import check_initial_replication_cli as replication
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance


# Both forms and their expected SQLSTATEs and addresses are pinned before
# dispatch. The authorization set is separate from the passive probes.
# The same ALTER EXTENSION ADD FUNCTION appears standalone and inside a
# script. Both sites are replayed independently against the fresh snapshot.
CASES = [
    ("ALTER EXTENSION plpgsql ADD TYPE numeric(5,1+1)", "42601", None),
    ("ALTER EXTENSION plpgsql DROP FUNCTION fun(int)", "42883", None),
    ("ALTER EXTENSION plpgsql ADD FUNCTION fun(int)", "42883", None),
    ("ALTER EXTENSION plpgsql DROP PROCEDURE p()", "42883", None),
    ("ALTER EXTENSION plpgsql ADD FUNCTION fun(text)", "42883", None),
    ("ALTER EXTENSION plpgsql ADD FUNCTION fun(int)", "42883", None),
    ("CREATE CAST (regclass AS regtype) WITHOUT FUNCTION", "00000", None),
    ("CREATE CAST (numeric(12,2) AS uuid) WITH INOUT", "00000", None),
    ("CREATE EVENT TRIGGER watcher ON ddl_command_end WHEN TAG IN ('alter table','CREATE TYPE','ALTER TABLE') EXECUTE FUNCTION events.h()", "3F000", None),
    ("CREATE EVENT TRIGGER watcher ON sql_drop EXECUTE PROCEDURE events.h()", "3F000", None),
    ("CREATE EVENT TRIGGER denied ON sql_drop EXECUTE FUNCTION events.h()", "3F000", None),
    ("CREATE FOREIGN TABLE dup (x int,x text) SERVER loopback", "42701", None),
    ("CREATE FOREIGN TABLE bad (ctid integer) SERVER loopback", "42701", None),
    ("CREATE FOREIGN TABLE def (n bigint DEFAULT 7 NOT NULL) SERVER handlerless", "42704", None),
    ("COMMENT ON DATABASE postgres IS 'comment'", "00000", ('pg_database', 5)),
    ("COMMENT ON TABLESPACE pg_default IS NULL", "00000", ('pg_tablespace', 1663)),
    ("DROP FUNCTION count", "42725", None),
    ("DROP FUNCTION plpgsql_call_handler", "2BP01", None),
    ("GRANT ALL ON DATABASE postgres TO PUBLIC", "00000", None),
    ("GRANT EXECUTE ON FUNCTION abs(integer) TO PUBLIC", "00000", None),
    ("GRANT SET ON PARAMETER trace_sort TO PUBLIC", "00000", None),
    ("GRANT SELECT (proname) ON pg_proc TO PUBLIC", "00000", None),
    ("GRANT SELECT ON pg_proc, pg_authid TO PUBLIC", "00000", None),
    ("CREATE CAST (integer AS text) WITH INOUT", "00000", None),
    ("DROP FUNCTION IF EXISTS absent(), pg_catalog.random()", "2BP01", None),
    ("DROP INDEX IF EXISTS pg_class_oid_index", "42501", None),
    ("DROP TABLE IF EXISTS missing,pg_class", "42501", None),
    ("DROP EXTENSION IF EXISTS plpgsql", "00000", None),
    ("DROP COLLATION IF EXISTS \"C\"", "2BP01", None),
    ("DROP TYPE pg_catalog.pg_roles", "2BP01", None),
    ("DROP TEXT SEARCH DICTIONARY simple", "2BP01", None),
    ("DROP CONVERSION iso_8859_1_to_utf8", "2BP01", None),
    ("ALTER LANGUAGE plpgsql OWNER TO CURRENT_USER", "00000", ('pg_language', 13666)),
    ("ALTER TYPE pg_catalog.int4 OWNER TO CURRENT_USER", "00000", ('pg_type', 23)),
    ("ALTER SCHEMA public OWNER TO SESSION_USER", "00000", ('pg_namespace', 2200)),
    ("ALTER OPERATOR FAMILY integer_ops USING btree OWNER TO CURRENT_ROLE", "00000", ('pg_opfamily', 1976)),
    ("ALTER FUNCTION pg_catalog.abs(int) OWNER TO CURRENT_USER", "00000", ('pg_proc', 1397)),
    ("COMMENT ON TYPE information_schema.cardinal_number IS NULL", "00000", ('pg_type', 13324)),
    ("CREATE PUBLICATION demo FOR TABLE pg_class_oid_index", "42809", None),
    ("REVOKE USAGE ON LANGUAGE sql, plpgsql FROM PUBLIC", "00000", None),
    ("CREATE SUBSCRIPTION bad CONNECTION '' PUBLICATION a WITH (connect=false,slot_name='Bad')", "42602", None),
    ("ALTER EXTENSION plpgsql ADD FUNCTION extmember()", "42883", None),
    ("ALTER POLICY modify ON items TO PUBLIC, missing_after_public", "42P01", None),
    ("TRUNCATE pg_catalog.pg_class", "42501", None),
    ("TRUNCATE pg_temp.items", "3F000", None),
    ("TRUNCATE postgres.front.items", "3F000", None),
    ("TRUNCATE otherdb.front.items", "0A000", None),
    ("ALTER EXTENSION plpgsql DROP FUNCTION nonexistent_fn(text, integer)", "42883", None),
    ("ALTER EXTENSION plpgsql ADD PROCEDURE public.unavailable(text)", "42883", None),
    ("CREATE EVENT TRIGGER e ON ddl_command_start EXECUTE FUNCTION missing_schema.start_fn()", "3F000", None),
    ("CREATE FOREIGN TABLE f (a integer, b text, a bigint) SERVER absent_server", "42701", None),
    ("CREATE FOREIGN TABLE f (a integer, tableoid integer) SERVER absent_server", "42701", None),
    ("CREATE FOREIGN TABLE f (i smallint DEFAULT 1, t text) SERVER absent_server", "42704", None),
    ("COMMENT ON TABLESPACE pg_global IS 'stock'", "00000", ('pg_tablespace', 1664)),
    ("COMMENT ON DATABASE template1 IS NULL", "00000", ('pg_database', 1)),
    ("COMMENT ON DOMAIN information_schema.character_data IS 'descriptor'", "00000", ('pg_type', 13327)),
    ("DROP FUNCTION pg_catalog.count", "42725", None),
    ("DROP FUNCTION IF EXISTS pg_catalog.plpgsql_call_handler()", "2BP01", None),
    ("DROP FUNCTION IF EXISTS random(), skipped(integer)", "2BP01", None),
    ("DROP INDEX pg_catalog.pg_type_oid_index", "42501", None),
    ("DROP TABLE pg_catalog.pg_type", "42501", None),
    ("DROP COLLATION pg_catalog.\"POSIX\"", "2BP01", None),
    ("DROP TYPE pg_catalog.pg_class", "2BP01", None),
    ("DROP TEXT SEARCH DICTIONARY pg_catalog.simple", "2BP01", None),
    ("DROP CONVERSION pg_catalog.utf8_to_iso_8859_1", "2BP01", None),
    ("ALTER LANGUAGE sql OWNER TO CURRENT_ROLE", "00000", ('pg_language', 14)),
    ("ALTER TYPE pg_catalog.text OWNER TO CURRENT_USER", "00000", ('pg_type', 25)),
    ("ALTER OPERATOR FAMILY pg_catalog.integer_ops USING hash OWNER TO SESSION_USER", "00000", ('pg_opfamily', 1977)),
    ("ALTER FUNCTION abs(bigint) OWNER TO CURRENT_ROLE", "00000", ('pg_proc', 1396)),
    ("ALTER FUNCTION pg_catalog.abs(numeric) OWNER TO CURRENT_USER", "00000", ('pg_proc', 1705)),
    ("CREATE CAST (regtype AS regclass) WITHOUT FUNCTION AS ASSIGNMENT", "00000", None),
    ("CREATE CAST (uuid AS numeric) WITH INOUT", "00000", None),
    ("CREATE CAST (text AS integer) WITH INOUT", "00000", None),
    ("GRANT CONNECT, TEMPORARY ON DATABASE postgres TO PUBLIC", "00000", None),
    ("GRANT SELECT (proname,prosrc) ON pg_catalog.pg_proc TO PUBLIC", "00000", None),
    ("REVOKE SELECT ON TABLE pg_proc,pg_description FROM PUBLIC", "00000", None),
    ("GRANT EXECUTE ON FUNCTION pg_catalog.abs(int) TO CURRENT_ROLE", "00000", None),
    ("REVOKE EXECUTE ON FUNCTION pg_catalog.abs(int) FROM PUBLIC", "00000", None),
    ("GRANT SET ON PARAMETER trace_sort TO CURRENT_USER", "00000", None),
    ("GRANT USAGE ON LANGUAGE sql,plpgsql TO PUBLIC", "00000", None),
    ("ALTER POLICY change ON missing_table TO PUBLIC,missing_role", "42P01", None),
    ("TRUNCATE TABLE pg_catalog.pg_type", "42501", None),
    ("TRUNCATE pg_temp.no_such_table", "3F000", None),
    ("TRUNCATE postgres.absent.tbl", "3F000", None),
    ("TRUNCATE elsewhere.public.tbl", "0A000", None),
    ("CREATE PUBLICATION demo FOR TABLE pg_catalog.pg_type_oid_index", "42809", None),
    ("CREATE SUBSCRIPTION offline CONNECTION '' PUBLICATION remote WITH (connect=false,slot_name='BAD_NAME')", "42602", None),
    ("CREATE SUBSCRIPTION offline CONNECTION '' PUBLICATION remote WITH (slot_name='slot_8',connect=false)", "00000", None),
    ("CREATE SUBSCRIPTION offline CONNECTION '' PUBLICATION remote WITH (connect=false,enabled=true)", "42601", None),
    ("CREATE SUBSCRIPTION offline CONNECTION '' PUBLICATION remote WITH (connect=false,copy_data=true)", "42601", None),
    ("CREATE SUBSCRIPTION offline CONNECTION '' PUBLICATION duplicate,duplicate WITH (connect=false)", "42710", None),
    ("CREATE FOREIGN TABLE f (n int, n int) SERVER s", "42701", None),
    ("DROP TABLE IF EXISTS pg_class", "42501", None),
    ("DROP TABLE IF EXISTS pg_roles", "42809", None),
    ("DROP TABLE pg_class", "42501", None),
    ("DROP TABLE pg_class_oid_index", "42809", None),
    ("DROP TABLE IF EXISTS pg_catalog.pg_roles", "42809", None),
    ("DROP TABLE IF EXISTS missing,pg_catalog.pg_roles", "42809", None),
    ("DROP INDEX pg_type", "42809", None),
    ("DROP INDEX IF EXISTS pg_catalog.pg_roles", "42809", None),
]
GUARDS = [
    "ALTER EXTENSION plpgsql ADD FUNCTION pg_catalog.abs(integer)",
    "ALTER EXTENSION plpgsql ADD TYPE pg_catalog.text",
    "CREATE CAST (timestamp AS uuid) WITH INOUT",
    "CREATE CAST (numeric AS uuid) WITHOUT FUNCTION",
    "CREATE EVENT TRIGGER watcher ON sql_drop EXECUTE FUNCTION pg_catalog.version()",
    "CREATE FOREIGN TABLE uncertain (n date DEFAULT 1) SERVER absent_server",
    "COMMENT ON TYPE information_schema.unknown IS NULL",
    "DROP FUNCTION abs(text)",
    "DROP FUNCTION pg_catalog.now()",
    "GRANT ALL ON TABLESPACE pg_default TO PUBLIC",
    "GRANT EXECUTE ON FUNCTION abs(bigint) TO PUBLIC",
    "GRANT SELECT (pronargs) ON pg_proc TO PUBLIC",
    "GRANT SELECT ON pg_proc,pg_attribute TO PUBLIC",
    "DROP INDEX CONCURRENTLY IF EXISTS pg_type_oid_index",
    "DROP EXTENSION plpgsql CASCADE",
    "DROP COLLATION IF EXISTS \"en-x-icu\"",
    "DROP TYPE pg_catalog.pg_roles CASCADE",
    "DROP TEXT SEARCH DICTIONARY english_stem",
    "DROP CONVERSION iso_8859_1_to_utf8,missing",
    "ALTER LANGUAGE plpgsql OWNER TO pg_monitor",
    "ALTER TYPE pg_catalog.int4 OWNER TO pg_monitor",
    "ALTER SCHEMA public OWNER TO pg_monitor",
    "ALTER OPERATOR FAMILY integer_ops USING btree OWNER TO pg_monitor",
    "ALTER FUNCTION pg_catalog.abs(int) OWNER TO pg_monitor",
    "CREATE PUBLICATION demo FOR TABLE pg_class_oid_index (oid)",
    "TRUNCATE TABLE information_schema.tables",
    "CREATE SUBSCRIPTION demo CONNECTION 'host=one host=two' PUBLICATION remote",
    "CREATE SUBSCRIPTION demo CONNECTION 'dbname=missing' PUBLICATION remote WITH (slot_name='Bad')",
    "CREATE SUBSCRIPTION demo CONNECTION '' PUBLICATION remote,remote",
    "CREATE SUBSCRIPTION demo CONNECTION '' PUBLICATION remote WITH (connect=true,connect=true)",
    "CREATE SUBSCRIPTION demo CONNECTION 'port=5432' PUBLICATION remote WITH (run_as_owner=true)",
    "CREATE SUBSCRIPTION demo CONNECTION '' PUBLICATION remote WITH (connect=false,slot_name='NONE')",
    "CREATE SUBSCRIPTION demo CONNECTION '' PUBLICATION remote WITH (connect=false,slot_name='ok',binary=true)",
    "DROP TABLE IF EXISTS missing,information_schema.tables",
]

REVIEWED = "1a26afde5a8141d7a662a3ad65e6398a2709a6e5f2259fa980adab5f5c6d7d63"
NATIVE = "c272c6d9d7229fce8dfe934fcc94f58ebd7244795f4d1d5d84121ea8cce31481"


def request(name="demo", publications=("remote",), *, key=None, port=None, enabled=True, create=True,
            slot="", copy=True, binary=False):
    return dict(subscription=name, publications=list(publications), connectionKey=key, port=port,
                enabled=enabled, createSlot=create, slotName=name if slot == "" else slot, copyData=copy, binary=binary)


# Connection prerequisites only. These requests are never executed by the
# server. Keep the expected plans independent of the parser and checker.
REQUESTS = [
    ("CREATE SUBSCRIPTION demo CONNECTION 'port=65535' PUBLICATION remote",
     request(key="port", port=65535)),
    ("CREATE SUBSCRIPTION demo CONNECTION 'port=1' PUBLICATION remote",
     request(key="port", port=1)),
    ("CREATE SUBSCRIPTION demo CONNECTION 'requiressl=1' PUBLICATION remote",
     request(key="requiressl")),
    ("CREATE SUBSCRIPTION demo CONNECTION 'host=localhost' PUBLICATION remote",
     request(key="host")),
    ("CREATE SUBSCRIPTION demo CONNECTION 'dbname=missing' PUBLICATION remote WITH (slot_name=none,enabled=false,create_slot=false)",
     request(key="dbname", enabled=False, create=False, slot=None)),
    ("CREATE SUBSCRIPTION demo CONNECTION 'dbname=missing' PUBLICATION remote WITH (slot_name=other)",
     request(key="dbname", slot="other")),
    ("CREATE SUBSCRIPTION demo CONNECTION '' PUBLICATION remote",
     request()),
    ("CREATE SUBSCRIPTION demo CONNECTION '' PUBLICATION remote WITH (connect=true)",
     request()),
    ("CREATE SUBSCRIPTION linked CONNECTION '' PUBLICATION remote",
     request("linked")),
    ("CREATE SUBSCRIPTION request CONNECTION 'port=5432' PUBLICATION a,b WITH (binary=true,copy_data=false)",
     request("request", ("a", "b"), key="port", port=5432, copy=False, binary=True)),
    ("CREATE SUBSCRIPTION request CONNECTION 'requiressl=0' PUBLICATION a WITH (enabled=false)",
     request("request", ("a",), key="requiressl", enabled=False)),
    ("CREATE SUBSCRIPTION request CONNECTION 'host=example.invalid' PUBLICATION a WITH (create_slot=false,slot_name=prior)",
     request("request", ("a",), key="host", create=False, slot="prior")),
]
REQUEST_HASH = "817babcdc3ce279e2609afd6ebdd0adac4dac6bd28f96609dcad7ca04f974950"


def address(catalog, oid):
    return {"catalog": catalog, "oid": oid, "subId": 0}


def membership(conn):
    rows = conn.execute("""
        SELECT classid::regclass::text,objid,objsubid
        FROM pg_depend WHERE refclassid='pg_extension'::regclass
          AND refobjid=(SELECT oid FROM pg_extension WHERE extname='plpgsql')
          AND deptype='e' ORDER BY 1,2
        """).fetchall()
    require(all(sub == 0 for _, _, sub in rows), rows)
    return [address(cat, oid) for cat, oid, _ in rows]


def initial(conn):
    require(conn.autocommit and conn.info.server_version == 160015 and conn.execute("""
        SELECT current_schemas(true)='{pg_catalog,public}'::name[]
          AND current_setting('allow_system_table_mods')='off'
          AND NOT EXISTS(TABLE pg_event_trigger) AND NOT EXISTS(TABLE pg_foreign_server)
          AND NOT EXISTS(TABLE pg_foreign_data_wrapper) AND NOT EXISTS(TABLE pg_default_acl)
          AND NOT EXISTS(TABLE pg_parameter_acl) AND NOT EXISTS(TABLE pg_subscription)
          AND NOT EXISTS(TABLE pg_replication_origin) AND NOT EXISTS(TABLE pg_publication)
          AND NOT EXISTS(SELECT FROM pg_type WHERE typnamespace='public'::regnamespace)
          AND NOT EXISTS(SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace)
          AND NOT EXISTS(SELECT FROM pg_class WHERE relnamespace='public'::regnamespace)
          AND NOT EXISTS(SELECT FROM pg_stat_activity WHERE pid<>pg_backend_pid() AND backend_type='client backend')
          AND NOT EXISTS(SELECT FROM pg_roles WHERE rolname<>'sqlean_test' AND rolname !~ '^pg_')
          AND (SELECT array_agg(extname) FROM pg_extension)='{plpgsql}'::name[]
          AND (SELECT oid FROM pg_extension WHERE extname='plpgsql')=13662
          AND pg_my_temp_schema()=0
        """).fetchone() == (True,), "expected isolated stock catalog")


def stock(conn):
    initial(conn)
    require(conn.execute("""
        SELECT NOT EXISTS(SELECT FROM pg_class c LEFT JOIN pg_type t
          ON t.typname=c.relname AND t.typnamespace=c.relnamespace
          WHERE c.relnamespace='pg_catalog'::regnamespace AND NOT
           (c.relkind='i' AND c.reltype=0 AND t.oid IS NULL OR
            c.relkind IN ('r','v') AND t.oid IS NOT NULL AND c.reltype=t.oid AND t.typrelid=c.oid AND t.typtype='c'))
          AND (SELECT count(*)=128 AND max(oid)<12000 FROM pg_conversion)
          AND (SELECT oid FROM pg_ts_dict WHERE dictname='simple')=3765
          AND (SELECT count(*)=3 FROM pg_collation WHERE collnamespace='pg_catalog'::regnamespace
                AND collname IN ('C','POSIX','default') AND oid<12000)
          AND EXISTS(SELECT FROM pg_settings WHERE name='trace_sort')
          AND NOT EXISTS(SELECT FROM pg_cast WHERE oid>=16384)
        """).fetchone() == (True,), "unexpected pg_catalog relation kinds, pins or GUC build")
    require(conn.execute("""
        SELECT oid,proname,proargtypes::text,prokind FROM pg_proc
        WHERE pronamespace='pg_catalog'::regnamespace AND proowner=10 AND proacl IS NULL
          AND proname IN ('abs','random','count','plpgsql_call_handler','plpgsql_validator','plpgsql_inline_handler')
        ORDER BY oid
        """).fetchall() == [
            (1394, "abs", "700", "f"), (1395, "abs", "701", "f"), (1396, "abs", "20", "f"),
            (1397, "abs", "23", "f"), (1398, "abs", "21", "f"), (1598, "random", "", "f"),
            (1705, "abs", "1700", "f"), (2147, "count", "2276", "a"), (2803, "count", "", "a"),
            (13663, "plpgsql_call_handler", "", "f"), (13664, "plpgsql_inline_handler", "2281", "f"),
            (13665, "plpgsql_validator", "26", "f")], "routine identities")
    require(conn.execute("""
        SELECT typname,oid,typlen,typbyval,typalign,typarray FROM pg_type
        WHERE typnamespace='pg_catalog'::regnamespace AND typisdefined AND typtype='b' AND typowner=10
          AND typname IN ('regclass','regtype','int4','numeric','text','uuid') ORDER BY oid
        """).fetchall() == [
            ("int4", 23, 4, True, "i", 1007), ("text", 25, -1, False, "i", 1009),
            ("numeric", 1700, -1, False, "i", 1231), ("regclass", 2205, 4, True, "i", 2210),
            ("regtype", 2206, 4, True, "i", 2211), ("uuid", 2950, 16, False, "c", 2951)], "cast type layouts")
    require(conn.execute("""
        SELECT typname,oid,obj_description(oid,'pg_type') FROM pg_type
        WHERE typnamespace='information_schema'::regnamespace AND typtype='d' ORDER BY oid
        """).fetchall() == [("cardinal_number", 13324, None), ("character_data", 13327, None),
                             ("sql_identifier", 13329, None), ("time_stamp", 13335, None),
                             ("yes_or_no", 13337, None)], "information_schema domains")
    require(conn.execute("""
        SELECT datname,oid,shobj_description(oid,'pg_database') FROM pg_database
        WHERE datdba=10 ORDER BY oid
        """).fetchall() == [("template1", 1, "default template for new databases"),
                             ("template0", 4, "unmodifiable empty database"),
                             ("postgres", 5, "default administrative connection database")],
            "shared database addresses and descriptions")
    require(conn.execute("""
        SELECT spcname,oid,shobj_description(oid,'pg_tablespace') FROM pg_tablespace
        WHERE spcowner=10 ORDER BY oid
        """).fetchall() == [("pg_default", 1663, None), ("pg_global", 1664, None)],
            "shared tablespace addresses and descriptions")
    require(conn.execute("""
        SELECT lanname,oid FROM pg_language WHERE lanowner=10 AND lanacl IS NULL ORDER BY oid
        """).fetchall() == [("internal", 12), ("c", 13), ("sql", 14), ("plpgsql", 13666)],
            "stock language identities")
    require(conn.execute("""
        SELECT f.oid,a.amname FROM pg_opfamily f JOIN pg_am a ON a.oid=f.opfmethod
        WHERE f.opfname='integer_ops' AND f.opfnamespace='pg_catalog'::regnamespace
          AND f.opfowner=10 AND a.amname IN ('btree','hash') ORDER BY f.oid
        """).fetchall() == [(1976, "btree"), (1977, "hash")], "stock integer operator families")
    require(conn.execute("""
        SELECT oid,pg_get_userbyid(nspowner) FROM pg_namespace WHERE nspname='public'
        """).fetchall() == [(2200, "pg_database_owner")], "public schema identity")
    require(conn.execute("""
        SELECT castsource,casttarget FROM pg_cast
        WHERE castsource IN (23,25,1700,2205,2206,2950) AND casttarget IN (23,25,1700,2205,2206,2950)
        ORDER BY 1,2
        """).fetchall() == [(23, 1700), (23, 2205), (23, 2206), (25, 2205), (1700, 23),
                            (1700, 1700), (2205, 23), (2206, 23)], "occupied cast addresses")
    require(membership(conn) == [address("pg_language", 13666)] +
            [address("pg_proc", n) for n in (13663, 13664, 13665)], "extension member addresses")


def privileges(conn):
    state, templates = access.snapshot(conn)
    require(not templates, "unexpected default privileges")
    # Extend the ordinary initial ACL inventory with the database and
    # function addresses used by these statements.
    for kind, name, owner, grantor, grantee, priv, option in conn.execute("""
        WITH rows(kind,name,owner,acl) AS (
            SELECT 'database',datname::text,datdba,coalesce(datacl,acldefault('d',datdba))
              FROM pg_database WHERE datname='postgres'
            UNION ALL
            SELECT 'routine',oid::text,proowner,coalesce(proacl,acldefault('f',proowner))
              FROM pg_proc WHERE oid=1397)
        SELECT kind,name,pg_get_userbyid(owner),pg_get_userbyid(g.grantor),
          CASE WHEN g.grantee<>0 THEN pg_get_userbyid(g.grantee) END,lower(g.privilege_type),g.is_grantable
        FROM rows LEFT JOIN LATERAL aclexplode(acl) g ON true"""):
        access.rights(state.setdefault((kind, name, None, owner), []), owner, grantor, grantee, priv, option)
    return state


def owner(conn, key):
    (cat, oid) = key
    (name, has_acl), = conn.execute("""
        WITH inventory(cat,oid,owner,acl) AS (
          SELECT 'pg_language',oid,lanowner,lanacl FROM pg_language
          UNION ALL SELECT 'pg_namespace',oid,nspowner,nspacl FROM pg_namespace
          UNION ALL SELECT 'pg_type',oid,typowner,typacl FROM pg_type
          UNION ALL SELECT 'pg_proc',oid,proowner,proacl FROM pg_proc
          UNION ALL SELECT 'pg_opfamily',oid,opfowner,NULL::aclitem[] FROM pg_opfamily)
        SELECT pg_get_userbyid(owner),acl IS NOT NULL FROM inventory WHERE cat=%s AND oid=%s
        """, (cat, oid)).fetchall()
    if not has_acl:
        return name, None
    require(cat == "pg_namespace" and oid == 2200, key)
    grants = [dict(grantee=g, grantor=r, privilege=p) for g, r, p in conn.execute("""
        SELECT CASE WHEN grantee<>0 THEN pg_get_userbyid(grantee) END,
               pg_get_userbyid(grantor),lower(privilege_type)
        FROM pg_namespace,LATERAL aclexplode(nspacl) WHERE oid=2200 AND NOT is_grantable
        ORDER BY 1,3
        """)]
    return name, grants


def description(conn, key):
    cat, oid = key
    shared = cat in ("pg_database", "pg_tablespace")
    query = "SELECT shobj_description(%s,%s)" if shared else "SELECT obj_description(%s,%s)"
    return conn.execute(query, (oid, cat)).fetchone()[0]


def added_cast(conn):
    (src, dst, method, context, fn, clean), = conn.execute("""
        SELECT castsource,casttarget,castmethod,castcontext,nullif(castfunc::oid,0),
          NOT EXISTS(SELECT FROM pg_depend WHERE classid='pg_cast'::regclass AND objid=c.oid
                    OR refclassid='pg_cast'::regclass AND refobjid=c.oid)
        FROM pg_cast c WHERE oid>=16384""").fetchall()
    require(clean, "unexpected dependencies or extension membership")
    return {"cast": dict(source=src, target=dst, method=method, context=context, function=fn,
                         dependencies=[], pinned=False, extension=False, dependents=False)}


def observe(conn, text, key, repl):
    import psycopg
    initial(conn)
    require(";" not in text.removesuffix(";"), "multiple commands")
    if text.startswith("CREATE SUBSCRIPTION "):
        require("CONNECTION '' PUBLICATION" in text and replication.disconnected(text),
                "connected subscription cannot be tested")
    with conn.transaction(force_rollback=True):
        conn.execute("SET LOCAL statement_timeout='3s'")
        if text.startswith("COMMENT "):
            old = description(conn, key)
        elif text.startswith("ALTER ") and " OWNER TO " in text:
            old_owner, old_acl = owner(conn, key)
        elif text.startswith("DROP EXTENSION "):
            members = membership(conn)
        try:
            conn.execute(text, prepare=False)
        except psycopg.Error as exc:
            return exc.sqlstate, exc.diag.source_function, None
        if text.startswith("COMMENT "):
            effect = dict(address=address(*key), before=old, after=description(conn, key))
        elif text.startswith("ALTER ") and " OWNER TO " in text:
            after, acl = owner(conn, key)
            effect = {"owner": dict(target=address(*key), before=old_owner, after=after,
                                    beforeAcl=old_acl, afterAcl=acl)}
        elif text.startswith("DROP EXTENSION "):
            require(conn.execute("""
                SELECT NOT EXISTS(TABLE pg_extension) AND NOT EXISTS(SELECT FROM pg_language WHERE oid=13666)
                AND NOT EXISTS(SELECT FROM pg_proc WHERE oid IN (13663,13664,13665))
                AND NOT EXISTS(SELECT FROM pg_depend WHERE refclassid='pg_extension'::regclass AND refobjid=13662)
                """).fetchone() == (True,), "incomplete extension removal")
            effect = {"dropExtension": dict(name="plpgsql", oid=13662, members=members)}
        elif text.startswith("CREATE CAST "):
            effect = added_cast(conn)
        elif text.startswith(("GRANT ", "REVOKE ")):
            effect = access.normalized(privileges(conn))
        elif text.startswith("CREATE SUBSCRIPTION "):
            effect = replication.inventory(conn, repl, text)
        else:
            raise AssertionError(("unexpected success", text))
        return "00000", None, effect


def replay(bins, pairs):
    require(digest(encoded(pairs)) == REVIEWED, "changed command, rendering, address or SQLSTATE")
    records = []
    with local_cluster(bins) as conn:
        stock(conn)
        before = privileges(conn)
        repl = replication.initial(conn)
        for query, rendered, code, key in pairs:
            first, second = (observe(conn, text, key, repl) for text in (query, rendered))
            require(first == second and first[0] == code, (query, first, second, code))
            records.append(first)
        stock(conn)
        require(access.normalized(privileges(conn)) == access.normalized(before) and
                replication.initial(conn) == repl, "effect escaped rollback")
    require(digest(encoded([access.normalized(before), records])) == NATIVE, "changed stock action observations")
    return before, records


def describe_request(conn, text, plan):
    """Use the client libpq option parser and only Parse/Describe on the server."""
    from psycopg import pq
    from psycopg.conninfo import conninfo_to_dict

    _, raw, _ = text.split("'")[:3]
    options = conninfo_to_dict(raw)
    key = plan["connectionKey"]
    if key is None:
        expected = {}
    else:
        name, value = raw.split("=")
        require(key == name and key in ("host", "dbname", "port", "requiressl"), "unexpected connection keyword")
        expected = {key: value}
        if name == "requiressl":
            expected = {"sslmode": "require" if value == "1" else "prefer"}
        if name == "port":
            require(0 < int(value) <= 65535 and plan["port"] == int(value), "port range")
    require(options == expected, "connection lexing disagreement")
    require(conn.pgconn.prepare(b"", text.encode()).status == pq.ExecStatus.COMMAND_OK, "subscription Parse")
    desc = conn.pgconn.describe_prepared(b"")
    require(desc.status == pq.ExecStatus.COMMAND_OK and desc.nfields == 0 and desc.nparams == 0,
            "subscription Describe")


def passive(bins, requests):
    require(digest(encoded(requests)) == REQUEST_HASH, "changed Parse/Describe pairs or plans")
    with local_cluster(bins) as conn:
        before = replication.initial(conn)
        for source, canonical, plan in requests:
            for text in (source, canonical):
                describe_request(conn, text, plan)
                require(before == replication.initial(conn), "unexpected replication effect")


def check_request(result, plan, executable=False):
    if "runAsOwner" not in plan:
        plan = dict(plan, runAsOwner=False)
    require(result["profile"] == "sqlean-pg16-subscription-admission-v0.1" and
            result["status"] == ("checked" if executable else "valid") and
            result["assurance"] == ("executable" if executable else "declarative") and
            result["evidence"] == ("checker-acceptance" if executable else "declarative-derivation") and
            result["stage"] == "publisher-connection" and result["subscriptionRequest"] == plan and
            "outputReplicationState" not in result and "catalogUnchanged" not in result and
            any("can fail" in c and "publisher" in c for c in result["externalConditions"]), result)


def check_local_replication(binary, text, schema, supplied, code, plan=None):
    """Preserve the original catalog obligation. Never execute this text."""
    for tier in ("contract", "checked"):
        row = assurance(binary, text, tier, schema)
        if tier == "contract":
            require(row == supplied, ("typed/direct mismatch", text))
        require(row["priorDiagnostic"]["code"] == "replication.catalog"
                and row["staticContract"]["obstruction"] is None and row["externalConditions"]
                and "outputReplicationState" not in row and "replicationTransition" not in row, row)
        if code == "request":
            check_request(row, plan, tier == "checked")
        else:
            require(code in {"42602", "42809"} and row["diagnostic"]["code"] == "postgresql." + code
                    and row["status"] == ("invalid" if tier == "contract" else "rejected")
                    and "subscriptionRequest" not in row, (text, row))


def check(result, record, text, before, executable=False):
    code, _, effect = record
    valid = code == "00000"
    status = ("checked" if executable else "valid") if valid else ("rejected" if executable else "invalid")
    require(result["status"] == status and result["assurance"] == ("executable" if executable else "declarative"),
            (text, result.get("status"), result.get("diagnostic")))
    profile = "initial-objects"
    if text.startswith(("DROP TABLE ", "DROP INDEX ", "TRUNCATE ")):
        profile = "initial-administration"
    elif text.startswith("CREATE FOREIGN TABLE "):
        profile = "foreign-tables"
    elif text.startswith(("GRANT ", "REVOKE ")):
        profile = ("routine-lo-parameter-privileges"
                   if " ON PARAMETER " in text or " ON FUNCTION " in text else "object-privileges")
    elif text.startswith(("CREATE PUBLICATION ", "CREATE SUBSCRIPTION ")):
        profile = "logical-replication"
    elif text.startswith("ALTER POLICY "):
        profile = "row-policy"
    require(result["profile"] == "sqlean-pg16-" + profile + "-v0.1", (text, result["profile"]))
    if not valid:
        require(result["diagnostic"]["code"] == "postgresql." + code and
                not any(k in result for k in ["outputInitialDescription", "outputInitialChange", "outputInitialObject",
                                              "outputReplicationState", "outputForeignState", "subscriptionRequest",
                                              "outputInitialPrivileges", "initialAdministration"]), (text, result))
        return
    same = False
    if profile.endswith("-privileges"):
        observed = access.project(before, result["outputInitialPrivileges"])
        require(observed == (effect, []), (text, [x for x in observed[0] if x not in effect],
                                           [x for x in effect if x not in observed[0]]))
    elif profile == "logical-replication":
        require(replication.sorted_inventory(result["outputReplicationState"]) == effect, text)
    elif text.startswith("COMMENT "):
        require(result["outputInitialDescription"] == effect, (text, effect))
        same = effect["before"] == effect["after"]
    elif text.startswith("CREATE CAST "):
        require(result["outputInitialChange"] == {"cast": {"row": effect["cast"]}}, (text, effect))
    else:
        require(result["outputInitialChange"] == effect, (text, effect))
        same = "owner" in effect and effect["owner"]["before"] == effect["owner"]["after"]
    require(result["evidence"] == ("checker-acceptance" if executable else "declarative-derivation") and
            result["outputColumns"] == result["outputCollations"] == [] and
            result.get("catalogUnchanged", False) == same, text)


def check_subscription_exclusion(binary, sql, schema, supplied, obstruction):
    # A contradiction needs no catalog. The first SQLSTATE still depends on
    # the separate initial-database observations checked by the caller.
    for tier, status in (("contract", "invalid"), ("checked", "rejected")):
        reply = assurance(binary, sql, tier, schema)
        if tier == "contract":
            require(reply == supplied, (sql, supplied, reply))
        proof = reply["staticContract"]
        require(reply["status"] == status and reply["diagnostic"]["code"] == "replication." + obstruction and
                reply["refutation"] == "all-local-replication-catalogs" and
                proof["kind"] == "replication-prerequisites" and proof["operation"] == "subscriptionCreate" and
                proof["obstruction"] == obstruction and
                "outputReplicationState" not in reply and "subscriptionRequest" not in reply, (sql, reply))


FOREIGN_LAYOUTS = {
    "CREATE FOREIGN TABLE def (n bigint DEFAULT 7 NOT NULL) SERVER handlerless":
        ("def", "handlerless", [("n", "int8", None, True, 7)]),
    "CREATE FOREIGN TABLE f (i smallint DEFAULT 1, t text) SERVER absent_server":
        ("f", "absent_server", [("i", "int2", None, False, 1), ("t", "text", "default", False, None)]),
}


def check_foreign_layout(query, supplied, record):
    from check_foreign_table_creation_cli import inspect
    name, server, fields = FOREIGN_LAYOUTS[query]
    plan = supplied["staticContract"]
    columns = [dict(name=n, type=dict(name=t, modifier=-1, collation=coll),
                    notNull=nn, defaultValue=value, options=[]) for n, t, coll, nn, value in fields]
    # The initial database has no server. A conditional layout can still
    # specify all columns without assuming the server exists.
    require(record[0] == "42704" and plan["target"] == [name] and plan["server"] == server and
            inspect(supplied) == dict(kind="createForeignTable", owner="current-user", arrayName="_" + name,
                                      builtinUsage=[f[1] for f in fields], columns=columns,
                                      options=[], postgresFdwOptions=True), (query, supplied, record))


def main():
    from psycopg import pq
    from check_initial_privilege_controls_cli import CASES as PRIVILEGE_INPUTS, check_compact
    from check_replication_transitions_cli import check_decision

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    inputs = [args.binary, args.local_bin / "postgres"]
    hashes = [digest(p.read_bytes()) for p in inputs]
    pairs = [(query, typed(args.binary, query)[1], code, key) for query, code, key in CASES]
    requests = [(q, typed(args.binary, q)[1], plan) for q, plan in REQUESTS]
    before, records = replay(args.local_bin, pairs)
    passive(args.local_bin, requests)
    with TemporaryDirectory() as tmp:
        empty = Path(tmp) / "empty.json"
        empty.write_text('{"tables":[]}')
        for (query, canonical, _, _), record in zip(pairs, records, strict=True):
            for form in (query, canonical):
                result, stable = typed(args.binary, form)
                require(stable == canonical, ("rendering", form))
                check(result, record, form, before)
                for tier in ("contract", "checked"):
                    check(assurance(args.binary, form, tier), record, form, before, tier == "checked")
                supplied = typed(args.binary, form, empty)[0]
                if "standaloneObjects" in supplied:
                    from check_initial_standalone_objects_cli import restore as prior_object
                    prior_object(supplied, record[0], fresh=result)
                elif query.startswith("TRUNCATE ") or query in (CASES[12][0], CASES[51][0]):
                    from check_initial_cast_inputs_cli import check_ddl
                    check_ddl(supplied, record[0], query.startswith("TRUNCATE "))
                elif form.startswith("DROP TABLE ") and supplied["profile"] == "sqlean-pg16-table-ddl-v0.1":
                    # The compact, unqualified DROP TABLE syntax admits
                    # an explicitly closed user-catalog projection.
                    expected = "valid" if form.startswith("DROP TABLE IF EXISTS ") else "invalid"
                    require(supplied["status"] == expected and (expected == "valid" or
                            supplied["diagnostic"]["code"] == "ddl_missing_table"), (form, supplied))
                elif query in (CASES[11][0], CASES[50][0], CASES[91][0]):
                    # Duplicate field names are rejected before server lookup
                    # under both the initial and supplied creation contracts.
                    require(supplied["profile"] == "sqlean-pg16-catalog-checks-v0.1" and
                            supplied["status"] == "invalid" and record[0] == "42701" and
                            supplied["diagnostic"]["code"] == "postgresql.42701" and
                            supplied["externalConditions"], (form, supplied))
                elif query in FOREIGN_LAYOUTS:
                    check_foreign_layout(query, supplied, record)
                elif query in ("CREATE CAST (integer AS text) WITH INOUT", "CREATE CAST (text AS integer) WITH INOUT"):
                    projection = supplied["conversionTransition"]
                    require(record[0] == "00000" and supplied["status"] == "valid" and
                            supplied["externalConditions"] and projection["before"]["casts"] == [] and
                            projection["after"]["casts"] == [result["outputInitialChange"]["cast"]["row"]],
                            (query, supplied))
                elif query.startswith("ALTER POLICY "):
                    require(record[0] == "42P01", (query, record))
                    if form == query:
                        access.check_missing_policy_target(args.binary, query, canonical, empty, query.split()[4], supplied)
                    else:
                        require(supplied == typed(args.binary, query, empty)[0], (form, supplied))
                elif query.startswith("CREATE SUBSCRIPTION ") and record[0] in ("42601", "42710"):
                    # The two disconnected startup contradictions and the
                    # duplicate publication in the pinned stock-action set.
                    why = "startup" if record[0] == "42601" else "publications"
                    check_subscription_exclusion(args.binary, form, empty, supplied, why)
                elif query.startswith("CREATE SUBSCRIPTION "):
                    check_decision(supplied, record[0])
                elif query.startswith("CREATE PUBLICATION "):
                    check_local_replication(args.binary, form, empty, supplied, record[0])
                elif query.startswith(("GRANT ", "REVOKE ")):
                    check_compact(query, supplied)
                elif query in {"ALTER LANGUAGE plpgsql OWNER TO CURRENT_USER", "ALTER LANGUAGE sql OWNER TO CURRENT_ROLE"}:
                    require(record[0] == "00000" and supplied["status"] == "valid"
                            and supplied["catalogUnchanged"] and supplied["externalConditions"]
                            and supplied["priorDiagnostic"]["code"] == "object_owner.catalog"
                            and supplied["outputInitialChange"] == result["outputInitialChange"], (query, supplied))
                elif query in ("DROP TYPE pg_catalog.pg_roles", "DROP TYPE pg_catalog.pg_class"):
                    from check_object_visibility_cli import restore
                    require(record[0] == "2BP01" and restore(supplied, record[0])["status"] == "unsupported", query)
                elif "addressLookup" in supplied:
                    from check_stock_addresses_cli import restore
                    restore(supplied, record[0])
                    if record[0] == "00000":
                        description = result["outputInitialDescription"]
                        action = supplied["addressLookup"]
                        require(all(action[k] == v for k, v in description["address"].items())
                                and (action["before"], action["after"]) == (description["before"], description["after"]),
                                (query, supplied))
                else:
                    require(supplied["status"] == "unsupported",
                            ("fresh catalog assumptions used with explicit schema", form, supplied))
        for query, canonical, plan in requests:
            for form in (query, canonical):
                result, stable = typed(args.binary, form)
                require(stable == canonical, form)
                check_local_replication(args.binary, form, empty, typed(args.binary, form, empty)[0], "request", plan)
                check_request(result, plan)
                for tier in ("contract", "checked"):
                    check_request(assurance(args.binary, form, tier), plan, tier == "checked")
        # The dedicated cast gate also pins the decisions which are
        # independent of a fresh catalog. The other controls keep their
        # explicit-catalog opt-outs and separate projected-row checks.
        from check_initial_ownership_cli import REVIEWED_STATES
        from check_initial_subscription_options_cli import DECISIONS
        from check_initial_cast_inputs_cli import CASES as CAST_INPUTS, check_supplied
        from check_initial_type_inputs_cli import check_control
        additional = dict(CAST_INPUTS + PRIVILEGE_INPUTS)
        for query in GUARDS:
            if query in additional:
                check_control(args.binary, query, additional[query])
                supplied = typed(args.binary, query, empty)[0]
                if query in dict(CAST_INPUTS):
                    check_supplied(query, supplied, additional[query])
                else:
                    check_compact(query, supplied)
                continue
            result, canonical = typed(args.binary, query)
            expected = REVIEWED_STATES.get(query, DECISIONS.get(query, "unsupported"))
            require(result["status"] == typed(args.binary, canonical)[0]["status"] == expected, query)
            if query in REVIEWED_STATES:
                compact = typed(args.binary, query, empty)[0]
                if query.startswith(("COMMENT ON TYPE information_schema.", "ALTER EXTENSION plpgsql ADD ")):
                    from check_stock_addresses_cli import restore
                    restore(compact, "00000" if expected == "valid" else "42704")
                elif query == "DROP TYPE pg_catalog.pg_roles CASCADE":
                    from check_object_visibility_cli import restore
                    require(expected == "invalid" and restore(compact, "2BP01")["status"] == "unsupported", query)
                elif "standaloneObjects" in compact:
                    from check_initial_standalone_objects_cli import restore as prior_object
                    prior_object(compact, result.get("diagnostic", {}).get("code", "00000").removeprefix("postgresql."),
                                 fresh=result)
                else:
                    require(compact["status"] == "unsupported", query)
    counts = dict(Counter(code for code, _, _ in records))
    require([digest(p.read_bytes()) for p in inputs] == hashes, "changed binary during replay")
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in inputs}, "refusing to overwrite inputs")
        report = {"binarySha256": hashes[0], "postgresSha256": hashes[1], "serverVersion": 160015,
                  "counts": counts, "pairs": pairs, "observations": records, "clientLibpqVersion": pq.version(),
                  "parseDescribeOnly": requests, "requestSha256": REQUEST_HASH,
                  "reviewedSha256": REVIEWED, "nativeSha256": NATIVE}
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"Passed {len(records)} PG16.15 command pairs ({len({q for q, _, _, _ in pairs})} distinct), "
          f"{len(requests)} passive subscription pairs "
          f"and {len(GUARDS)} controls {counts}")


if __name__ == "__main__":
    main()
