#!/usr/bin/env python3
"""Compare stock schema, type and sequence judgments with a private PostgreSQL 16.15 database."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_domain_definitions_cli import DOMAIN_ROWS, projection
from check_create_table_initial_cli import inventory as check_collations
from check_type_definitions_cli import predicate
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require

REVIEWED = "6c7109596e8296b78fbacfcd3ef51575bdd6c05d2bc782b1b44f5d4e240884e5"
NODES = {"CreateSchemaStmt", "CreateSeqStmt", "CreateDomainStmt", "CompositeTypeStmt", "AlterDomainStmt",
         "AlterTableStmt", "AlterTypeStmt", "CreateEnumStmt", "AlterEnumStmt"}
PROFILES = {"sqlean-pg16-" + x + "-v0.1" for x in ("create-schema", "schema-elements", "type-definitions",
                                                  "domain-definitions", "enum-ddl", "sequence-ddl")}


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def applies(row):
    return (row["nativeNodeOrState"] in NODES and row.get("emptyCatalogContract", {}).get("profile") in PROFILES)


def fingerprint(pairs):
    return sha(json.dumps(sorted((node, sha(q), sha(c)) for node, q, c in pairs)))


def authorize(rows):
    pairs = [(r["nativeNodeOrState"], r["sql"], r["canonical"]) for r in rows
             if r["native"] == "accepted" and applies(r)]
    require(len(pairs) == 552 and fingerprint(pairs) == REVIEWED, "changed definition statements or rendering")
    return {text: node for node, q, c in pairs for text in (q, c)}


def namespaces(conn):
    return dict(conn.execute("""
        SELECT nspname,pg_get_userbyid(nspowner) FROM pg_namespace
        WHERE nspname !~ '^pg_(toast_)?temp_[0-9]+$'
    """).fetchall())


def registered_schema(conn, result, schema_name, owner, columns, relations):
    """Compare physical relation registration, including inherited primary indexes.

    Child copies of foreign keys are implementation details. Compare each
    independent declaration against its pg_constraint row with conparentid=0.
    """
    def observed(sql, expected):
        actual = conn.execute(sql, (schema_name,)).fetchall()
        require(sorted(actual) == sorted(expected), (schema_name, actual, expected))

    def endpoint(n):
        return {0: "MINVALUE", 2147483649: "MAXVALUE"}.get(n, str(n - 1))

    registration = result["schemaRegistration"]
    registered = {row["name"]: row for row in registration}
    require(len(registration) == len(registered) > 0 and
            sorted(registered) == sorted(row["name"] for row in result["schemaTables"]["tables"]), schema_name)
    relations_expected = [(view["name"], "v") for view in result["schemaViews"]]
    relations_expected.extend((idx, "i") for idx in result["schemaIndexes"])
    strategies, inheritance, keys, references, sequences = [], [], [], [], []
    for view in result["schemaViews"]:
        require([(n, t, nn) for rel, _, n, t, nn in columns if rel == view["name"]] ==
                [(n, "int4", False) for n in view["columns"]], view)
    for tab in result["schemaTables"]["tables"]:
        name = tab["name"]
        row = registered[name]
        strategy = row["strategy"]
        relations_expected.append((name, "p" if strategy else "r"))
        actual = [(n, t, nn) for rel, _, n, t, nn in columns if rel == name]
        require(actual == [(f["name"], f["sqlType"], f["notNull"]) for f in row["fields"]], (name, row, actual))
        require(tab["schema"] == schema_name and actual == [
            (c["name"], {"INTEGER": "int4", "TEXT": "text"}[c["type"]], not c["nullable"])
            for c in tab["columns"]], (tab, actual))
        if strategy:
            strategies.append((name, {"range": "r", "list": "l"}[strategy], row["partitionKey"], 1))
        if row["parent"]:
            parent, bound = row["parent"], row["bound"]
            if registered[parent]["strategy"] == "range":
                expr = "FOR VALUES FROM ({}) TO ({})".format(*map(endpoint, bound))
            else:
                expr = "FOR VALUES IN (" + ", ".join(map(str, bound)) + ")"
            inheritance.append((name, parent, expr))
        if row["primaryKey"]:
            relations_expected.append((name + "_pkey", "I" if strategy else "i"))
            keys.append((name, "p", row["primaryKey"]))
        for col in row["uniqueKeys"]:
            relations_expected.append((f"{name}_{col}_key", "i"))
            keys.append((name, "u", [col]))
        for ref in row["references"]:
            references.append((name, ref["columns"], ref["target"], ref["keys"], ref["deferrable"],
                               ref["deferred"], "c" if ref["updateCascade"] else "a",
                               "c" if ref["deleteCascade"] else "a"))
        for field in row["fields"]:
            if not field["sequenceKind"]:
                continue
            seq = f"{name}_{field['name']}_seq"
            identity = field["sequenceKind"] == "identity"
            relations_expected.append((seq, "S"))
            sequences.append((seq, name, field["name"], "i" if identity else "a", "a" if identity else "",
                              "integer", 1, 1, 1, 2147483647, 1, False))
    require(relations == sorted(relations_expected), (relations, relations_expected))
    observed("""
        SELECT c.relname,p.partstrat,a.attname,p.partnatts
        FROM pg_partitioned_table p JOIN pg_class c ON p.partrelid=c.oid
        JOIN pg_attribute a ON a.attrelid=c.oid AND a.attnum=p.partattrs[0]
        JOIN pg_namespace n ON c.relnamespace=n.oid WHERE n.nspname=%s
    """, strategies)
    observed("""
        SELECT c.relname,p.relname,pg_get_expr(c.relpartbound,c.oid)
        FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace JOIN pg_inherits i ON c.oid=i.inhrelid
        JOIN pg_class p ON p.oid=i.inhparent WHERE n.nspname=%s AND c.relkind IN ('p','r')
    """, inheritance)
    observed("""
        SELECT c.relname,k.contype,ARRAY(SELECT a.attname::text FROM unnest(k.conkey) WITH ORDINALITY b(num,pos)
            JOIN pg_attribute a ON a.attrelid=c.oid AND a.attnum=b.num ORDER BY b.pos)
        FROM pg_constraint k JOIN pg_class c ON k.conrelid=c.oid JOIN pg_namespace n ON n.oid=c.relnamespace
        WHERE n.nspname=%s AND k.contype IN ('p','u')
    """, keys)
    observed("""
        SELECT c.relname,ARRAY(SELECT a.attname::text FROM unnest(k.conkey) WITH ORDINALITY b(num,pos)
            JOIN pg_attribute a ON a.attrelid=c.oid AND a.attnum=b.num ORDER BY b.pos),
            t.relname,ARRAY(SELECT a.attname::text FROM unnest(k.confkey) WITH ORDINALITY b(num,pos)
            JOIN pg_attribute a ON a.attrelid=t.oid AND a.attnum=b.num ORDER BY b.pos),
            k.condeferrable,k.condeferred,k.confupdtype,k.confdeltype
        FROM pg_constraint k JOIN pg_class c ON k.conrelid=c.oid JOIN pg_class t ON k.confrelid=t.oid
        JOIN pg_namespace n ON n.oid=c.relnamespace AND n.oid=t.relnamespace
        WHERE n.nspname=%s AND k.contype='f' AND k.conparentid=0
    """, references)
    observed("""
        SELECT s.relname,t.relname,a.attname,d.deptype,a.attidentity,format_type(q.seqtypid,NULL),
               q.seqincrement,q.seqstart,q.seqmin,q.seqmax,q.seqcache,q.seqcycle
        FROM pg_sequence q JOIN pg_class s ON s.oid=q.seqrelid JOIN pg_namespace n ON s.relnamespace=n.oid
        JOIN pg_depend d ON d.objid=s.oid AND d.classid='pg_class'::regclass AND d.refclassid='pg_class'::regclass
        JOIN pg_class t ON d.refobjid=t.oid AND t.relnamespace=n.oid
        JOIN pg_attribute a ON a.attrelid=t.oid AND a.attnum=d.refobjsubid
        WHERE n.nspname=%s AND d.deptype IN ('a','i')
    """, sequences)
    return {"schema": schema_name, "owner": owner, "columns": columns,
            "relations": relations, "registration": registration}


def schema(conn, result, before):
    names = namespaces(conn)
    require({x["name"]: x["owner"] for x in result["outputNamespaces"]} == names, (result, names))
    new = names.keys() - before.keys()
    require(result["schemaCreated"] == bool(new), "wrong CREATE SCHEMA decision")
    if not new:
        return {"skipped": True}
    name, = new
    columns = conn.execute("""
        SELECT c.relname, c.relkind, a.attname, t.typname, a.attnotnull
        FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace
        JOIN pg_attribute a ON c.oid=a.attrelid JOIN pg_type t ON a.atttypid=t.oid
        WHERE n.nspname=%s AND a.attnum>0 AND NOT a.attisdropped ORDER BY c.relname COLLATE "C", a.attnum
    """, (name,)).fetchall()
    relations = conn.execute("""
        SELECT c.relname, c.relkind FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace
        WHERE n.nspname=%s ORDER BY c.relname COLLATE "C"
    """, (name,)).fetchall()
    if "schemaRegistration" in result:
        return registered_schema(conn, result, name, names[name], columns, relations)
    tables = result.get("schemaTables", {}).get("tables", [])
    views = result.get("schemaViews", [])
    sequences = result.get("schemaSequences", [])
    indexes = result.get("schemaIndexes", [])
    expected_relations = ([(x["name"], "r") for x in tables] + [(x["name"], "v") for x in views]
                          + [(x["name"], "S") for x in sequences] + [(x, "i") for x in indexes])
    require(sorted(expected_relations) == relations, (name, relations, expected_relations))
    params = conn.execute("""
        SELECT c.relname,format_type(s.seqtypid,NULL),s.seqincrement,s.seqstart,s.seqmin,s.seqmax,
               s.seqcache,s.seqcycle,c.relpersistence
        FROM pg_sequence s JOIN pg_class c ON c.oid=s.seqrelid JOIN pg_namespace n ON n.oid=c.relnamespace
        WHERE n.nspname=%s ORDER BY c.relname COLLATE "C"
    """, (name,)).fetchall()
    projected = [(x["name"], *(x["parameters"][k] for k in
                  ("type", "increment", "start", "min", "max", "cache", "cycle")), x["persistence"])
                 for x in sequences]
    require(params == sorted(projected), (params, projected))
    for table in tables:
        actual = [(n, t, nn) for rel, _, n, t, nn in columns if rel == table["name"]]
        types = {"INTEGER": "int4", "TEXT": "text", "BIGINT": "int8", "BOOLEAN": "bool"}
        expected = [(c["name"], types[c["type"]], not c["nullable"]) for c in table["columns"]]
        require(actual == expected and table["schema"] == name, (table, actual))
    for view in views:
        require(view["columns"] == [n for rel, _, n, _, _ in columns if rel == view["name"]], view)
    return {"schema": name, "owner": names[name], "columns": [list(x) for x in columns],
            "relations": [list(x) for x in relations], "sequences": [list(x) for x in params]}


def sequence(conn, result):
    row = result["outputSequence"]
    name = row["id"]["name"]
    ns = row["id"]["schema"]
    require(ns in ("public", "pg_temp"), ns)
    last, called = conn.execute('SELECT last_value, is_called FROM ' + ns + '."' +
                                name.replace('"', '""') + '"').fetchone()
    stored, = conn.execute("""
        SELECT jsonb_build_object('id',jsonb_build_object('name',relname,'schema',
                    CASE WHEN n.oid=pg_my_temp_schema() THEN 'pg_temp' ELSE n.nspname END),
          'owner',pg_get_userbyid(relowner),'params',jsonb_build_object(
            'type',seqtypid::regtype::text,'increment',seqincrement,'min',seqmin,'max',seqmax,
            'start',seqstart,'cache',seqcache,'cycle',seqcycle),
          'persistence',relpersistence,'identity',false,'ownedBy',null)
        FROM pg_class c JOIN pg_sequence s ON c.oid=s.seqrelid JOIN pg_namespace n ON n.oid=c.relnamespace
        WHERE (n.nspname='public' OR n.oid=pg_my_temp_schema()) AND relname=%s
          AND NOT EXISTS (SELECT FROM pg_depend WHERE classid='pg_class'::regclass
                          AND objid=c.oid AND deptype IN ('a','i'))
    """, (name,)).fetchone()
    stored["params"].update(last=last, called=called)
    require(stored == row, (stored, row))
    return stored


def enum_type(conn, result):
    name, arr, labels = conn.execute("""
        SELECT t.typname,a.typname,coalesce(array_agg(e.enumlabel::text ORDER BY e.enumsortorder)
                    FILTER (WHERE e.oid IS NOT NULL),'{}')
        FROM pg_type t JOIN pg_type a ON a.oid=t.typarray JOIN pg_namespace n ON n.oid=t.typnamespace
        LEFT JOIN pg_enum e ON e.enumtypid=t.oid WHERE t.typtype='e' AND n.nspname='public'
        GROUP BY t.typname,a.typname
    """).fetchone()
    catalog = {"enums": [{"name": name, "schema": "public", "labels": labels}],
               "otherTypes": [{"schema": "public", "name": arr}]}
    require(catalog == result["outputEnumCatalog"]["typeCatalog"], (catalog, result))
    return catalog


def composite(conn, result):
    name, ns, array, owner, slots, independent = conn.execute("""
        SELECT t.typname, CASE WHEN n.oid=pg_my_temp_schema() THEN 'pg_temp' ELSE n.nspname END,
               ar.typname, pg_get_userbyid(t.typowner),
               coalesce(jsonb_agg(jsonb_build_object('name',a.attname,'type',jsonb_build_object(
                 'name',b.typname,'modifier',a.atttypmod,'collation',co.collname)) ORDER BY a.attnum)
                 FILTER (WHERE a.attnum IS NOT NULL),'[]'),
               NOT EXISTS (SELECT FROM pg_class d WHERE d.reloftype=t.oid)
        FROM pg_type t JOIN pg_type ar ON ar.oid=t.typarray JOIN pg_class c ON c.oid=t.typrelid
        JOIN pg_namespace n ON n.oid=t.typnamespace
        LEFT JOIN pg_attribute a ON a.attrelid=c.oid AND a.attnum>0 AND NOT a.attisdropped
        LEFT JOIN pg_type b ON b.oid=a.atttypid LEFT JOIN pg_collation co ON co.oid=a.attcollation
        WHERE c.relkind='c' AND (n.nspname='public' OR n.oid=pg_my_temp_schema())
        GROUP BY t.oid,n.oid,ar.oid
    """).fetchone()
    stored = {"id": {"name": name, "schema": ns}, "slots": slots, "owner": owner, "independent": independent}
    require(stored == result["outputComposite"] and array == "_" + name, (stored, array, result["outputComposite"]))
    return stored


def domain(conn, result):
    state = result["outputDomainState"]
    (stored,), = conn.execute(DOMAIN_ROWS).fetchall()
    row, = stored
    model, = projection(state)
    if model["id"]["schema"] == "pg_temp":
        physical, = conn.execute("SELECT nspname FROM pg_namespace WHERE oid=pg_my_temp_schema()").fetchone()
        for field in ("id", "array"):
            require(row[field]["schema"] == physical, "wrong temporary domain namespace")
            row[field]["schema"] = "pg_temp"
    definition, = state["domains"]
    names = {c["name"] for c in definition["constraints"]}
    row["checks"] = [(n, v, predicate(p) if n in names else p) for n, v, p in row["checks"]]
    require(row == model, (row, model))
    return row


def probe(conn, approved, text, result, expected):
    import psycopg
    node = approved.get(text)
    require(node in NODES and conn.autocommit and conn.info.server_version == 160015,
            "unreviewed definition or server")
    before = namespaces(conn)
    require(before == {"information_schema": "sqlean_test", "pg_catalog": "sqlean_test",
                       "pg_toast": "sqlean_test", "public": "pg_database_owner"}, before)
    stored = None
    try:
        with conn.transaction(force_rollback=True):
            conn.execute(text, prepare=False)
            require(expected == "00000", (text, expected))
            # Observe catalog rows even when the new temporary object has a catalog name.
            conn.execute("SET LOCAL search_path TO pg_catalog, pg_temp")
            if node == "CreateSchemaStmt":
                stored = schema(conn, result, before)
            else:
                stored = {"CreateEnumStmt": enum_type, "CreateSeqStmt": sequence,
                          "CompositeTypeStmt": composite, "CreateDomainStmt": domain}[node](conn, result)
    except psycopg.Error as exc:
        require(expected != "00000" and exc.sqlstate == expected, (text, expected, exc.sqlstate))
    require(namespaces(conn) == before, "namespace change escaped rollback")
    return {"initialDefinition": {"sqlstate": expected, "catalogSha256":
            sha(json.dumps(stored, sort_keys=True, separators=(",", ":"))) if stored is not None else None}}


def validate(receipt, row):
    info = receipt.get("initialDefinition", {})
    digest = info.get("catalogSha256")
    require(applies(row) and info.get("sqlstate") == receipt["sourceSqlstate"] and "catalogSha256" in info and
            ((receipt["status"] == "invalid" and digest is None) or
             (receipt["status"] == "valid" and isinstance(digest, str) and len(digest) == 64
              and all(c in "0123456789abcdef" for c in digest))), "changed initial definition observation")


def check_stock(conn):
    check_collations(conn)
    require(conn.execute("SHOW standard_conforming_strings").fetchone() == ("on",),
            "domain regex literal quoting")
    signatures = {"array_length(anyarray,integer)": "integer", "upper(anyrange)": "anyelement",
                  "upper(anymultirange)": "anyelement", "nextval(regclass)": "bigint"}
    for signature, result in signatures.items():
        installed = conn.execute("""
            SELECT prorettype::regtype::text, proretset, prokind
            FROM pg_proc WHERE oid=%s::regprocedure AND pronamespace='pg_catalog'::regnamespace
        """, ("pg_catalog." + signature,)).fetchone()
        require(installed == (result, False, "f"), (signature, installed))
    lean = (Path(__file__).resolve().parents[1] / "SQLean/InitialCatalog/Definitions.lean").read_text()
    names = re.findall(r'"([^"]+)"', lean.split("def stockScalars : List Name :=", 1)[1]
                       .split("private def baseRows", 1)[0])
    actual = conn.execute("""
        SELECT t.typname, t.typtype, a.typname, a.typtype, co.collname, a.typcollation=t.typcollation
        FROM pg_type t JOIN pg_type a ON t.typarray=a.oid AND a.typelem=t.oid
        LEFT JOIN pg_collation co ON t.typcollation=co.oid
        WHERE t.typnamespace='pg_catalog'::regnamespace AND a.typnamespace=t.typnamespace
          AND t.typname=ANY(%s) AND t.typisdefined AND a.typisdefined
    """, (names,)).fetchall()
    expected = [(n, "m" if n.endswith("multirange") else "r" if n.endswith("range") else "b", "_" + n, "b",
                 "default" if n in ("text", "varchar", "bpchar") else None, True) for n in names]
    require(names and sorted(actual) == sorted(expected), (set(actual)-set(expected), set(expected)-set(actual)))
    require(set(conn.execute("""
        SELECT collname FROM pg_collation WHERE collnamespace='pg_catalog'::regnamespace
          AND collname IN ('C','POSIX','default') AND collencoding IN (-1,pg_char_to_encoding('UTF8'))
    """).fetchall()) == {("C",), ("POSIX",), ("default",)}, "stock collations")
    require(dict(conn.execute("""
        SELECT relname,relkind FROM pg_class WHERE relnamespace='pg_catalog'::regnamespace
          AND relname IN ('pg_class','pg_class_oid_index')
    """).fetchall()) == {"pg_class": "r", "pg_class_oid_index": "i"}, "stock relation kinds")


CASES = [
    ("CreateSchemaStmt", "CREATE SCHEMA s AUTHORIZATION CURRENT_ROLE", "00000"),
    ("CreateSchemaStmt", "CREATE SCHEMA s CREATE TABLE t(i int) CREATE VIEW v AS SELECT * FROM t", "00000"),
    ("CreateSchemaStmt", "CREATE SCHEMA s CREATE SEQUENCE seq", "00000"),
    ("CreateSchemaStmt", "CREATE SCHEMA s CREATE TABLE t(i int) CREATE INDEX idx ON t(i)", "00000"),
    ("CreateSchemaStmt", "CREATE SCHEMA IF NOT EXISTS public", "00000"),
    ("CreateSchemaStmt", "CREATE SCHEMA public", "42P06"),
    ("CreateSchemaStmt", "CREATE SCHEMA s AUTHORIZATION PUBLIC", "42704"),
    ("CreateSchemaStmt", "CREATE SCHEMA pg_blocked", "42939"),
    ("CompositeTypeStmt", "CREATE TYPE t AS (a int, b text[], c _int4)", "00000"),
    ("CompositeTypeStmt", "CREATE TYPE t AS (f no_type)", "42704"),
    ("CompositeTypeStmt", "CREATE TYPE absent.t AS (f int)", "3F000"),
    ("AlterTableStmt", "ALTER TYPE t ADD ATTRIBUTE f int", "42P01"),
    ("CreateEnumStmt", "CREATE TYPE t AS ENUM ('z', 'a')", "00000"),
    ("AlterEnumStmt", "ALTER TYPE t ADD VALUE 'a'", "42704"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer DEFAULT 2 CHECK (VALUE > 0)", "00000"),
    ("CreateDomainStmt", "CREATE DOMAIN pg_temp.d AS text CHECK (VALUE <> '')", "00000"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer DEFAULT 1 + no_func()", "42883"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer CHECK (VALUE > 0) NOT DEFERRABLE", "0A000"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer CHECK (VALUE > 0) INITIALLY IMMEDIATE", "0A000"),
    ("CreateDomainStmt", 'CREATE DOMAIN d AS integer CHECK (no_func()) COLLATE "C"', "42804"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer DEFAULT -2", "00000"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS smallint DEFAULT '123'", "00000"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS bigint DEFAULT 2147483648", "00000"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer DEFAULT random()", "00000"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS float8 DEFAULT 1", "00000"),
    ("AlterDomainStmt", "ALTER DOMAIN d DROP NOT NULL", "42704"),
    ("CreateSeqStmt", "CREATE SEQUENCE s AS smallint INCREMENT BY 3 CACHE 5", "00000"),
    ("CreateSeqStmt", "CREATE TEMP SEQUENCE s START WITH 8", "00000"),
    ("CreateSeqStmt", "CREATE SEQUENCE s OWNED BY s.i", "42809"),
    ("CreateSeqStmt", "CREATE SEQUENCE s OWNED BY public.s.i", "42809"),
    ("CreateSeqStmt", "CREATE SEQUENCE pg_temp.pg_class", "00000"),
    ("CreateSeqStmt", "CREATE SEQUENCE absent.s AS text", "22023"),
    ("CreateSeqStmt", "CREATE SEQUENCE IF NOT EXISTS absent.s AS text", "3F000"),
    ("CreateSeqStmt", "CREATE SEQUENCE absent.s INCREMENT 0", "22023"),
    ("CreateSeqStmt", "CREATE SEQUENCE s INCREMENT 9223372036854775808", "22003"),
    ("CreateSeqStmt", "CREATE SEQUENCE s AS text", "22023"),
    ("CreateSeqStmt", "CREATE SEQUENCE s OWNED BY missing.col", "42P01"),
    ("CreateSeqStmt", "CREATE SEQUENCE s OWNED BY pg_class.oid", "55000"),
    ("CreateSeqStmt", "CREATE SEQUENCE s OWNED BY pg_class_oid_index.oid", "42809"),
]
ADDITIONAL = [
    ("CreateDomainStmt", "CREATE DOMAIN control_amount AS numeric(6,3) DEFAULT '17.500'", "00000"),
    ("CreateDomainStmt", "CREATE DOMAIN control_value AS numeric(4,2) NOT NULL DEFAULT '99.99'", "00000"),
    ("CreateDomainStmt", 'CREATE DOMAIN d AS text COLLATE custom', "42704"),
    ("CreateDomainStmt", 'CREATE DOMAIN d AS text COLLATE pg_catalog."en-x-icu"', "00000"),
    ("CreateDomainStmt", 'CREATE DOMAIN d AS int COLLATE "sv-x-icu"', "42804"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS int DEFAULT nextval('missing_sequence')", "42P01"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS int CHECK (VALUE = ('(a)'::absent_type).x)", "42704"),
    ("CreateDomainStmt", 'CREATE DOMAIN d AS int[] CHECK (VALUE[3] IS NULL AND VALUE[7] IS NOT NULL)', "00000"),
    ("CreateDomainStmt", 'CREATE DOMAIN d AS int[][] CHECK (array_length(VALUE, 1) > 1)', "00000"),
    ("CreateDomainStmt", 'CREATE DOMAIN d AS int4range CHECK (upper(VALUE) <= 25)', "00000"),
    ("CreateDomainStmt", 'CREATE DOMAIN d AS int4multirange CHECK (upper(VALUE) <> 3)', "00000"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS text CHECK (VALUE ~ '^\\d+$' OR VALUE ~ '^abc$')", "00000"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS text CHECK (VALUE ~ '[bad')", "00000"),
]
ADDITIONAL_HASH = "de65018c59884288740ec6fef9796f713bc0b8d31dd1a43521f4bc05ce5c89d6"

# The numeric expressions are stored as defaults. No cast, exponent or
# division is evaluated while comparing pg_type.typdefault.
DOMAIN_EXPRESSIONS = [
    ("CreateDomainStmt", "CREATE DOMAIN d AS text COLLATE absent_namespace.custom", "3F000"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer COLLATE public.missing", "42704"),
    ("CreateDomainStmt", "CREATE DOMAIN fixed_amount AS integer CONSTRAINT a DEFAULT 27.50", "00000"),
    ("CreateDomainStmt", "CREATE DOMAIN fixed_amount AS bigint DEFAULT +4.90", "00000"),
    ("CreateDomainStmt", "CREATE DOMAIN fixed_amount AS smallint DEFAULT -27.50", "00000"),
    ("CreateDomainStmt", "CREATE DOMAIN fixed_amount AS integer DEFAULT -0.00", "00000"),
    ("CreateDomainStmt", "CREATE DOMAIN fixed_amount AS integer DEFAULT 6.20::integer", "00000"),
    ("CreateDomainStmt", "CREATE DOMAIN fixed_amount AS integer DEFAULT 2.75 / 0.00", "00000"),
    ("CreateDomainStmt", "CREATE DOMAIN fixed_amount AS bigint DEFAULT 2.75 % 1.50", "00000"),
    ("CreateDomainStmt", "CREATE DOMAIN fixed_amount AS integer DEFAULT 2.75 ^ 1.50", "00000"),
    ("CreateDomainStmt", "CREATE DOMAIN fixed_amount AS integer DEFAULT 2.75 <> 1.50", "42804"),
    ("CreateDomainStmt", "CREATE DOMAIN fixed_amount AS integer DEFAULT 2.75 IS DISTINCT FROM 1.50", "42804"),
    ("CreateDomainStmt", "CREATE DOMAIN fixed_amount AS integer DEFAULT ~ 2.75", "42883"),
    ("CreateDomainStmt", "CREATE DOMAIN fixed_amount AS integer DEFAULT 2.75 ~ 1.50", "42883"),
    ("CreateDomainStmt", "CREATE DOMAIN fixed_amount AS integer DEFAULT 2.75 IS NOT DOCUMENT", "42804"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer CHECK (DEFAULT NOT LIKE ANY (SELECT 1))", "0A000"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer CHECK (DEFAULT LIKE ANY (DEFAULT))", "42601"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer CHECK (DEFAULT IS JSON)", "42601"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer CHECK (DEFAULT IS NOT NORMALIZED)", "42601"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer CHECK (DEFAULT IS NOT TRUE)", "42601"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer CHECK (DEFAULT NOT BETWEEN SYMMETRIC 1.5 AND DEFAULT)", "42601"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer CHECK (DEFAULT IS DISTINCT FROM value)", "42601"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer CHECK (DEFAULT NOT SIMILAR TO DEFAULT)", "42601"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer CHECK (DEFAULT AT TIME ZONE DEFAULT)", "42601"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer CHECK (DEFAULT IN (1,2))", "42601"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer CHECK (DEFAULT ISNULL)", "42601"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer CHECK (NOT absent_column)", "42703"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer CHECK (DEFAULT IS NULL) COLLATE \"C\"", "42804"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer DEFAULT 7.5 CHECK (value > 1)", "00000"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer DEFAULT 1.5 > 0.9 COLLATE absent_schema.no_such", "3F000"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer DEFAULT 1.5 COLLATE \"C\"", "42804"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer DEFAULT 1.5 COLLATE no_name", "42704"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer CONSTRAINT amount DEFAULT 1.5 + 9.5 COLLATE no_name", "42704"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer DEFAULT 1.5::integer COLLATE \"C\"", "42804"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS text DEFAULT 'abc' COLLATE \"C\"", "00000"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer DEFAULT (1.5 AT TIME ZONE 'UTC') COLLATE no_name", "42704"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer DEFAULT (1.5 IS NULL) COLLATE no_name", "42704"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer DEFAULT 3.5 IS DOCUMENT COLLATE absent_schema.no_such", "3F000"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer DEFAULT 1.5 IS NOT DISTINCT FROM 0.9 COLLATE absent_schema.no_such", "3F000"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer DEFAULT (1.5 > 0.9) COLLATE absent_schema.no_such", "3F000"),
    ("CreateDomainStmt", "CREATE DOMAIN d AS integer DEFAULT 1.5 > 0.9 COLLATE \"C\"", "42804"),
]
DOMAIN_EXPRESSION_HASH = "836f3e68ebf9c9865d5f77522f38d0519a27d9b070bbc77302330130bc5bb4b3"

CHILDREN = [
    ("CreateSchemaStmt", "CREATE SCHEMA demo CREATE TABLE t(a int primary key) PARTITION BY LIST(a) "
     "CREATE TABLE p PARTITION OF t FOR VALUES IN (3, 1)", "00000"),
    ("CreateSchemaStmt", "CREATE SCHEMA demo CREATE TABLE t(a int primary key) "
     "CREATE TABLE u(a int REFERENCES t ON DELETE CASCADE) PARTITION BY RANGE(a) "
     "CREATE TABLE p PARTITION OF u FOR VALUES FROM (MINVALUE) TO (3)", "00000"),
    ("CreateSchemaStmt", "CREATE SCHEMA demo CREATE TABLE t(a serial primary key, b int GENERATED ALWAYS AS IDENTITY) "
     "CREATE INDEX lookup_idx ON t(b)", "00000"),
    ("CreateSchemaStmt", "CREATE SCHEMA demo CREATE TEMP VIEW v AS SELECT 1", "42P16"),
    ("CreateSchemaStmt", "CREATE SCHEMA demo CREATE VIEW v AS SELECT a FROM missing", "42P01"),
    ("CreateSchemaStmt", "CREATE SCHEMA demo CREATE TABLE t(a int) PARTITION BY RANGE (a) "
     "CREATE TABLE p PARTITION OF t FOR VALUES FROM (1) TO (absent.f(2))", "3F000"),
]
CHILD_HASH = "6e5db9d7fa00199ed59066e66d09c44db013391f857197745456b7e818afe87b"

OUTSIDE = ["CREATE SCHEMA demo CREATE TABLE t(a int) PARTITION BY LIST(a) "
           "CREATE TABLE p PARTITION OF t FOR VALUES IN (1) CREATE TABLE q PARTITION OF t FOR VALUES IN (1)",
           "CREATE SCHEMA demo CREATE TABLE t(a int) PARTITION BY RANGE(a) "
           "CREATE TABLE p PARTITION OF t FOR VALUES FROM (1) TO (pg_catalog.abs(3))",
           "CREATE SCHEMA demo CREATE TABLE t(a int primary key) CREATE TABLE u(b text REFERENCES t)",
           "CREATE SCHEMA s CREATE TEMP SEQUENCE seq START -10",
           "CREATE TYPE t AS (a pg_class)", "CREATE DOMAIN d AS integer DEFAULT 1.25e-3",
           "CREATE DOMAIN d AS integer CHECK (absent_column AT TIME ZONE absent_zone)",
           "CREATE SEQUENCE s OWNED BY pg_type.oid"]
CONTROL_HASH = "b2b9720efdadff0556d4cde2c785c877550f68be9740b6508c35c8a5091a9058"


# Parentheses bind the collation to the default expression. In these cases
# require a stable rendering and distinguish stored text from a rejected
# numeric operand. The paired native gate checks typdefault and typcollation.
PARENTHESIZED_DEFAULTS = [
    ("CREATE DOMAIN d AS integer DEFAULT (1.5 > (0.9 COLLATE absent_schema.no_such))", "CREATE DOMAIN \"d\" AS INTEGER DEFAULT (1.5 > (0.9 COLLATE \"absent_schema\".\"no_such\"));"),
    ("CREATE DOMAIN d AS text DEFAULT ('abc' COLLATE \"C\")", "CREATE DOMAIN \"d\" AS TEXT DEFAULT ('abc' COLLATE \"C\");"),
    ("CREATE DOMAIN d AS text DEFAULT ('abc' COLLATE \"C\") COLLATE \"POSIX\"", "CREATE DOMAIN \"d\" AS TEXT DEFAULT ('abc' COLLATE \"C\") COLLATE \"POSIX\";"),
]


def typed(binary, sql, schema=None):
    p = subprocess.run([binary, "--postgres-typed", *(["--schema", schema] if schema else [])],
                       input=sql, capture_output=True, text=True, timeout=30, check=True)
    item, = json.loads(p.stdout)["statements"]
    return item["static"], item["canonical"]


def main():
    import psycopg
    from check_sequence_creation_cli import check_plan as check_sequence_plan
    from check_schema_relation_targets_cli import HEADER, TARGET, decision
    from check_schema_creation_effects_cli import effect
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    pairs = [(node, sql, typed(args.binary, sql)[1]) for node, sql, _ in CASES]
    require(fingerprint(pairs) == CONTROL_HASH, "changed definition controls")
    additional = [(node, sql, typed(args.binary, sql)[1]) for node, sql, _ in ADDITIONAL]
    require(fingerprint(additional) == ADDITIONAL_HASH, "changed additional native controls")
    pairs.extend(additional)
    expressions = [(node, sql, typed(args.binary, sql)[1]) for node, sql, _ in DOMAIN_EXPRESSIONS]
    require(fingerprint(expressions) == DOMAIN_EXPRESSION_HASH, "changed domain expression controls")
    pairs.extend(expressions)
    children = [(node, sql, typed(args.binary, sql)[1]) for node, sql, _ in CHILDREN]
    require(fingerprint(children) == CHILD_HASH, "changed schema registration controls")
    pairs.extend(children)
    approved = {q: node for node, s, c in pairs for q in (s, c)}
    # The symbolic rule describes both occupancy cases. On the initial
    # database public exists, so only the guarded command can skip it.
    schema_headers = {
        "CREATE SCHEMA s AUTHORIZATION CURRENT_ROLE": ("00000", "s", "CURRENT_ROLE", False),
        "CREATE SCHEMA IF NOT EXISTS public": ("00000", "public", "IMPLICIT_CURRENT_USER", True),
        "CREATE SCHEMA public": ("42P06", "public", "IMPLICIT_CURRENT_USER", False),
    }
    schema_refusals = {
        "CREATE SCHEMA s AUTHORIZATION PUBLIC": ("42704", HEADER),
        "CREATE SCHEMA pg_blocked": ("42939", HEADER),
        "CREATE SCHEMA demo CREATE TEMP VIEW v AS SELECT 1": ("42P16", TARGET),
    }
    sequence_targets = {
        "CREATE SEQUENCE s AS smallint INCREMENT BY 3 CACHE 5": (None, "s", "permanent"),
        "CREATE TEMP SEQUENCE s START WITH 8": (None, "s", "temporary"),
        "CREATE SEQUENCE pg_temp.pg_class": ("pg_temp", "pg_class", "permanent"),
    }
    with connection(args) as pg, TemporaryDirectory() as tmp:
        explicit = Path(tmp) / "schema.json"
        explicit.write_text('{"tables":[]}')
        with psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1],
                             dbname="postgres", autocommit=True) as conn:
            check_stock(conn)
            for (node, source, canonical), (_, _, code) in zip(pairs, CASES + ADDITIONAL + DOMAIN_EXPRESSIONS + CHILDREN, strict=True):
                results = []
                for text in (source, canonical):
                    result, _ = typed(args.binary, text)
                    supplied = typed(args.binary, text, explicit)[0]
                    from check_initial_standalone_ddl_cli import previous as before_ddl
                    supplied = before_ddl(supplied, result, text)
                    if node == "CreateSeqStmt" and code in {"22003", "22023"}:
                        require(supplied["status"] == "invalid" and
                                supplied["profile"] == "sqlean-pg16-utility-options-v0.1" and
                                supplied["diagnostic"]["code"] == "postgresql." + code, (text, supplied))
                    elif node == "CreateSeqStmt" and source in sequence_targets:
                        # The explicit table list gives a conditional action.
                        # The native probe below checks the initial counter,
                        # including last_value and is_called, against this row.
                        schema, name, persistence = sequence_targets[source]
                        command = dict(create=True, conditional=False, persistence=persistence,
                                       target=dict(schema=schema, name=name))
                        action = check_sequence_plan(supplied, command)
                        row = result["outputSequence"]
                        require(code == "00000" and row["id"]["name"] == name and
                                action["params"] == row["params"] and action["persistence"] == row["persistence"],
                                (text, action, row))
                    elif node in {"CreateEnumStmt", "AlterEnumStmt"}:
                        from check_enum_actions_cli import inspect
                        create = node == "CreateEnumStmt"
                        edit = (dict(create=dict(labels=["z", "a"])) if create else
                                dict(add=dict(label="a", ifNotExists=False, placement=None)))
                        inspect(supplied, dict(database=None, schema=None, name="t", edit=edit))
                        require(code == ("00000" if create else "42704"), (text, code))
                        if create:
                            effect = supplied["staticContract"]["effect"]
                            types = result["outputEnumCatalog"]["typeCatalog"]
                            require(types["enums"][0]["labels"] == effect["labels"] and
                                    types["otherTypes"][0]["name"] == effect["arrayName"], (text, types))
                    elif source == "CREATE TYPE absent.t AS (f int)":
                        from check_composite_creation_cli import check_plan
                        require(code == "3F000", (text, code))
                        check_plan(supplied, ["absent", "t"],
                                   [dict(name="f", type=dict(name="int4", modifier=-1, collation=None))])
                    elif node == "CompositeTypeStmt":
                        from check_type_transitions_cli import stock_report
                        stock_report(supplied, code)
                        if code == "00000":
                            require(supplied["typeTransition"]["composite"] == result["outputComposite"], supplied)
                    elif source == "ALTER TYPE t ADD ATTRIBUTE f int":
                        require(supplied["status"] == "valid" and code == "42P01" and supplied["externalConditions"] and
                                supplied["typeTransition"] == dict(kind="alter", schema="public", name="t", sqlstate=None,
                                    before=[], after=[dict(name="f", oid=23, modifier=-1, collation=0)]), supplied)
                    elif node == "CreateSchemaStmt" and source in schema_headers:
                        state, name, owner, guarded = schema_headers[source]
                        require(code == state, (source, code))
                        effect(supplied, name, owner, guarded)
                    elif node == "CreateSchemaStmt" and source in schema_refusals:
                        state, reason = schema_refusals[source]
                        require(code == state, (source, code))
                        decision(supplied, reason)
                    elif node == "CreateSchemaStmt":
                        from check_schema_materialization_cli import check_decision
                        check_decision(supplied, code)
                        if code == "00000":
                            require(supplied["schemaChildren"]["registration"] == result.get("schemaRegistration", []),
                                    (source, supplied))
                    elif node == "CreateSeqStmt" and "OWNED BY pg_class" in source:
                        from check_system_protection_cli import confirm
                        confirm(supplied, code)
                    elif node == "CreateSeqStmt" and source in {
                            "CREATE SEQUENCE s OWNED BY s.i", "CREATE SEQUENCE s OWNED BY public.s.i",
                            "CREATE SEQUENCE s OWNED BY missing.col"}:
                        # PostgreSQL can see the new sequence itself (42809). The input
                        # projection still excludes a pre-existing owning table.
                        owner = source.split(" OWNED BY ")[1].split(".")
                        plan = supplied["staticContract"]
                        require(supplied["status"] == "invalid" and
                                supplied["diagnostic"]["code"] == "sequence.missing_owner" and
                                supplied["refutation"] == "sequence-dependency" and
                                plan["resolution"] == "closed-relations" and plan["ownedColumn"] == owner and
                                plan["missingRelation"] == owner[:-1] and "outputSequenceState" not in supplied,
                                (text, supplied))
                    elif node == "CreateDomainStmt" and ("CHECK (DEFAULT" in source or
                            source.endswith((" NOT DEFERRABLE", " INITIALLY IMMEDIATE", "CHECK (NOT absent_column)"))):
                        # The clause cannot succeed under any supplied domain inventory.
                        # An earlier collation error can still take precedence at CREATE.
                        if "SELECT 1" in source:
                            issue, state = "subquery", "0A000"
                        elif "CHECK (DEFAULT" in source:
                            issue, state = "default_marker", "42601"
                        elif "absent_column" in source:
                            issue, state = "check_column", "42703"
                        else:
                            issue, state = "attributes", "0A000"
                        require(supplied["status"] == "invalid" and
                                supplied["diagnostic"]["code"] == "domain." + issue and
                                supplied["profile"] == "sqlean-pg16-domain-definitions-v0.1" and
                                supplied["refutation"] == "all-domain-catalogs" and
                                supplied["staticContract"]["clauseSqlstate"] == state and
                                code == ("42804" if "COLLATE" in source else state), (text, supplied))
                    elif node in {"CreateDomainStmt", "AlterDomainStmt"}:
                        # The compact ALTER projection seeds an integer domain.
                        # The independent initial probe below has no such row.
                        transition = supplied["domainTransition"]
                        expected_code = None if code == "00000" or node == "AlterDomainStmt" else code
                        require(transition["sqlstate"] == expected_code and
                                supplied["status"] == ("invalid" if expected_code else "valid") and
                                bool(transition["before"]["domains"]) == (node == "AlterDomainStmt") and
                                bool(transition["after"]["domains"]) == (expected_code is None), (text, supplied))
                    else:
                        require(supplied["status"] == "unsupported", (text, supplied))
                    expected = "valid" if code == "00000" else "invalid"
                    require(result["status"] == expected and
                            (expected == "valid" or result["diagnostic"]["code"] == "postgresql." + code), result)
                    if (node, source, canonical) in children and expected == "valid":
                        require(result.get("schemaRegistration"), "missing schema registration")
                    results.append(probe(conn, approved, text, result, code))
                require(results[0] == results[1], (node, source, results))
    for source, rendered in PARENTHESIZED_DEFAULTS:
        for text in (source, rendered):
            result, canonical = typed(args.binary, text)
            require(canonical == rendered, (source, result, canonical))
            if " AS integer " in source:
                require(result["status"] == "invalid" and result["diagnostic"]["code"] == "postgresql.42804",
                        (source, result))
            else:
                entry, = result["outputDomainState"]["domains"]
                require(result["status"] == "valid" and entry["defaultValue"] == "('abc'::text COLLATE \"C\")"
                        and entry["collation"]["name"] == ("POSIX" if "POSIX" in source else "default"),
                        (source, entry))
    outcomes = ["42P17", "00000", "42804", "22023", "00000", "00000", "42703", "55000"]
    for sql, code in zip(OUTSIDE, outcomes, strict=True):
        result, canonical = typed(args.binary, sql)
        require(result == typed(args.binary, canonical)[0], (sql, result))
        expected = "unsupported" if code is None else "valid" if code == "00000" else "invalid"
        require(result["status"] == expected, (sql, result))
        if expected == "invalid":
            require(result["diagnostic"]["code"] == "postgresql." + code, (sql, result))
    print(f"PASS: {len(pairs)} paired initial definitions and {len(OUTSIDE)} declaration controls")


if __name__ == "__main__":
    main()
