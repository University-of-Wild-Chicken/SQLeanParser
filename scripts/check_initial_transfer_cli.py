#!/usr/bin/env python3
"""Replay reviewed COPY, query destinations and view analysis on fresh PostgreSQL 16.15."""
import argparse
from collections import Counter
import csv
import io
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES
from check_initial_definitions_cli import fingerprint, sha, typed
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require


PROFILE = "sqlean-pg16-initial-transfer-v0.1"
VIEW_PROFILE = "sqlean-pg16-initial-catalog-v0.1"
QUERY_PROFILE = "sqlean-pg16-initial-query-registration-v0.1"
DESCRIBED_PROFILE = "sqlean-pg16-initial-described-table-v0.1"
QUERY_COUNT = 18
QUERY_REVIEWED = "3cb441bf5c373b4eb71a923da1134bf7ac55b0899102887bf0fbabf8c1b2d6a0"
QUERY_OBSERVATIONS = "e15c5b34f834597b6f4d8c181df4dd7b40d84fc984db388f31c000abf67b56ae"
QUERY_CONTROLS = "cf4161bbb1806e795ac0023c03bcbcfc5672fc7e86adf432bf3b8773420dd55c"
REGISTRATION_PROFILE = "sqlean-pg16-initial-materialization-registration-v0.1"
REGISTRATION_COUNT = 23
REGISTRATION_REVIEWED = "36d34558ce05d0b6f62338c2d93973c4614d6a8340f493940ef0a5a42fd855b0"
REGISTRATION_OBSERVATIONS = "46ccec40b6ad69d216dcf656dafef75f360dd65800752b317f8b38e1c0b25f7c"
REGISTRATION_CONTROLS = "e0dc3d4894a102284447daaaebf632f7a998eb4a544143e9ac94a8bccd1b554a"
TEMP_VIEW_PROFILE = "sqlean-pg16-view-definition-v0.1"
TEMP_VIEW_COUNT = 3
TEMP_VIEW_REVIEWED = "81b3ae00759d8d0b2979c6a0404058e845a4f31142be46c6d6a20f44ace000b5"
TEMP_VIEW_OBSERVATIONS = "83df03649bd499b7a683cd2448f3d21a3d70bb8fbf9fa0e277385fa787e16678"
COUNTS = {"CopyStmt": 60, "CreateTableAsStmt": 34, "ViewStmt": 36}
REVIEWED = "500c0be13c95d7d6ce311a1bae01284ab00d853da003ac249c69e952c3d9b011"
OBSERVATIONS = "47abc7da0d60591785fdaf02fbf901bfba0e500eace66d07bed57ab5718db138"
CONTROLS = "c66c9099becfe3363d86715e7958f196e2c99f8b7c5d9c6bd187a49f0183fd61"
SERIES_COUNT = 28
SERIES_REVIEWED = "03307ff3dd031670906b040651e7a7ed3eea602e880adda28838c93f09e4b58c"
SERIES_OBSERVATIONS = "22f56376f25d58812f7d7f6077cc691073f3637a28120ce3cfdfa6b8700594b4"
SERIES_CONTROLS = "9db2c3edf90a7cdbe05a12a4ad806b8985ee033d22e319b8a40d2afb661c7430"
EXPLAIN_COUNT = 12
EXPLAIN_REVIEWED = "5d40dac74f5f1aaf810fdb2fb4f3c12be489f31948472c8a18efb776ffffc41f"
EXPLAIN_OBSERVATIONS = "e6ea0879daf7df871367df48c0963e7beea43da05a9de77217e75b00623a98b8"
EXPLAIN_CONTROLS = "5394305fe94f6357b0ee883af2244b4c6706a285ad9185975534887736b671ce"
EXPLAIN_ROUTINES = {"22012": "int4div", "3F000": "get_namespace_oid"}
PREPARE_COUNT = 11
PREPARE_REVIEWED = "4b287897c473a20216110cc503f6cfeec5c6b42ec83038ea72be034d144cf5a8"
PREPARE_OBSERVATIONS = "6189763904c9fe5a0a5470b7bd1b39ae4f9143c09ea1c9c36308e59531d8c4ce"
PREPARE_CONTROLS = "0e055923fbe4e7bf0d8bfaf3aeb3b823cfd707fb070881487dab265665cb662f"
PREPARE_ROUTINES = {"42883": {"ParseFuncOrColumn"}, "42P01": {"regclassin", "parserOpenTable"},
                    "42704": {"typenameType"}}


def is_unnest_view(node, text):
    return node == "ViewStmt" and re.match(
        r'\s*CREATE\s+TEMP(?:ORARY)?\s+VIEW\s+"?\w+"?\s+AS\s+SELECT\s+\*\s+FROM\s+'
        r'(?:ROWS\s+FROM\s*\(\s*)?"?unnest"?\s*\(', text, re.I) is not None


def query_target(row):
    profile = row["emptyCatalogContract"].get("profile")
    if profile in (QUERY_PROFILE, DESCRIBED_PROFILE):
        return True
    return (row["nativeNodeOrState"] == "ViewStmt" and profile == TEMP_VIEW_PROFILE
            and re.search(r"\bOVER\s*\([^)]*\bRANGE\b", row["sql"], re.I) is not None)


def applies(row):
    result = row.get("emptyCatalogContract", {})
    node = row["nativeNodeOrState"]
    if node in ("ViewStmt", "PrepareStmt", "CreateTableAsStmt") and result.get("status") == "valid" and query_target(row):
        return True
    if node == "CreateTableAsStmt" and result.get("profile") == REGISTRATION_PROFILE:
        return result.get("status") == "valid"
    if node == "ViewStmt":
        if result.get("profile") == TEMP_VIEW_PROFILE:
            return result.get("status") == "valid" and is_unnest_view(node, row["sql"])
        return result.get("profile") == VIEW_PROFILE and result.get("code") in ("postgresql.42883", "postgresql.42704")
    if node == "PrepareStmt":
        return result.get("profile") == VIEW_PROFILE
    return node in ("CopyStmt", "CreateTableAsStmt", "ExplainStmt") and result.get("profile") == PROFILE


def is_series(node, sql):
    return node == "CreateTableAsStmt" and re.search(r'\bgenerate_series\b"?\s*\(', sql, re.I) is not None


def authorize(rows):
    pairs, registrations, queries = [], [], []
    for row in rows:
        if row["native"] == "accepted" and applies(row):
            target = (queries if query_target(row) else
                      registrations if row["emptyCatalogContract"]["profile"] == REGISTRATION_PROFILE else pairs)
            target.append((row["nativeNodeOrState"], row["sql"], row["canonical"]))
    require(len(queries) == QUERY_COUNT and fingerprint(queries) == QUERY_REVIEWED,
            "changed query descriptor cohort")
    require(len(registrations) == REGISTRATION_COUNT and fingerprint(registrations) == REGISTRATION_REVIEWED,
            "changed destination registration cohort")
    basic = [p for p in pairs if p[0] in COUNTS and not is_series(*p[:2]) and not is_unnest_view(*p[:2])]
    views = [p for p in pairs if is_unnest_view(*p[:2])]
    series = [p for p in pairs if is_series(*p[:2])]
    explained = [p for p in pairs if p[0] == "ExplainStmt"]
    prepared = [p for p in pairs if p[0] == "PrepareStmt"]
    require(Counter(n for n, _, _ in basic) == COUNTS and fingerprint(basic) == REVIEWED,
            "changed transfer or view replay cohort")
    require(len(views) == TEMP_VIEW_COUNT and fingerprint(views) == TEMP_VIEW_REVIEWED
            and all(is_unnest_view(n, rendered) for n, _, rendered in views), "changed temporary view cohort")
    require(len(series) == SERIES_COUNT and fingerprint(series) == SERIES_REVIEWED
            and all(is_series(n, rendered) for n, _, rendered in series), "changed CTAS series cohort")
    require(len(explained) == EXPLAIN_COUNT and fingerprint(explained) == EXPLAIN_REVIEWED,
            "changed explained materialization cohort")
    require(len(prepared) == PREPARE_COUNT and fingerprint(prepared) == PREPARE_REVIEWED,
            "changed PREPARE cohort")
    return {text: n for n, s, c in pairs + registrations + queries for text in (s, c)}


EMPTY = """
    SELECT current_database()='postgres' AND current_user='sqlean_test'
      AND current_setting('server_encoding')='UTF8' AND current_setting('client_encoding')='UTF8'
      AND current_setting('default_table_access_method')='heap'
      AND NOT EXISTS (SELECT FROM pg_class
           WHERE relnamespace='public'::regnamespace OR relnamespace=pg_my_temp_schema())
"""
RELATION = """
    SELECT c.oid, n.nspname, n.oid=pg_my_temp_schema(), c.relname, c.relkind,
           c.relpersistence, c.relispopulated, pg_get_userbyid(c.relowner),
           m.amname, c.reltablespace, coalesce(c.reloptions, '{}'), t.typname, a.typname
      FROM pg_class c JOIN pg_namespace n ON c.relnamespace=n.oid
      JOIN pg_am m ON m.oid=c.relam
      JOIN pg_type t ON t.oid=c.reltype AND t.typnamespace=n.oid AND t.typrelid=c.oid
      JOIN pg_type a ON a.oid=t.typarray AND a.typnamespace=n.oid AND a.typelem=t.oid
     WHERE (n.nspname='public' OR n.oid=pg_my_temp_schema()) AND c.relkind IN ('r','m')
"""
FIELDS = """
    SELECT a.attname, upper(format_type(a.atttypid, a.atttypmod)), NOT a.attnotnull, c.collname
      FROM pg_attribute a LEFT JOIN pg_collation c ON c.oid=a.attcollation
     WHERE a.attrelid=%s AND a.attnum>0 AND NOT a.attisdropped ORDER BY a.attnum
"""
TEMP_VIEW = """
    SELECT oid, relname, relkind, relpersistence, relnamespace=pg_my_temp_schema(),
           relnatts, coalesce(reloptions, '{}'), pg_get_userbyid(relowner)
      FROM pg_class
     WHERE relnamespace='public'::regnamespace OR relnamespace=pg_my_temp_schema()
"""


def temporary_view(conn, result):
    """Inspect the sole new relation and its ordered attributes without reading the view."""
    row, = conn.execute(TEMP_VIEW).fetchall()
    oid, name, kind, persistence, local, count, options, owner = row
    require(local and kind == "v" and persistence == "t" and owner == "sqlean_test" and not options,
            ("wrong temporary view target", row))
    columns = [{"name": label, "type": typ.lower(), "nullable": nullable, "collation": coll}
               for label, typ, nullable, coll in conn.execute(FIELDS, (oid,))]
    require(count == len(columns) == len(result["viewColumns"]) and columns == result["viewColumns"]
            and result["viewName"] == name and result["viewSchema"] == "pg_temp"
            and result["viewTemporary"] is True and result["viewReplaced"] is False and result["viewOptions"] == [],
            ("changed temporary view descriptor", row, columns, result))
    return {"name": name, "schema": "pg_temp", "kind": kind, "persistence": persistence,
            "owner": owner, "options": options, "columns": columns}


def descriptor(conn, result):
    """Compare only the newly registered tuple descriptor. No row reads."""
    row, = conn.execute(RELATION).fetchall()
    oid, schema, temp, name, kind, persistence, _, owner, am, space, options, composite, array = row
    address_ok = (persistence == "t" and kind == "r") if temp else (
        schema == "public" and kind in ("m", "r") and persistence == "p")
    require(address_ok and not options and composite == name and "outputMaterializationState" not in result,
            ("invalid destination", row))
    if temp:
        schema = "pg_temp"
    attrs = conn.execute("""
        SELECT a.attname,t.typname,a.atttypmod,c.collname,NOT a.attnotnull
        FROM pg_attribute a JOIN pg_type t ON t.oid=a.atttypid
        LEFT JOIN pg_collation c ON c.oid=a.attcollation
        WHERE a.attrelid=%s AND a.attnum>0 AND NOT a.attisdropped ORDER BY a.attnum
    """, (oid,)).fetchall()
    require(attrs and all(mod == -1 for _, _, mod, _, _ in attrs), attrs)
    columns = [dict(name=n, sqlType=t, collation=coll, nullable=nullable)
               for n, t, _, coll, nullable in attrs]
    observed = dict(schema=schema, name=name, kind=kind, owner=owner, accessMethod=am,
                    tablespace=space, arrayType=array, columns=columns)
    require(observed == result["materializationRegistration"], (observed, result["materializationRegistration"]))
    return observed


def relation(conn, text, result):
    import psycopg
    after = result["outputMaterializationState"]
    store, = after["stores"]
    row, = conn.execute(RELATION).fetchall()
    oid, ns, temp, name, kind, persistence, populated, owner, am, space, options, composite, array = row
    # Backend temp namespace numbers are allocation-dependent. Identify the
    # actual session namespace by OID before mapping to the symbolic one.
    schema = "pg_temp_3" if temp else ns
    target = {"name": name, "schema": schema}
    types = [{"name": n, "schema": schema} for n in (composite, array)]
    require(store["id"] == target and after["types"] == types and after["closedNames"] == [name] and
            after["actor"] == owner == store["owner"] and populated == store["populated"] and
            kind == ("r" if store["definition"] is None else "m"), (text, row, after))
    # The model observes the relation before transaction-end actions. The
    # requested ON COMMIT mode is not stored in pg_class.
    action = re.search(r"\bON\s+COMMIT\s+(DROP|DELETE\s+ROWS)\b", text, re.I)
    placement = {**target, "accessMethod": am, "options": options, "persistence": persistence,
                 "tablespace": space, "onCommit": action[1].split()[0].lower() if action else None}
    require(placement == result["outputTablePlacement"], (text, placement, result["outputTablePlacement"]))
    columns = [dict(name=n, type=t, nullable=nullable, collation=coll)
               for n, t, nullable, coll in conn.execute(FIELDS, (oid,))]
    require(columns == store["columns"], (text, columns, store["columns"]))
    query = psycopg.sql.SQL("SELECT * FROM {}").format(psycopg.sql.Identifier(ns, name))
    if populated:
        rows = [[None if value is None else str(value) for value in r] for r in conn.execute(query)]
    else:
        require(kind == "m", ("unpopulated ordinary relation", row))
        try:
            with conn.transaction(force_rollback=True):
                conn.execute(query)
        except psycopg.Error as exc:
            require(exc.sqlstate == "55000", (text, exc.sqlstate))
        else:
            raise AssertionError("unpopulated materialized view was readable")
        rows = []
    require(rows == store["rows"], (text, rows, store["rows"]))
    observed = {"kind": kind, "owner": owner, "placement": placement, "types": types,
                "columns": columns, "populated": populated, "rows": rows}
    if kind == "m" and is_series("CreateTableAsStmt", text):
        definition, = conn.execute("SELECT pg_get_viewdef(%s::oid, false)", (oid,)).fetchone()
        require('"pg_catalog"."generate_series"(' in store["definition"] and "generate_series(" in definition,
                ("lost materialized generator", text, definition, store["definition"]))
        observed.update(nativeDefinition=definition, boundDefinition=store["definition"])
    return observed


def check_stream(conn, text, result, data, count):
    """Only literal SELECTs in the reviewed set have successful transfers.
    COPY OUT omits field types, so describe and execute the same SELECT as well."""
    query = re.match(r"\s*COPY\s*\((SELECT\s+.*?)\)\s+TO\s+STDOUT\b", text, re.I | re.S)
    require(query and result["catalogUnchanged"] and len(data) <= 1024, ("unexpected COPY output", text))
    source = conn.execute(query[1], prepare=False)
    types = {23: "int32", 25: "text"}
    cols = [{"name": c.name, "type": types[c.type_code], "nullable": False} for c in source.description]
    rows = source.fetchall()
    require(len(rows) == count == 1 and all(v is not None for v in rows[0]) and cols == result["copyColumns"],
            (text, rows, count, cols, result))
    options = result["copyOptions"]
    quoted = options["format"] == "csv"
    require(options["format"] in ("text", "csv") and options["header"] in ("on", "off")
            and options["encoding"] == "UTF8" and options["delimiter"] == ("," if quoted else "\t")
            and options["quote"] == options["escape"] == ('"' if quoted else None), (text, options))
    if options["header"] == "on":
        rows.insert(0, [c["name"] for c in cols])
    stream = io.StringIO()
    if quoted:
        csv.writer(stream, lineterminator="\n").writerows(rows)
    else:
        for row in rows:
            require(all(not re.search(r"[\t\n\r\\]", str(x)) for x in row), "unreviewed text escaping")
            stream.write("\t".join(map(str, row)) + "\n")
    require(data == stream.getvalue().encode(), (text, data, stream.getvalue()))
    return {"columns": cols, "options": options, "count": count, "bytesHex": data.hex()}


def endpoint(text, expected):
    # Both file spellings are pinned by authorize(). No successful file
    # operation or PROGRAM invocation belongs to this comparison.
    require(not re.search(r"\bPROGRAM\b", text, re.I), "unreviewed COPY endpoint")
    if re.search(r"\b(?:TO|FROM)\s+STDOUT\b", text, re.I):
        return "stdout"
    if re.search(r"\b(?:TO|FROM)\s+'/dev/null'\s*;?\s*$", text, re.I):
        require(expected == "42P01", "file transfer must stop at the missing relation")
        return "missing-relation"
    require(expected == "0A000" and re.search(r"\bINTO\b.*\bTO\s+'blob'\s*;?\s*$", text, re.I | re.S),
            "unreviewed COPY file")
    return "select-into"


def query_registration(conn, node, text, result):
    """Use a separate session. SQL PREPARE can survive transaction rollback."""
    import psycopg

    require(conn.info.host.startswith("/") and conn.info.dbname == "postgres" and
            conn.info.user == "sqlean_test", "expected the disposable local cluster")
    with psycopg.connect(host=conn.info.host, port=conn.info.port, dbname=conn.info.dbname,
                          user=conn.info.user, autocommit=True) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015 and db.execute(EMPTY).fetchone() == (True,) and
                db.execute("SHOW xmloption").fetchone() == ("content",), "unexpected registration environment")
        db.execute("SET LOCAL statement_timeout='3s'")
        db.execute(text, prepare=True)
        if node == "ViewStmt":
            row, = db.execute(TEMP_VIEW)
            oid, name, kind, persistence, local, count, options, owner = row
            require(kind == "v" and persistence == ("t" if local else "p") and not options
                    and owner == "sqlean_test", ("unexpected registered view", row))
            fields = [list(row) for row in db.execute("""
                SELECT a.attname, format_type(a.atttypid, a.atttypmod), c.collname
                  FROM pg_attribute a LEFT JOIN pg_collation c ON a.attcollation=c.oid
                 WHERE a.attrelid=%s AND a.attnum>0 AND NOT a.attisdropped ORDER BY a.attnum
            """, (oid,))]
            require(len(fields) == count, "view descriptor width")
            if local:
                require(result["profile"] == TEMP_VIEW_PROFILE and result["viewTemporary"]
                        and result["viewName"] == name and result["viewSchema"] == "pg_temp"
                        and not result["viewReplaced"] and not result["viewOptions"] and
                        all(c["type"] in ("timestamp with time zone", "timestamptz")
                            for c in result["viewColumns"]), ("unexpected window view", result))
                predicted = [[c["name"], "timestamp with time zone", c["collation"]]
                             for c in result["viewColumns"]]
            else:
                spec = result["queryRegistration"]
                require(spec["kind"] == "view" and spec["name"] == name and not spec["parameters"], spec)
                predicted = [[c["name"], c["sqlType"], c["collation"]] for c in spec["columns"]]
            require(fields == predicted, (text, fields, predicted))
            return {"name": name, "temporary": local, "columns": fields}
        require(node == "PrepareStmt", "unexpected registration kind")
        name_params, = db.execute("SELECT name,parameter_types::text FROM pg_prepared_statements WHERE from_sql")
        name, params = name_params
        described = db.pgconn.describe_prepared(name.encode())
        require(described.status == psycopg.pq.ExecStatus.COMMAND_OK, "SQL PREPARE descriptor")
        fields = [[described.fname(i).decode(), db.execute("SELECT format_type(%s,%s)",
                   (described.ftype(i), described.fmod(i))).fetchone()[0]] for i in range(described.nfields)]
        spec = result["queryRegistration"]
        require(spec["kind"] == "prepared" and spec["name"] == name and
                params == "{" + ",".join(spec["parameters"]) + "}" and
                fields == [[c["name"], c["sqlType"]] for c in spec["columns"]],
                (text, name, params, fields, spec))
        return {"name": name, "parameters": params, "columns": fields}


def literal_attributes(conn, child, columns):
    """The protocol flattens domains to their base type and typmod.
    Describe ARRAY[s.field] as a second, independent probe. Its array OID
    identifies the original SQL element type, including domains. No Bind or
    Execute is sent for either statement or for the enclosing CTAS.
    """
    from psycopg import pq, sql

    def wire(query):
        parsed = conn.pgconn.prepare(b"", query.encode("utf8"))
        require(parsed.status == pq.ExecStatus.COMMAND_OK, "could not parse literal projection")
        described = conn.pgconn.describe_prepared(b"")
        require(described.status == pq.ExecStatus.COMMAND_OK and not described.nparams,
                "could not describe literal projection")
        return [(described.fname(i).decode(), described.ftype(i), described.fmod(i))
                for i in range(described.nfields)]

    require(conn.execute("""
        SELECT current_setting('lc_monetary') IN ('C', 'POSIX'),
               current_setting('DateStyle') LIKE 'ISO%',
               current_setting('IntervalStyle')='postgres',
               current_setting('server_encoding')='UTF8'
    """).fetchone() == (True, True, True, True), "unexpected literal environment")
    require(conn.execute("""
        SELECT t.typname, pg_get_constraintdef(c.oid) FROM pg_type t
          JOIN pg_constraint c ON t.oid=c.contypid
         WHERE t.typnamespace='information_schema'::regnamespace ORDER BY t.typname
    """).fetchall() == [
        ("cardinal_number", "CHECK ((VALUE >= 0))"),
        ("yes_or_no", "CHECK (((VALUE)::text = ANY ((ARRAY['YES'::character varying, 'NO'::character varying])::text[])))"),
    ], "information schema domain constraints changed")
    require(sorted(conn.execute("""
        SELECT proname, proargtypes::text, prorettype, provariadic FROM pg_proc
         WHERE pronamespace='pg_catalog'::regnamespace AND proname IN ('pi','format')
    """)) == [('format', '25', 25, 0), ('format', '25 2276', 25, 2276), ('pi', '', 701, 0)],
            "unexpected format or pi signature")
    direct = wire(child)
    expressions = sql.SQL(",").join(sql.SQL("ARRAY[s.{}]").format(sql.Identifier(label))
                                    for label, _, _ in direct)
    wrapper = sql.SQL("SELECT {} FROM ({}) s").format(expressions, sql.SQL(child))
    arrays = [oid for _, oid, _ in wire(wrapper.as_string(conn))]
    metadata = {array: (schema, name, oid, base, modifier, collation)
                for array, schema, name, oid, base, modifier, collation in conn.execute("""
        SELECT t.typarray, n.nspname, t.typname, t.oid, COALESCE(NULLIF(t.typbasetype,0),t.oid),
               t.typtypmod, c.collname
          FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace
          LEFT JOIN pg_collation c ON c.oid=t.typcollation
         WHERE t.typarray=ANY(%s::oid[])
    """, (arrays,))}
    result = []
    for (label, base_oid, typmod), array, (name, display) in zip(direct, arrays, columns, strict=True):
        namespace, type_name, oid, base, modifier, coll = metadata[array]
        require(name == label and base_oid == base and (base == oid or modifier == typmod),
                ("inconsistent declared and protocol types", label, oid, base_oid, typmod))
        result.append(dict(label=label, typeSchema=namespace, typeName=type_name, typeOid=oid,
                           baseOid=base_oid, baseModifier=typmod, typeCollation=coll, formatType=display))
    return result


def describe_table(conn, text, result):
    """Describe the utility and its child. Never bind or execute either.
    No table, replication slot or session effects are observed or modeled.
    """
    from audit_application_contracts import observe
    sql = text.strip().removesuffix(";")
    match = re.fullmatch(r'CREATE\s+(?:(TEMP(?:ORARY)?)\s+)?TABLE\s+(?:"(\w+)"|(\w+))\s+AS\s+(SELECT\b.*)',
                         sql, re.I | re.S)
    require(match and conn.execute(EMPTY).fetchone() == (True,), "unexpected CTAS source or environment")
    temp, quoted, plain, child = match.groups()
    child = re.sub(r"\s+WITH\s+DATA\s*$", "", child, flags=re.I)
    cache = {}
    command = observe(conn, text, cache)
    source = observe(conn, child, cache)
    require(command["status"] == source["status"] == "described" and not command["columns"] and
            not command["parameters"] and not source["parameters"], ("unexpected CTAS analysis", command, source))
    observed = {"name": quoted or plain.lower(), "temporary": bool(temp),
                "columns": [list(c) for c in source["columns"]]}
    spec = dict(result["describedSource"])
    fields = spec.pop("attributes", None)
    if fields is not None:
        native = literal_attributes(conn, child, observed["columns"])
        require(native == fields, ("CTAS source SQL type mismatch", native, fields))
        observed["attributes"] = native
        spec["attributes"] = fields
    require(observed == spec and "materializationRegistration" not in result
            and "outputMaterializationState" not in result, ("CTAS descriptor mismatch", observed, result))
    return observed


def probe(conn, approved, text, result, expected):
    import psycopg
    node = approved.get(text)
    require((node in COUNTS or node in ("ExplainStmt", "PrepareStmt")) and conn.autocommit
            and conn.info.server_version == 160015 and
            ";" not in text.strip().removesuffix(";"), "unreviewed transfer or view statement")
    if "pg_logical_slot_get_changes" in text.lower():
        require(result["profile"] == DESCRIBED_PROFILE, "slot functions are describe-only")
    if result["profile"] == DESCRIBED_PROFILE:
        require(node == "CreateTableAsStmt" and expected == "00000" and result["status"] == "valid",
                "unexpected described command")
        data = describe_table(conn, text, result)
        return {"initialTransfer": {"sqlstate": expected, "endpoint": None, "query": data}}
    view = is_unnest_view(node, text)
    if result["profile"] == QUERY_PROFILE or (result["profile"] == TEMP_VIEW_PROFILE and not view):
        require(expected == "00000" and result["status"] == "valid", "wrong query registration result")
        data = query_registration(conn, node, text, result)
        return {"initialTransfer": {"sqlstate": expected, "endpoint": None, "query": data}}
    registration = result["profile"] == REGISTRATION_PROFILE
    if registration:
        require(node == "CreateTableAsStmt" and expected == "00000" and result.get("materializationRegistration"),
                "missing destination descriptor")
    child = node in ("ViewStmt", "PrepareStmt") and not view
    profile = TEMP_VIEW_PROFILE if view else VIEW_PROFILE if child else PROFILE
    require(result["profile"] == (REGISTRATION_PROFILE if registration else profile) and
            (result["status"] == "valid" if expected == "00000" else
             result["status"] == "invalid" and result["diagnostic"]["code"] == "postgresql." + expected),
            (text, expected, result))
    if child:
        require(result["refutation"] == "initial-query-child", (text, result))
    if view:
        require(expected == "00000" and result["typePrecision"] == "exact", (text, result))
    if node == "PrepareStmt":
        registry = "SELECT FROM pg_prepared_statements WHERE from_sql"
        require(expected in PREPARE_ROUTINES and re.match(r"\s*PREPARE\b", text, re.I)
                and not conn.execute(registry, prepare=False).fetchall(), "unexpected prepared SQL statement")
    if node == "ExplainStmt":
        # Parse/Describe alone never observes planning failures. Only the
        # independently pinned materializations enter rollback execution.
        require(expected in EXPLAIN_ROUTINES and
                re.match(r"\s*EXPLAIN\s+(?:\([^()]*\)\s+)?CREATE\s+(?:TABLE|MATERIALIZED\s+VIEW)\b",
                         text, re.I), "unreviewed explained materialization")
    route = endpoint(text, expected) if node == "CopyStmt" else None
    observed = {"sqlstate": expected, "endpoint": route}
    if is_series(node, text) and not registration:
        observed["series"] = True
    require(conn.execute(EMPTY).fetchone() == (True,), "nonempty transfer environment")
    try:
        with conn.transaction(force_rollback=True):
            conn.execute("SET LOCAL statement_timeout='3s'")
            if route == "stdout":
                with conn.cursor() as cur:
                    with cur.copy(text) as stream:
                        require(expected == "00000" and re.search(r"\bTO\s+STDOUT\b", text, re.I),
                                ("unexpected stream", text))
                        data = b"".join(bytes(chunk) for chunk in stream)
                    observed["copy"] = check_stream(conn, text, result, data, cur.rowcount)
            elif view:
                tag = conn.execute(text, prepare=False).statusmessage
                require(tag == "CREATE VIEW", (text, tag))
                observed["temporaryView"] = temporary_view(conn, result)
            else:
                conn.execute(text, prepare=False)
                require(expected == "00000" and node == "CreateTableAsStmt", ("unexpected success", text))
                if registration:
                    observed["descriptor"] = descriptor(conn, result)
                else:
                    observed["relation"] = relation(conn, text, result)
    except psycopg.Error as exc:
        require(exc.sqlstate == expected != "00000", (text, expected, exc.sqlstate, exc.diag.message_primary))
        observed["primary"] = exc.diag.message_primary
        if node == "ExplainStmt":
            require(exc.diag.source_function == EXPLAIN_ROUTINES[expected], (text, exc.diag.source_function))
            observed["explainRoutine"] = exc.diag.source_function
        if node == "PrepareStmt":
            require(exc.diag.source_function in PREPARE_ROUTINES[expected], (text, exc.diag.source_function))
            observed["prepareRoutine"] = exc.diag.source_function
    if node == "PrepareStmt":
        require(not conn.execute(registry, prepare=False).fetchall(), "failed PREPARE changed registry")
    require(conn.execute(EMPTY).fetchone() == (True,), "relation survived rollback")
    return {"initialTransfer": observed}


def validate(receipt, row):
    item = receipt.get("initialTransfer", {})
    model = row["emptyCatalogContract"]
    code = "00000" if model["status"] == "valid" else model["code"].removeprefix("postgresql.")
    node = row["nativeNodeOrState"]
    if query_target(row):
        require(applies(row) and node == receipt["node"] and model["status"] == receipt["status"] == "valid"
                and code == receipt["sourceSqlstate"] == receipt["canonicalSqlstate"] == item.get("sqlstate") == "00000"
                and set(item) == {"sqlstate", "endpoint", "query"} and item["endpoint"] is None
                and item["query"].get("columns") and ("parameters" in item["query"]) == (node == "PrepareStmt"),
                ("invalid view/PREPARE observation", receipt))
        return
    kind = "primary" if code != "00000" else ("copy" if node == "CopyStmt" else "relation")
    if is_unnest_view(node, row["sql"]):
        kind = "temporaryView"
        view = item.get(kind, {})
        require(code == "00000" and model["profile"] == TEMP_VIEW_PROFILE
                and view.get("kind") == "v" and view.get("persistence") == "t"
                and view.get("schema") == "pg_temp" and view.get("columns"), "wrong temporary view observation")
    registration = model["profile"] == REGISTRATION_PROFILE
    if registration:
        kind = "descriptor"
        stored = item.get(kind, {})
        require(node == "CreateTableAsStmt" and code == "00000" and stored.get("columns") and
                (stored.get("schema"), stored.get("kind")) in {("public", "m"), ("public", "r"), ("pg_temp", "r")} and
                "rows" not in stored, "invalid destination registration receipt")
    series = is_series(node, row["sql"]) and not registration
    keys = {"sqlstate", "endpoint", kind} | ({"series"} if series else set())
    if node == "ExplainStmt":
        require(code in EXPLAIN_ROUTINES and item.get("explainRoutine") == EXPLAIN_ROUTINES[code],
                "wrong explained materialization failure")
        keys.add("explainRoutine")
    if node == "PrepareStmt":
        require(code in PREPARE_ROUTINES and item.get("prepareRoutine") in PREPARE_ROUTINES[code],
                "wrong prepared query failure")
        keys.add("prepareRoutine")
    require(applies(row) and receipt["node"] == node and model["status"] == receipt["status"]
            and code == receipt["sourceSqlstate"] == receipt["canonicalSqlstate"] == item.get("sqlstate")
            and item.get("series", False) is series
            and set(item) == keys and item[kind]
            and item["endpoint"] == (endpoint(row["sql"], code) if node == "CopyStmt" else None),
            ("wrong transfer observation", item))


def validate_observations(rows):
    items = sorted((r["sqlSha256"], r["canonicalSha256"], r["node"], r["initialTransfer"])
                   for r in rows if "initialTransfer" in r)
    queries = [item for item in items if "query" in item[3]]
    require(len(queries) == QUERY_COUNT and sha(json.dumps(queries, sort_keys=True)) == QUERY_OBSERVATIONS,
            "changed query descriptor observations")
    registrations = [item for item in items if "descriptor" in item[3]]
    require(len(registrations) == REGISTRATION_COUNT and
            sha(json.dumps(registrations, sort_keys=True)) == REGISTRATION_OBSERVATIONS,
            "changed destination descriptor observations")
    basic = [item for item in items if "query" not in item[3] and "descriptor" not in item[3]
             and item[2] not in ("ExplainStmt", "PrepareStmt")
             and "series" not in item[3] and "temporaryView" not in item[3]]
    views = [item for item in items if "temporaryView" in item[3]]
    series = [item for item in items if "series" in item[3]]
    explained = [item for item in items if item[2] == "ExplainStmt"]
    prepared = [item for item in items if item[2] == "PrepareStmt" and "query" not in item[3]]
    require(Counter(x[2] for x in basic) == COUNTS and sha(json.dumps(basic, sort_keys=True)) == OBSERVATIONS,
            "changed transfer or view observations")
    require(len(views) == TEMP_VIEW_COUNT and sha(json.dumps(views, sort_keys=True)) == TEMP_VIEW_OBSERVATIONS,
            "changed temporary view observations")
    require(len(series) == SERIES_COUNT and sha(json.dumps(series, sort_keys=True)) == SERIES_OBSERVATIONS,
            "changed CTAS generator observations")
    require(len(explained) == EXPLAIN_COUNT and sha(json.dumps(explained, sort_keys=True)) == EXPLAIN_OBSERVATIONS,
            "changed explained materialization observations")
    require(len(prepared) == PREPARE_COUNT and sha(json.dumps(prepared, sort_keys=True)) == PREPARE_OBSERVATIONS,
            "changed PREPARE observations")
    return len(items)


LITERAL_BOUNDARIES = [
    ("CREATE TABLE outside_ct AS SELECT '(1,2),(1,2)'::line", '22P02'),
    ("CREATE TABLE outside_ct AS SELECT '1,1,-1'::circle", '22P02'),
    ("CREATE TABLE outside_ct AS SELECT '192.0.2.17/24'::cidr", '22P02'),
    ("CREATE TABLE outside_ct AS SELECT '5:8:5,4'::pg_snapshot", '22P02'),
    ("CREATE TABLE outside_ct AS SELECT '8:10:10'::txid_snapshot", '22P02'),
    ("CREATE TABLE outside_ct AS SELECT 'bad'::pg_lsn", '22P02'),
    ("CREATE TABLE outside_ct AS SELECT '42749'::int2vector", '22003'),
    ("CREATE TABLE outside_ct AS SELECT 'bad'::int4range", '22P02'),
    ("CREATE TABLE outside_ct AS SELECT '[2024-03-01,2024-02-29)'::daterange", '22000'),
    ("CREATE TABLE outside_ct AS SELECT '(2024-05-30 10:11:12,2024-05-01 00:00:00)'::tsrange", '22000'),
    ("CREATE TABLE outside_ct AS SELECT 'not_visible_sq_type'::regtype", '42704'),
    ("CREATE TABLE outside_ct AS SELECT 'not_visible_sq_role'::regrole", '42704'),
    ("CREATE TABLE outside_ct AS SELECT 'MAYBE'::information_schema.yes_or_no WITH NO DATA", '00000'),
    ("CREATE TABLE outside_ct AS SELECT format('%I=r/%I',USER,'some_role')::aclitem", '00000'),
    ("CREATE TABLE outside_ct AS SELECT '(3,4)'::point AS x, '(5,6)'::point AS x", '00000'),
    ("CREATE TABLE outside_ct AS SELECT '1,1,1'::circle AS ctid", '00000'),
]

QUERY_CASES = [
    ('CreateTableAsStmt', "CREATE TABLE geo_inputs AS SELECT '(1,-2.5)'::point AS p, '(2,3),(4,5)'::line, "
                          "'((0,1),(2,3))'::lseg, '((-1,1),(3,3))'::box, '[(1,2),(2,3)]'::path, "
                          "'((0,1),(2,2),(2,3))'::polygon, '0,0,2'::circle"),
    ('CreateTableAsStmt', "CREATE TABLE clock_inputs AS SELECT '2024-02-29'::date, '04:05:06'::time, "
                          "'2025-01-01 01:02:03'::timestamp, 'now'::timetz, 'now'::timestamptz, "
                          "'8 seconds'::interval, '0.52'::money"),
    ('CreateTableAsStmt', 'CREATE TABLE doc_inputs AS SELECT \'{"k":"v"}\'::json, \'[1,2,3]\'::jsonb, '
                          "'$.a[*] ? (@ > 3)'::jsonpath, '192.0.2.1'::inet, '192.0.2.0/24'::cidr, "
                          "'02:00:00:00:00:11'::macaddr, '02:00:00:00:00:00:00:22'::macaddr8, "
                          "'12345678-1234-1234-1234-123456789abc'::uuid"),
    ('CreateTableAsStmt', 'CREATE TABLE number_inputs AS SELECT 12::int2, 19::int4, 7::int8, 4::float4, '
                          "'11'::float8, pi()::numeric, false::bool, B'101'::bit, B'110'::varbit AS v"),
    ('CreateTableAsStmt', 'CREATE TABLE text_inputs AS SELECT \'A\'::"char", \'z\'::bpchar, \'xy\'::varchar, \'info\'::name, '
                          "'txt'::text, 'abc'::bytea, 'cur'::refcursor, '1 20'::int2vector, '11 12'::oidvector, "
                          "'a b'::tsvector, 'a & b'::tsquery, format('%I=r/%I',USER,USER)::aclitem AS acl"),
    ('CreateTableAsStmt', "CREATE TABLE object_inputs AS SELECT 'pg_type'::regclass, 'int4'::regtype, "
                          "'sqlean_test'::regrole, 'pg_database'::regclass::oid, '(123,1)'::tid, '456'::xid, "
                          "'12'::cid, '2147483648'::xid8, '5:9:6,7'::txid_snapshot, '20:30:'::pg_snapshot, "
                          "'0/FF'::pg_lsn"),
    ('CreateTableAsStmt', 'CREATE TABLE domain_inputs AS SELECT 3::information_schema.cardinal_number, '
                          "'xx'::information_schema.character_data, 'id'::information_schema.sql_identifier, "
                          "'now'::information_schema.time_stamp, 'NO'::information_schema.yes_or_no"),
    ('CreateTableAsStmt', "CREATE TABLE range_inputs AS SELECT '[1,5)'::int4range, '{(4,9)}'::int4multirange, "
                          "'[2,10]'::int8range, '{(10,15)}'::int8multirange, '(-1,2)'::numrange, "
                          "'{(0,3)}'::nummultirange, '[2024-02-28,2024-03-01)'::daterange, "
                          "'{[2024-01-01,2024-02-01)}'::datemultirange, "
                          "'[2024-01-01 01:00:00,2024-01-01 03:00:00)'::tsrange, "
                          "'{[2024-02-01 01:00:00,2024-03-01 01:00:00)}'::tsmultirange, "
                          "'(2024-05-01 00:00:00,2024-05-21 01:02:03)'::tstzrange, "
                          "'{(2024-06-01 10:11:12,2024-06-30 11:12:13)}'::tstzmultirange"),
    ('CreateTableAsStmt', "CREATE TABLE described_slot AS SELECT lsn,xid,data FROM pg_logical_slot_get_changes('absent_slot',NULL,NULL,'include-xids','1')"),
    ('CreateTableAsStmt', "CREATE TEMP TABLE described_rel AS SELECT oid,backref FROM pg_class, pg_filenode_relation(reltablespace,pg_relation_filenode(oid)) AS backref WHERE relkind IN ('r','m') AND relpersistence <> 't' AND backref IS DISTINCT FROM oid"),
    ('CreateTableAsStmt', "CREATE TABLE described_flags AS SELECT name, 'NOT_IN_SAMPLE' = ANY(f) AS hidden FROM pg_show_all_settings() s,pg_settings_get_flags(s.name) f"),
    ('ViewStmt', "CREATE VIEW sq_reg_xml AS SELECT xmlserialize(content 'sample' as char(7)) AS v"),
    ('ViewStmt', 'CREATE VIEW sq_reg_kw AS WITH src AS MATERIALIZED (SELECT pg_get_keywords() AS r) SELECT (r).catdesc AS description FROM src'),
    ('ViewStmt', 'CREATE VIEW sq_reg_sum AS WITH RECURSIVE items(i) AS (VALUES(2) UNION ALL SELECT i+3 FROM items WHERE i < 10) SELECT sum(i) AS total FROM items'),
    ('PrepareStmt', "PREPARE sq_reg_xml (xml) AS SELECT xmlconcat('<ok/>', $1) AS sample"),
    ('PrepareStmt', 'PREPARE sq_reg_i AS SELECT generate_series(3,8) AS i'),
]

CASES = [
    ('CopyStmt', 'COPY (SELECT 2147483647 AS n) TO STDOUT', '00000'),
    ('CopyStmt', "COPY (SELECT 'λ' AS label) TO STDOUT", '00000'),
    ('CopyStmt', "COPY (SELECT 1 AS n, 'a,b' AS val) TO STDOUT WITH (FORMAT csv, HEADER true)", '00000'),
    ('CopyStmt', 'COPY (SELECT 4 AS n) TO STDOUT WITH (HEADER true)', '00000'),
    ('CopyStmt', 'COPY (SELECT 1 INTO target UNION SELECT 2) TO STDOUT', '0A000'),
    ('CopyStmt', 'COPY (SELECT * FROM missing FOR UPDATE) TO STDOUT', '42P01'),
    ('CopyStmt', "COPY (SELECT 1) TO STDOUT WITH (DEFAULT 'missing')", '0A000'),
    ('CopyStmt', "COPY (SELECT 1) TO STDOUT WITH (DELIMITER 'XX')", '0A000'),
    ('CopyStmt', 'COPY (DELETE FROM missing RETURNING *) TO STDOUT', '42P01'),
    ('CopyStmt', "COPY (SELECT * FROM missing) TO STDOUT WITH (DEFAULT 'x')", '0A000'),
    ('CreateTableAsStmt', 'CREATE TABLE q AS SELECT 1 AS a, 2 AS b', '00000'),
    ('CreateTableAsStmt', 'CREATE TABLE q AS SELECT 1 AS a, 2 AS a', '42701'),
    ('CreateTableAsStmt', 'CREATE TABLE q(x) AS VALUES(1),(2)', '00000'),
    ('CreateTableAsStmt', 'CREATE TEMP TABLE q ON COMMIT DROP AS SELECT 4 AS x', '00000'),
    ('CreateTableAsStmt', 'CREATE TABLE q WITH (fillfactor=80) AS SELECT 1 AS x', '00000'),
    ('CreateTableAsStmt', 'CREATE MATERIALIZED VIEW mv AS SELECT 9/0 AS n WITH NO DATA', '00000'),
    ('CreateTableAsStmt', 'CREATE MATERIALIZED VIEW mv AS SELECT 9/0 AS n', '22012'),
    ('CreateTableAsStmt', 'CREATE TABLE q AS SELECT 9/0 AS n WITH NO DATA', '00000'),
    ('CreateTableAsStmt', 'CREATE TABLE q TABLESPACE pg_global AS SELECT 4', '22023'),
    ('CreateTableAsStmt', 'CREATE TABLE q USING btree AS SELECT 1', '55000'),
    ('CreateTableAsStmt', 'CREATE TABLE q ON COMMIT DROP AS SELECT 4', '42P16'),
    ('CreateTableAsStmt', 'CREATE TABLE no_schema.t AS SELECT 4', '3F000'),
    ('ViewStmt', 'CREATE VIEW q AS SELECT missing_function(1)', '42883'),
    ('ViewStmt', 'CREATE VIEW q AS SELECT * FROM missing_srf(1)', '42883'),
    ('ViewStmt', "CREATE VIEW q AS SELECT ('(0,1)'::no_type).a", '42704'),
    ('CreateTableAsStmt', 'CREATE TEMP TABLE public.q AS SELECT 4', '42P16'),
    ('CreateTableAsStmt', 'CREATE UNLOGGED TABLE q AS SELECT 1 AS a', '00000'),
]
SERIES_CASES = [
    ("CREATE TABLE q AS SELECT * FROM generate_series(1, 4) WITH DATA", "00000"),
    ("CREATE TABLE q AS SELECT * FROM generate_series(1, 4) WITH NO DATA", "00000"),
    ("CREATE TABLE q AS SELECT generate_series(-2147483647, 2147483647) AS v WITH NO DATA", "00000"),
    ("CREATE TABLE q AS SELECT generate_series(4, 1) AS v", "00000"),
    ("CREATE TABLE q AS SELECT generate_series(4, -2, -2) AS v", "00000"),
    ("CREATE TABLE q AS SELECT generate_series(2147483645, 2147483647, 2) AS v", "00000"),
    ("CREATE TABLE q AS SELECT generate_series(-2147483645, -2147483647, -2) AS v", "00000"),
    ("CREATE TEMP TABLE q(k,v) AS SELECT a.i, a.i % 3 FROM generate_series(-5, 5) a(i)", "00000"),
    ("CREATE TABLE q AS SELECT i FROM generate_series(1, 5) i WHERE i >= 2 AND i <> 4", "00000"),
    ("CREATE TABLE q AS SELECT 'π' || i AS label FROM pg_catalog.generate_series(1, 9, 3) i", "00000"),
    ("CREATE TABLE q AS SELECT repeat(i::text, 2) AS x FROM generate_series(1, 3) i", "00000"),
    ("CREATE MATERIALIZED VIEW v AS SELECT * FROM generate_series(1, 2) WITH NO DATA", "00000"),
    ("CREATE MATERIALIZED VIEW v AS SELECT generate_series(2, 6, 3) AS i", "00000"),
    ("CREATE TABLE q AS SELECT * FROM generate_series(1, 2, 0) WITH NO DATA", "00000"),
    ("CREATE TABLE q AS SELECT generate_series(1, 2, 0) AS i", "22023"),
    ("CREATE TABLE q AS SELECT * FROM generate_series(1, 3, 0) WITH DATA", "22023"),
    ("CREATE TABLE q AS SELECT i, i FROM generate_series(1, 3) i", "42701"),
    ("CREATE TABLE q(x,y) AS SELECT generate_series(1, 2)", "42601"),
    ("CREATE TABLE missing_ns.q AS SELECT generate_series(1, 3)", "3F000"),
    ("CREATE TABLE q USING btree AS SELECT generate_series(1, 3)", "55000"),
]
EXPLAIN_CASES = [
    ("EXPLAIN CREATE TABLE t AS SELECT 7 / 0 WITH NO DATA", "22012"),
    ("EXPLAIN (ANALYZE) CREATE MATERIALIZED VIEW IF NOT EXISTS v AS SELECT 8 / 0", "22012"),
    ("EXPLAIN (ANALYZE, TIMING OFF) CREATE TABLE public.t AS SELECT 0 / 0 WITH NO DATA", "22012"),
    ("EXPLAIN CREATE MATERIALIZED VIEW v AS SELECT 2147483647 / 0 WITH NO DATA", "22012"),
    ("EXPLAIN CREATE TABLE no_dest.t AS SELECT 9 / 0", "3F000"),
    ("EXPLAIN (ANALYZE) CREATE MATERIALIZED VIEW no_dest.v AS SELECT 7 / 0 WITH NO DATA", "3F000"),
    ("EXPLAIN CREATE MATERIALIZED VIEW no_dest.v AS SELECT generate_series(1, 3)", "3F000"),
    ("EXPLAIN (ANALYZE) CREATE TABLE no_dest.t (i) AS SELECT generate_series(1, 5, 0) WITH NO DATA", "3F000"),
]
PREPARE_CASES = [
    ("PREPARE p AS SELECT * FROM absent_set()", "42883"),
    ("PREPARE p(absent_type) AS SELECT * FROM absent_table", "42704"),
    ("PREPARE p(unknown) AS SELECT * FROM absent_table", "42P01"),
    ("PREPARE p AS SELECT $1::absent_type", "42704"),
    ("PREPARE p AS SELECT nextval('absent_seq')", "42P01"),
]
REGISTRATION_CASES = [
    'CREATE TABLE q AS SELECT i FROM generate_series(1, 2049) i',
    'CREATE TABLE q AS SELECT DISTINCT (i%20)::text FROM generate_series(1, 3000) i',
    "CREATE MATERIALIZED VIEW m AS SELECT 'hello'::unknown AS msg, NULL AS empty_text",
    "CREATE TABLE q AS SELECT oid, relname FROM pg_class WHERE relkind = 'r'",
    "CREATE TABLE q AS SELECT generate_series(1, 3) AS k, rpad('', 50000, 'x') AS pad",
    'CREATE TABLE q AS SELECT CASE i%2 WHEN 0 THEN true ELSE NULL END AS flag FROM generate_series(0, 20) i',
    "CREATE TEMP TABLE q AS SELECT oid, relname FROM pg_class WHERE relname LIKE 'pg_%'",
    "CREATE TEMP TABLE q AS SELECT oid, relfilenode FROM pg_class WHERE relname ~ 'pg_class'",
]
# The complementary reviewed cases now run through the paired native
# transition gates in check_initial_destinations_cli.py and
# check_initial_catalog_inputs_cli.py.
# Parse and Describe only. These must never enter probe() or its execution allowlist.
SYMBOLIC = [
    "CREATE TABLE q AS SELECT i FROM generate_series(1, 65536) i",
    "CREATE TABLE q AS SELECT i FROM generate_series(-2147483647, 2147483647) i",
    "CREATE TABLE q AS SELECT repeat(i::text, 256) FROM generate_series(1, 1024) i",
    "CREATE TABLE q AS SELECT random() FROM generate_series(1, 3)",
]

ADDITIONAL_DESCRIPTORS = [
    "CREATE TEMP TABLE q AS SELECT oid FROM pg_class WHERE relname ~ '[bad]'",
    "CREATE TABLE q AS SELECT i FROM generate_series(1::bigint,3000) i",
    "CREATE TABLE q AS SELECT * FROM generate_series(1, 3500) WITH ORDINALITY",
    "CREATE TABLE q AS SELECT generate_series(1,3),generate_series(1,3500) AS g",
    "CREATE TABLE q AS SELECT * FROM generate_series(100,150) i,generate_series(10,80) j",
    "EXPLAIN CREATE MATERIALIZED VIEW v AS SELECT generate_series(1,3)",
]


def check_tiers(binary, text, contract):
    checked = {**contract, "assurance": "executable", "status": "rejected"}
    if contract["status"] == "valid":
        checked.update(status="checked", typePrecision="family", evidence="checker-acceptance")
    for tier, wanted in (("contract", contract), ("checked", checked)):
        result = subprocess.run([binary, "--assurance", tier], input=text, text=True,
                                capture_output=True, timeout=30)
        require(result.returncode == EXIT_CODES[wanted["status"]] and not result.stderr
                and json.loads(result.stdout) == wanted, ("changed series output", tier, text))


def main():
    import check_materialization_transitions_cli as transitions
    import psycopg
    from check_copy_targets_cli import missing as missing_copy_target, pending as pending_copy
    from check_definition_prerequisites_cli import direct
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    pairs = [(node, sql, typed(args.binary, sql)[1]) for node, sql, _ in CASES]
    require(fingerprint(pairs) == CONTROLS, "changed transfer controls")
    additions = [("CreateTableAsStmt", sql, typed(args.binary, sql)[1]) for sql, _ in SERIES_CASES]
    require(fingerprint(additions) == SERIES_CONTROLS, "changed series controls")
    pairs.extend(additions)
    explained = [("ExplainStmt", sql, typed(args.binary, sql)[1]) for sql, _ in EXPLAIN_CASES]
    require(fingerprint(explained) == EXPLAIN_CONTROLS, "changed explained materialization controls")
    pairs.extend(explained)
    prepared = [("PrepareStmt", sql, typed(args.binary, sql)[1]) for sql, _ in PREPARE_CASES]
    require(fingerprint(prepared) == PREPARE_CONTROLS, "changed PREPARE controls")
    pairs.extend(prepared)
    registrations = [("CreateTableAsStmt", sql, typed(args.binary, sql)[1]) for sql in REGISTRATION_CASES]
    require(fingerprint(registrations) == REGISTRATION_CONTROLS, "changed destination registration controls")
    pairs.extend(registrations)
    query_pairs = [(node, sql, typed(args.binary, sql)[1]) for node, sql in QUERY_CASES]
    require(fingerprint(query_pairs) == QUERY_CONTROLS, "changed query descriptor controls")
    pairs.extend(query_pairs)
    approved = {text: n for n, s, c in pairs for text in (s, c)}
    with connection(args) as pg, TemporaryDirectory() as tmp, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres", autocommit=True) as conn:
        schema = Path(tmp) / "open.json"
        schema.write_text('{"tables":[]}')
        known = Path(tmp) / "copy-target.json"
        known.write_text(json.dumps({"tables": [{"name": "missing", "columns": [{"name": "i", "type": "int"}]}]}))
        from audit_application_contracts import observe
        from check_initial_destination_analysis_cli import CASES as additional
        destinations = dict(additional)
        for sql, expected in LITERAL_BOUNDARIES:
            model, spelling = typed(args.binary, sql)
            for text in (sql, spelling):
                checked, _ = typed(args.binary, text)
                require(checked == model, ("CTAS rendering mismatch", text, checked))
                if sql in destinations:
                    code = destinations[sql]
                    require(checked["status"] == "valid" if code == "00000" else
                            checked["status"] == "invalid" and checked["diagnostic"]["code"] == "postgresql." + code,
                            ("CTAS destination mismatch", text, checked))
                else:
                    require(checked["status"] != "valid", ("unproven CTAS literal promoted", text, checked))
                obs = observe(conn, text, {})
                require(obs.get("sqlstate", "00000") == expected,
                        ("unexpected CTAS boundary result", text, obs, expected))
        states = [state for _, _, state in CASES] + [state for _, state in SERIES_CASES + EXPLAIN_CASES + PREPARE_CASES]
        states.extend(["00000"] * (len(registrations) + len(query_pairs)))
        for index, ((node, source, canonical), expected) in enumerate(zip(pairs, states, strict=True)):
            observed = []
            for text in (source, canonical):
                result, _ = typed(args.binary, text)
                compact = typed(args.binary, text, schema)[0]
                from check_initial_standalone_ddl_cli import previous as before_ddl
                compact = before_ddl(compact, result, text)
                if index in {21, 52, 54, 76}:
                    from check_initial_standalone_destinations_cli import confirm
                    compact = confirm(compact, result)
                if index in {10, 11, 12, 15, 16, 17, *range(27, 34), *range(35, 46),
                             48, 49, *range(60, 66), *range(68, 76), 78}:
                    # The conditional projection supplies the destination namespace.
                    if index == 45:
                        require(expected == "3F000" and compact["materializationAction"]["schema"] == "missing_ns",
                                (text, compact))
                    compact = transitions.confirm(compact, "00000" if index == 45 else expected)
                if index in {23, 55}:
                    from check_table_source_lookup_cli import previous as prior_lookup
                    require(expected == "42883" and compact["status"] == "invalid" and
                            compact["diagnostic"]["code"] == "postgresql.42883" and
                            compact["tableSourceLookup"]["rule"] == "child-range", (text, compact))
                    compact = prior_lookup(compact)
                if index == 79:
                    from check_scalar_operands_cli import previous as prior_operand
                    require(expected == "00000" and compact["status"] == "valid" and
                            compact["scalarOperands"]["view"] == "sq_reg_xml" and
                            compact["scalarOperands"]["rule"] == "xml-input", (text, compact))
                    compact = prior_operand(compact)
                if index in {13, 14, 18, 19, 25, 26, 34, 46, 66, 67, 77}:
                    from check_schema_materialization_cli import check_decision
                    info = compact["destinationCreation"]
                    for key, field in (("state", "outputMaterializationState"), ("placement", "outputTablePlacement"),
                                       ("relation", "materializationRegistration"), ("descriptor", "describedSource")):
                        require(info.get(key) == result.get(field), (text, key, info))
                    compact = check_decision(compact, expected)
                if index in {22, 24, 56, 57, 58, 59, 80, 81, 82, 83}:
                    from check_expression_resolution_cli import previous
                    require(compact["status"] == result["status"] and compact["externalConditions"] and
                            compact["expressionResolution"]["sqlstate"] == (None if expected == "00000" else expected) and
                            compact.get("diagnostic", {}).get("code") == result.get("diagnostic", {}).get("code"),
                            (text, compact))
                    compact = previous(compact)
                if node == "CopyStmt" and expected == "00000":
                    require(compact["status"] == "valid" and compact["catalogUnchanged"] and
                            [c["name"] for c in compact["copyColumns"]] ==
                            (["n", "val"] if " AS val" in source else ["label"] if " AS label" in source else ["n"]),
                            (text, compact))
                elif node == "CopyStmt" and expected == "0A000":
                    require(compact["status"] == "invalid" and compact["diagnostic"]["code"] == "copy.impossible"
                            and compact["staticContract"]["resolution"] == ("subject" if " INTO " in source else "options"),
                            (text, compact))
                elif node == "CopyStmt" and expected == "42P01":
                    # Both the locking SELECT and DELETE RETURNING need this relation.
                    missing_copy_target(compact, ["missing"])
                    pending = typed(args.binary, text, known)[0]
                    pending_copy(pending)
                    if text == source:
                        direct(args.binary, schema, [(0, source, canonical)], [compact])
                        direct(args.binary, known, [(0, source, canonical)], [pending])
                elif source == "CREATE TABLE q ON COMMIT DROP AS SELECT 4":
                    require(compact["status"] == "invalid" and compact["diagnostic"]["code"] == "destination.on-commit"
                            and compact["staticContract"]["resolution"] == "on-commit", (text, compact))
                else:
                    require(compact["status"] == "unsupported", text)
                if (node, source, canonical) in query_pairs:
                    wanted = DESCRIBED_PROFILE if node == "CreateTableAsStmt" else QUERY_PROFILE
                    require(result["profile"] == wanted, ("expected query descriptor", text))
                    if node in ("ViewStmt", "CreateTableAsStmt"):
                        check_tiers(args.binary, text, result)
                if (node, source, canonical) in registrations:
                    require(result["profile"] == REGISTRATION_PROFILE, ("expected descriptor only", text))
                if node in ("ExplainStmt", "PrepareStmt") or is_series(node, text) or (node, source, canonical) in registrations:
                    check_tiers(args.binary, text, result)
                observed.append(probe(conn, approved, text, result, expected))
            require(observed[0] == observed[1], (node, source, observed))
    for sql in SYMBOLIC:
        result, canonical = typed(args.binary, sql)
        require(result == typed(args.binary, canonical)[0] and result["status"] == "valid" and
                result["profile"] == "sqlean-pg16-initial-series-population-v0.1" and
                "outputMaterializationState" not in result, (sql, result))
        for text in (sql, canonical):
            check_tiers(args.binary, text, result)
    for sql in ADDITIONAL_DESCRIPTORS:
        result, canonical = typed(args.binary, sql)
        require(result["status"] == "valid" and result["profile"] == "sqlean-pg16-initial-destination-analysis-v0.1"
                and result == typed(args.binary, canonical)[0] and "outputMaterializationState" not in result, sql)
        if "WITH ORDINALITY" in sql:
            require("WITH ORDINALITY WITH DATA" in canonical, ("lost ordinality", sql, canonical))
    print(f"PASS: {len(CASES)} paired transfer and view controls, {len(SERIES_CASES)} generated-series controls "
          f"{len(EXPLAIN_CASES)} explained materializations, {len(PREPARE_CASES)} prepared queries "
          f"{len(REGISTRATION_CASES)} destination registrations, {len(QUERY_CASES)} query descriptors, "
          f"{len(SYMBOLIC)} symbolic series, {len(LITERAL_BOUNDARIES)} literal boundaries and {len(ADDITIONAL_DESCRIPTORS)} descriptor checks")


if __name__ == "__main__":
    main()
