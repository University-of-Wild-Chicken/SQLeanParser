#!/usr/bin/env python3
"""Replay initially blocked PL/pgSQL bodies with supplied catalogs.

Creation in the fresh database, creation after fixture setup, and execution
are distinct observations. The trigger from postgres_fdw uses a local table
with just the referenced field. No foreign server is involved.
The test_custom_types int_custom signature uses an ordinary int4-like stand-in.
Its body is the identity and requires no I/O or operator call. The inline
fixtures use the installed PostgreSQL hstore extension in a separate cluster.
"""
import argparse
from copy import deepcopy
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import check_plpgsql_delayed_compilation_cli as delayed
from check_initial_pl_bodies_cli import (ARGUMENT_SITES, COMPOSITE_SITES, SIGNATURE_SITES,
                                         argument_entries, composite_entries,
                                         signature_entries, stock_caller)
from check_assurance_cli import EXE, EXIT_CODES, ROOT
from plpgsql_installed_context import SITES as INSTALLED, installed_entries
from check_language_routines_cli import PROC_ROW, SNAPSHOT_SQL
from check_plpgsql_source_bodies import SOURCES, language_catalog
import check_plpgsql_inline_catalog as inline
import check_plpgsql_late_catalog as late
from check_plpgsql_foreach_rows_cli import DESCRIPTOR as ARRAY_DESCRIPTOR
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import COMMIT, require, strict_json
from check_prepared_materialization_cli import canon


# The ordered identity covers each source path, line, complete original statement
# and complete rendering, independently of any report passed on the command line.
REVIEWED = "cf6cb383668669266df50ed00ec18e250814fd3977598b5f9fe4d793483599b7"
PL = "src/test/regress/sql/plpgsql.sql"
FDW = "contrib/postgres_fdw/sql/postgres_fdw.sql"
VIEW = "src/test/regress/sql/create_view.sql"
RANGE = "src/test/regress/sql/rangefuncs.sql"
AGG = "src/test/regress/sql/aggregates.sql"
COPY = "src/test/regress/sql/copy2.sql"
CASE = "src/test/regress/sql/case.sql"
DOM = "src/test/regress/sql/domain.sql"
ENUM = "src/test/regress/sql/enum.sql"
EXP = "src/test/regress/sql/expressions.sql"
CUSTOM = "src/test/modules/test_custom_types/sql/test_custom_types.sql"
ADDRESS = "src/test/regress/sql/object_address.sql"
SETUP = """
CREATE TEMP TABLE catalog_probe (i integer);
CREATE SCHEMA "S 1";
CREATE TABLE "S 1"."T 1" (c3 text);
CREATE TABLE tt14t(f1 text, f2 text, f3 text, f4 text);
INSERT INTO tt14t VALUES ('foo','bar','baz','42');
ALTER TABLE tt14t DROP COLUMN f2;
CREATE TABLE hslot(slotname varchar(20), hubname text, slotno integer);
CREATE TABLE hub(name text, nslots integer);
INSERT INTO hub VALUES ('h',4);
CREATE TABLE found_test_tbl(a int);
INSERT INTO found_test_tbl VALUES (2),(3),(4),(5),(6),(100);
CREATE TABLE tabwithcols(a int,b int,c int,d int);
INSERT INTO tabwithcols VALUES (10,20,30,40),(50,60,70,80);
CREATE TYPE compostype AS (x integer, y varchar);
CREATE TABLE int8_tbl(q1 bigint,q2 bigint);
INSERT INTO int8_tbl VALUES (1,21),(2,22);
CREATE TABLE rngfunc(rngfuncid int,rngfuncsubid int,rngfuncname text,PRIMARY KEY(rngfuncid,rngfuncsubid));
INSERT INTO rngfunc VALUES (1,1,'Joe'),(1,2,'Ed'),(2,1,'Mary');
CREATE TYPE avg_state AS (total bigint, count bigint);
CREATE TABLE check_con_tbl (f1 int);
CREATE TYPE myint;
CREATE FUNCTION myintin(cstring) RETURNS myint STRICT IMMUTABLE LANGUAGE internal AS 'int4in';
CREATE FUNCTION myintout(myint) RETURNS cstring STRICT IMMUTABLE LANGUAGE internal AS 'int4out';
CREATE TYPE myint (input = myintin, output = myintout, like = int4);
CREATE CAST (int4 AS myint) WITHOUT FUNCTION;
CREATE CAST (myint AS int4) WITHOUT FUNCTION;
CREATE TYPE int_custom;
CREATE FUNCTION int_custom_in(cstring) RETURNS int_custom STRICT IMMUTABLE LANGUAGE internal AS 'int4in';
CREATE FUNCTION int_custom_out(int_custom) RETURNS cstring STRICT IMMUTABLE LANGUAGE internal AS 'int4out';
CREATE TYPE int_custom (input = int_custom_in, output = int_custom_out, like = int4);
CREATE DOMAIN foodomain AS text;
CREATE DOMAIN arrdomain AS int[];
CREATE DOMAIN pos_int AS int CHECK (value > 0) NOT NULL;
CREATE DOMAIN mynums AS numeric(4,2)[1];
CREATE DOMAIN mynums2 AS mynums;
CREATE DOMAIN orderedpair AS int[2] CHECK (value[1] < value[2]);
CREATE DOMAIN orderedarray AS int[2] CONSTRAINT sorted CHECK (value[1] < value[2]);
CREATE DOMAIN di AS int;
CREATE TYPE rainbow AS ENUM ('red','orange','yellow','green','blue','purple');
CREATE SCHEMA addr_nsp;
CREATE TABLE fire(i int);
CREATE TYPE xy_tuple AS (x int, y int);
"""
INT_TEST = ("SELECT myinteq(v,w) FROM (VALUES (1,NULL::myint,NULL::myint),"
            "(2,1::myint,2::myint),(3,1::myint,1::myint),(4,NULL::myint,0::myint)) t(i,v,w) ORDER BY i")
# Every call is wholly authored here, never supplied by the report.
# A string in the last column denotes the expected invocation SQLSTATE.
CASES = {
    (FDW, 1462): ("f_brtrig", 'INSERT INTO "S 1"."T 1" VALUES (\'fff\') RETURNING c3', [["fff_trig_update"]]),
    (VIEW, 576): ("tt14f", "SELECT * FROM tt14f()", [["foo", "baz", "42"]]),
    (PL, 337): ("tg_hslot_biu", "INSERT INTO hslot(hubname,slotno) VALUES ('h',2) RETURNING slotname", [["HS.h.2"]]),
    (PL, 1490): ("test_table_func_rec", "SELECT * FROM test_table_func_rec() ORDER BY a", [[i] for i in (2,3,4,5,6,100)]),
    (PL, 1502): ("test_table_func_row", "SELECT * FROM test_table_func_row() ORDER BY a", [[i] for i in (2,3,4,5,6,100)]),
    (PL, 3054): ("returnqueryf", "SELECT * FROM returnqueryf() ORDER BY a", [[10,20,30,40]] * 2 + [[50,60,70,80]] * 2),
    **{(PL, line): ("compos", "SELECT * FROM compos()", [[1, "hello"]]) for line in (3086, 3098, 3110)},
    (PL, 3119): ("compos", "SELECT * FROM compos()", "42804"),
    (PL, 3128): ("compos", "SELECT * FROM compos()", [[1, "hello"]]),
    (PL, 3162): ("compos", "SELECT * FROM compos()", [[1, "hello"]] * 3 + [[None, None], [2, "goodbye"]]),
    (PL, 3881): ("conflict_test", "SELECT * FROM conflict_test() ORDER BY q2", "42702"),
    (PL, 3893): ("conflict_test", "SELECT * FROM conflict_test() ORDER BY q2", [[42,21],[42,22]]),
    (PL, 3906): ("conflict_test", "SELECT * FROM conflict_test() ORDER BY q2", [[1,21],[2,22]]),
    # Key 2 matches one row, unlike key 1 whose non-strict SELECT INTO is unordered.
    (RANGE, 185): ("getrngfunc9", "SELECT * FROM getrngfunc9(2)", [[2,1,"Mary"]]),
    (AGG, 1010): ("avg_transfn", "SELECT * FROM avg_transfn(ROW(6,2)::avg_state,3)", [[9,3]]),
    (AGG, 1032): ("avg_finalfn", "SELECT avg_finalfn(v) FROM (VALUES (1,NULL::avg_state),"
                  "(2,ROW(NULL,NULL)::avg_state),(3,ROW(NULL,1)::avg_state),(4,ROW(6,2)::avg_state)) "
                  "t(i,v) ORDER BY i", [[None],[None],[None],[3]]),
    (AGG, 1043): ("sum_finalfn", "SELECT sum_finalfn(v) FROM (VALUES (1,NULL::avg_state),"
                  "(2,ROW(NULL,NULL)::avg_state),(3,ROW(7,NULL)::avg_state),(4,ROW(6,2)::avg_state)) "
                  "t(i,v) ORDER BY i", [[None],[None],[7],[6]]),
    (COPY, 384): ("check_con_function", "SELECT check_con_function(ROW(1)::check_con_tbl)", [[True]]),
    (CUSTOM, 26): ("func_int_custom", "SELECT func_int_custom('7')::text", [["7"]]),
    (CASE, 206): ("volfoo", "SELECT volfoo('hello')", [["hello"]]),
    (CASE, 226): ("make_ad", "SELECT make_ad(1,2)::int[]", [[[1,2]]]),
    (CASE, 233): ("ad_eq", "SELECT ad_eq(ARRAY[1,2]::arrdomain,ARRAY[1,2]::arrdomain)", [[True]]),
    (DOM, 564): ("doubledecrement", "SELECT doubledecrement(4)", "23502"),
    (DOM, 572): ("doubledecrement", "SELECT doubledecrement(4)", "23514"),
    (DOM, 580): ("doubledecrement", "SELECT doubledecrement(4)", [[2]]),
    **{(DOM, line): ("array_elem_check", "SELECT array_elem_check(1.2345)::text", [["1.23"]])
       for line in (666, 679)},
    (DOM, 709): ("array_elem_check", "SELECT array_elem_check(7)", [[7]]),
    **{(DOM, line): ("dom_check", "SELECT dom_check(0)", [[0]]) for line in (728, 748)},
    (ENUM, 238): ("echo_me", "SELECT echo_me('red')", [["redwtf"]]),
    (EXP, 155): ("myinteq", INT_TEST, [[True],[False],[True],[None]]),
    (EXP, 228): ("myinteq", INT_TEST, [[False],[False],[True],[None]]),
    (EXP, 265): ("myinteq", INT_TEST, [[False],[False],[True],[True]]),
    (ADDRESS, 36): ("trig", "INSERT INTO fire VALUES (1) RETURNING i", "2F005"),
    **{(PL, line): ("compos", "SELECT compos()", "42804") for line in (3178, 3187)},
    (PL, 3199): ("compos", "SELECT compos()", "22P02"),
    (PL, 4058): ("foreach_test", "SELECT foreach_test(ARRAY[(10,20),(40,69),(35,78)]::xy_tuple[])", [[""]]),
    (PL, 4099): ("testoa", "SELECT testoa(1,2,3)::int[]", [[[1,3]]]),
}
TRIGGERS = {
    "trig": ("public", "fire", "CREATE TRIGGER tr BEFORE INSERT ON fire FOR EACH ROW EXECUTE FUNCTION addr_nsp.trig()"),
    "f_brtrig": ("S 1", "T 1", 'CREATE TRIGGER tr BEFORE INSERT ON "S 1"."T 1" FOR EACH ROW EXECUTE FUNCTION "S 1".f_brtrig()'),
    "tg_hslot_biu": ("public", "hslot", "CREATE TRIGGER tr BEFORE INSERT ON hslot FOR EACH ROW EXECUTE FUNCTION tg_hslot_biu()"),
}
NAMES = sorted({case[0] for case in CASES.values()} | {"array_eq"})
BUILTINS = [{"name":"array_eq","schema":"pg_catalog","args":[2277,2277]}]
FORMS = ("source", "canonical")
SCALARS = """
 SELECT json_build_object('oid',t.oid::bigint,'schema',n.nspname,'name',t.typname,'kind',t.typtype,
        'parentOid',t.typbasetype::bigint,'typmod',t.typtypmod,'notNull',t.typnotnull,
        'checks',ARRAY(SELECT pg_get_expr(c.conbin,0) FROM pg_constraint c
                       WHERE c.contypid=t.oid ORDER BY c.conname),
        'int4Binary',EXISTS(SELECT FROM pg_cast WHERE castsource=t.oid AND casttarget=23 AND castmethod='b'))
 FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace
 WHERE n.nspname='public' AND t.typtype IN ('d','b','e') AND t.typelem=0
 ORDER BY t.typname COLLATE "C"
"""
DESCRIPTORS = """
 SELECT n.nspname, c.relname, c.relkind, pg_table_is_visible(c.oid),
        json_agg(json_build_object('name',a.attname,'type',format_type(a.atttypid,a.atttypmod),
                                  'nullable',NOT a.attnotnull) ORDER BY a.attnum)
 FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace JOIN pg_attribute a ON a.attrelid=c.oid
 WHERE n.nspname IN ('public','S 1') AND c.relkind IN ('r','c') AND a.attnum>0 AND NOT a.attisdropped
 GROUP BY n.nspname,c.relname,c.relkind,c.oid ORDER BY n.nspname,c.relname
"""
DECLARATIONS = """
 SELECT n.nspname, c.relname, c.reltype, json_agg(json_build_array(a.attname,a.atttypid::bigint)
                                               ORDER BY a.attnum)
 FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace JOIN pg_attribute a ON a.attrelid=c.oid
 WHERE n.nspname='public' AND c.relname IN ('hslot','found_test_tbl','rngfunc')
       AND c.relkind='r' AND a.attnum>0 AND NOT a.attisdropped
 GROUP BY n.nspname,c.relname,c.reltype ORDER BY c.relname COLLATE "C"
"""
DECLARED_FIELDS = {
    "found_test_tbl": [["a", 23]],
    "hslot": [["slotname", 1043], ["hubname", 25], ["slotno", 23]],
    "rngfunc": [["rngfuncid", 23], ["rngfuncsubid", 23], ["rngfuncname", 25]],
}


def digest(data):
    return sha256(data).hexdigest()


def encoded(obj):
    return json.dumps(obj, separators=(",", ":"), sort_keys=True).encode()


def reviewed(pl):
    """Refuse altered original text or rendering before any command can be run."""
    chosen = {}
    signature_entries(pl["definitions"])
    composite_entries(pl["definitions"])
    argument_entries(pl["definitions"])
    installed_entries(pl["definitions"])
    for row in pl["definitions"]:
        key = (row["source"], row["line"])
        if key not in CASES:
            continue
        require(key not in chosen and row["body"] == "typed", ("duplicate or untyped PL definition", key))
        root = ROOT / "fixtures/factor_sources/sources/postgres" if key[0] == CASE else SOURCES
        text = (root / row["source"]).read_text()
        a, b = row["startChar"], row["endChar"]
        sql = text[a:b]
        require(0 <= a < b <= len(text) and text.count("\n", 0, a) + 1 == key[1] and
                digest(sql.encode()) == row["sqlSha256"], ("changed PL source", key))
        native = row["nativeDefinition"]
        state = "3F000" if key[0] in (FDW, ADDRESS) else "42601" if key == (PL,337) else "42704"
        require(native["stage"] == "create" and native["sourceSqlstate"] == native["canonicalSqlstate"] == state
                and all(stock_caller(row["initialBodyContract"][form], compact=True)["status"] == delayed.status(key)
                        and row["creationContracts"][form]["status"] == "invalid"
                        and row["creationContracts"][form]["diagnostic"]["code"] == "postgresql." + state
                        for form in FORMS), ("changed initial registration or body", key))
        chosen[key] = (sql, row["sqlSha256"], native["canonicalSha256"], state)
    require(chosen.keys() == CASES.keys(), "incomplete PL catalog population")
    pairs = [[*k, *chosen[k][1:3]] for k in CASES]
    require(digest(encoded(pairs)) == REVIEWED, "unreviewed PL catalog command")
    return chosen


def context(conn):
    conn.execute(SETUP)
    snapshot = conn.execute(SNAPSHOT_SQL.format(existing="p.proname = ANY(%s)"), (NAMES,)).fetchone()[0]
    catalog = language_catalog(json.dumps(snapshot), NAMES)
    catalog["languageRoutineState"]["declarationRelations"] = [
        {"schema": ns, "name": name, "rowType": oid, "columns": columns}
        for ns, name, oid, columns in conn.execute(DECLARATIONS)]
    catalog["plpgsqlScalarTypes"] = [row for row, in conn.execute(SCALARS)]
    catalog["plpgsqlArrayInvocation"] = conn.execute(ARRAY_DESCRIPTOR).fetchone()[0]
    catalog["plpgsqlCompositeTypes"] = []
    for ns, name, kind, visible, fields in conn.execute(DESCRIPTORS):
        catalog["tables" if kind == "r" else "plpgsqlCompositeTypes"].append(
            {"name": name, "schema": ns, "exposeUnqualified": visible, "columns": fields})
    return catalog


def invocation(name):
    if name not in TRIGGERS:
        return {}
    ns, table, _ = TRIGGERS[name]
    return {"triggerInvocation": {"schema": ns, "table": table, "operation": "insert",
                                  "timing": "before", "rowLevel": True}}


def observe(conn, sql, name, call):
    import psycopg
    with conn.transaction(force_rollback=True):
        conn.execute(sql)
        ns = {"f_brtrig": "S 1", "trig": "addr_nsp"}.get(name, "public")
        (proc,), = conn.execute(PROC_ROW + " WHERE n.nspname=%s AND p.proname=%s", (ns,name)).fetchall()
        if name in TRIGGERS:
            conn.execute(TRIGGERS[name][2])
        try:
            result = conn.execute(call)
            outcome = {"sqlstate": "00000", "rows": [list(row) for row in result.fetchall()]}
        except psycopg.Error as exc:
            outcome = {"sqlstate": exc.sqlstate}
    return proc, outcome


def static(binary, schema, sql, canonical):
    def run(*args):
        p = subprocess.run([binary, *args, "--schema", schema], input=sql, text=True,
                           capture_output=True, timeout=45)
        result = strict_json(p.stdout)
        require(not p.stderr and p.returncode == (0 if args[0] == "--postgres-typed" else EXIT_CODES[result["status"]]),
                ("bad PL command output", p.stderr, result.get("status")))
        return result

    doc = run("--postgres-typed")
    statement, = doc["statements"]
    require(doc["status"] == "typed" and doc["profile"] == "postgresql-16.15-typed-script"
            and doc["contextMode"] == "shared-snapshot" and statement["canonical"] == canonical + ";"
            and "block" in statement["ast"]["routine"]["definition"]["body"]["plpgsql"],
            ("changed PL rendering or typed node", sql))
    claim = run("--assurance", "contract")
    checked = run("--assurance", "checked")
    require(statement["static"] == claim, ("typed/contract disagreement", sql, statement["static"], claim))
    return claim, checked


def compare(binary, conn, path, sql, canonical, name, call):
    create, checked = static(binary, path, sql, canonical)
    proc, outcome = observe(conn, sql, name, call)
    require(create.get("outputRoutine") == checked.get("outputRoutine"), ("different registered row", name))
    if create["status"] == "valid":
        require(create["outputRoutine"] == proc, ("wrong pg_proc row", name, create, proc))
    else:
        require("outputRoutine" not in create and "outputRoutine" not in checked, ("unproved output row", name))
    def verdict(result):
        return [result["status"], result.get("diagnostic", {}).get("code"), result["evidence"]]
    stages = {}
    for tier, result, assurance in (("contract", create, "declarative"), ("checked", checked, "executable")):
        body = result["bodyAssurance"]
        require(result["assurance"] == body["assurance"] == assurance and
                result["stage"] == "plpgsql-creation" and body["stage"] == "plpgsql-body" and
                result["profile"] == "sqlean-pg16-language-routines-v0.1" and
                body["profile"] == "sqlean-pg16-routine-body-v0.1" and
                body.get("triggerInvocationChecked", False) == (name in TRIGGERS), ("wrong PL stage", name, result))
        stages[tier] = {"creation": verdict(result), "body": verdict(body)}
    return {"tiers": stages, "nativeCreationSqlstate": "00000", "pgProc": proc, "firstUse": outcome}


def record(key, prior, catalog, observations):
    path, line = key
    name, call, _ = CASES[key]
    caller = invocation(name)
    return {"source": path, "line": line, "sqlSha256": prior[1], "canonicalSha256": prior[2],
            "initialCreationSqlstate": prior[3], "initialBodyStatus": delayed.status(key), "caller": caller,
            "catalogSha256": digest(encoded({**catalog, **caller})), "call": call, "forms": observations}


def declaration_controls(binary, path, catalog, pairs):
    """Positive metadata is required even when the first use can be checked."""
    for key, relation in (((PL, 337), "hslot"), ((PL, 1502), "found_test_tbl"), ((RANGE, 185), "rngfunc")):
        for variant in ("missing", "shadowed", "no_column") if key == (PL, 337) else ("missing", "shadowed"):
            context = deepcopy({**catalog, **invocation(CASES[key][0])})
            state = context["languageRoutineState"]
            if variant == "missing":
                del state["declarationRelations"]
            elif variant == "shadowed":
                state["visibleRelations"].append([state["temporarySchema"], relation])
            else:
                for row in state["declarationRelations"]:
                    if row["name"] == relation:
                        row["columns"] = row["columns"][1:]
            path.write_bytes(encoded(context))
            for sql in pairs[key].values():
                for result in static(binary, path, sql, pairs[key]["canonical"]):
                    require(result["status"] == "unsupported" and result["diagnostic"]["code"] ==
                            "language_routine.catalog" and "outputRoutine" not in result,
                            ("unjustified declaration", key, variant, result))


def binding_controls(binary, path, catalog, pairs):
    """Removing a cast, changing a constraint or breaking type identity prevents certification."""
    for key, name, change in (
            ((EXP, 155), "myint", {"int4Binary": False}),
            ((DOM, 564), "pos_int", {"notNull": False}),
            ((DOM, 572), "pos_int", {"checks": ["(VALUE >= 0)"]}),
            ((DOM, 679), "mynums", {"typmod": 262151}),
            ((PL, 4099), "orderedarray", {"parentOid": 23}),
            ((ENUM, 238), "rainbow", {"schema": "other"}),
            ((PL, 4058), None, {"arrayElementOid": 23})):
        context = deepcopy(catalog)
        if name is None:
            context["plpgsqlArrayInvocation"].update(change)
        else:
            row, = [r for r in context["plpgsqlScalarTypes"] if r["name"] == name]
            row.update(change)
        path.write_bytes(encoded(context))
        for sql in pairs[key].values():
            for result in static(binary, path, sql, pairs[key]["canonical"]):
                require(result["status"] in ("valid", "checked") and
                        result["bodyAssurance"]["status"] == "unsupported",
                        ("unjustified first-use binding", key, name, change, result))


# Separate from the initial body status and the later catalog replay.
# The two compilation failures do not have invocation observations.
DEFECT_SCOPE = ("If reached with stock PL/pgSQL, built-in types and operators, and any indicated composite type "
                "resolved. No registration or invocation claim.")
IDENTITY_SCOPE = ("After binding the same ordinary base type for input and result, return the input unchanged "
                  "including NULL. No registration or invocation claim.")
INDEPENDENT = {
    (CUSTOM, 26): {"stage": "on-entry", "requiresBase": "int_custom", "inputPosition": 1, "scope": IDENTITY_SCOPE},
    (ADDRESS, 36): {"stage": "on-entry", "requiresComposite": None, "sqlstate": "2F005", "scope": DEFECT_SCOPE},
    (PL, 3025): {"stage": "compilation", "requiresComposite": None, "sqlstate": "42601", "scope": DEFECT_SCOPE},
    (PL, 4752): {"stage": "compilation", "requiresComposite": "wslot", "sqlstate": "42601", "scope": DEFECT_SCOPE},
    **{(PL, line): {"stage": "on-entry", "requiresComposite": "compostype", "sqlstate": "42804", "scope": DEFECT_SCOPE}
       for line in (3178, 3187)},
}


HSTORE = "contrib/hstore/sql/hstore.sql"
SCAN_SCOPE = ("If each query reads the declared table row type, concatenate the individual row streams unchanged "
              "in scan order.")
CONFLICT_SCOPE = ("If the table row type has exactly these two bigint fields in order, resolve the first field "
                  "under the indicated conflict policy. The default policy is error.")
PAIR_SCOPE = ("If the indicated named composite has only these two unconstrained fields in order and stock coercions, "
              "derive the emitted rows or first conversion failure.")
COMPARISON_SCOPE = ("For two ordinary scalar inputs with binary casts to integer, return the indicated Boolean on "
                    "two NULLs. Otherwise compare as integers with the indicated optional NULL replacement.")
DOMAIN_SCOPE = ("Requires a nullable domain of the indicated base with no other constraints. Ordered pairs check "
                "VALUE[1] < VALUE[2] at each write and only a false comparison fails with 23514.")
POSITIVE_SCOPE = ("For a positive non-NULL argument of an integer domain with only NOT NULL and CHECK (VALUE > 0), initialization fails as shown "
                  "or the input is reduced by the indicated amount. A nonpositive result fails with 23514.")
INLINE_INTO = ("Given an integer row type and plpgsql.extra_errors including strict_multi_assignment, the first width unequal to its live column "
               "count fails with 42804.")
INLINE_POSITIVE = ("Given a nullable integer or integer array domain checking only positivity of the scalar or first "
                   "cell, the first zero fails with 23514.")
INLINE_HSTORE = ("Given the stock hstore subscript handler, assigning to this key of an initially NULL map stores one "
                 "entry. The subsequent lookup reads that value.")


def independent_facts():
    """Reviewed operands correspond to exact source and canonical hashes checked in each catalog group."""
    row = {"number": 1, "label": "hello"}
    fixed = "Return the first argument unchanged."
    numeric = "Return the first cell after any successful numeric typmod coercion."
    domains = [
        ((CASE, 206), "foodomain", "text", False, fixed),
        ((CASE, 226), "arrdomain", "integer[]", False, "Return an array of the two arguments in order."),
        ((DOM, 728), "di", "integer", False, fixed), ((DOM, 748), "di", "integer", False, fixed),
        ((DOM, 666), "mynums", "numeric[]", False, numeric), ((DOM, 679), "mynums2", "numeric[]", False, numeric),
        ((DOM, 709), "orderedpair", "integer[]", True, "Replace the second cell of {1,2} with the argument and return it."),
        ((PL, 4099), "orderedarray", "integer[]", True, "Build the pair from inputs one and two, then replace cell two with input three."),
    ]
    return {
        **{key: {"stage": "on-entry", "relation": table, "scans": count, "scope": SCAN_SCOPE}
           for key, table, count in [((VIEW, 576), "tt14t", 1), ((PL, 1490), "found_test_tbl", 1),
                                     ((PL, 1502), "found_test_tbl", 1), ((PL, 3054), "tabwithcols", 2)]},
        **{(PL, line): {"stage": "on-entry", "relation": "int8_tbl", "fields": ["q1", "q2"], "local": 42,
                        "resolution": policy, "scope": CONFLICT_SCOPE}
           for line, policy in [(3881, "error"), (3893, "variable"), (3906, "column")]},
        **{(PL, line): {"stage": "on-entry", "columns": ["integer", "varchar"], "requiresComposite": "compostype",
                        "scope": PAIR_SCOPE, **outcome}
           for line, outcome in [(3086, {"rows": [row]}), (3098, {"rows": [row]}), (3110, {"rows": [row]}),
                                (3119, {"sqlstate": "42804"}), (3128, {"rows": [row]}),
                                (3162, {"rows": [row] * 3 + [None, {"number": 2, "label": "goodbye"}]}),
                                (3199, {"sqlstate": "22P02"})]},
        **{(EXP, line): {"stage": "on-entry", "requiresBinaryInt4": "myint", "bothNull": line == 155,
                         "fallback": 0 if line == 265 else None, "scope": COMPARISON_SCOPE} for line in (155, 228, 265)},
        **{(DOM, line): {"stage": "on-entry", "requiresPositiveInt4": "pos_int", "scope": POSITIVE_SCOPE, **outcome}
           for line, outcome in [(564, {"sqlstate": "23502"}), (572, {"sqlstate": "23514"}), (580, {"subtract": 2})]},
        **{key: {"stage": "on-entry", "requiresDomain": target, "base": base, "ordered": ordered, "action": action,
                 "scope": DOMAIN_SCOPE} for key, target, base, ordered, action in domains},
        (HSTORE, 387): {"stage": "inline-entry", "requiresType": "hstore", "key": "a", "value": "b", "scope": INLINE_HSTORE},
        **{(PL, line): {"stage": "inline-entry", "requiresType": "test_01", "selectWidths": widths, "scope": INLINE_INTO}
           for line, widths in ((2686, [2, 3]), (2696, [1]))},
        **{(PL, line): {"stage": "inline-entry", "requiresType": "plpgsql_arr_domain" if line >= 4372 else "plpgsql_domain",
                        "checkedValues": tests, "array": line >= 4372, "scope": INLINE_POSITIVE}
           for line, tests in [(4350, [1]), (4357, [1, 0]), (4372, [1, 1]), (4380, [1, 0])]},
    }


INDEPENDENT.update(independent_facts())


STATE_SCOPE = ("Use stock arithmetic on the indicated bigint fields of an ordinary composite. Accumulation requires exactly these two fields, "
               "starts at a fully NULL row and returns NULL on a NULL input. Finalization narrows to integer after any division.")
INDEPENDENT.update({
    (FDW, 1462): {"stage": "on-entry", "field": "c3", "append": "_trig_update",
                  "scope": "On a BEFORE INSERT row firing with this writable text field, return NEW with the suffix appended to non-NULL field values and NULL preserved."},
    (late.SEG, 11): {"stage": "on-entry", "installed": "seg", "sqlstate": "42710",
                     "scope": "Under a writable superuser invocation with the named extension already installed, the first CREATE EXTENSION fails before any later commands."},
    (ENUM, 238): {"stage": "on-entry", "requiresEnum": "rainbow", "append": "wtf",
                  "scope": "Given stock enum output and text concatenation, append the suffix to a non-NULL label and preserve NULL."},
    (EXP, 165): {"stage": "on-entry", "inputType": "myint", "negate": "myinteq",
                 "scope": "If the named function resolves on both inputs in order and returns a Boolean, negate it and preserve NULL."},
    (CASE, 233): {"stage": "on-entry", "arrayDomain": "arrdomain",
                  "scope": "For a domain over one-dimensional integer arrays with lower bound one, stock array_eq compares corresponding cells including NULLs. A NULL array produces NULL."},
    (COPY, 384): {"stage": "on-entry", "requiresComposite": "check_con_tbl", "integerField": "f1", "greaterThan": 0,
                  "scope": "After a successful stock row_to_json notice, compare the indicated integer field against the threshold and preserve NULL."},
    **{(AGG, line): {"stage": "on-entry", "requiresComposite": "avg_state", "bigintFields": fields,
                     "operation": op, "scope": STATE_SCOPE}
       for line, op, fields in [(1010, "accumulate", ["total", "count"]), (1032, "divide", ["total", "count"]),
                                 (1043, "narrow", ["total"])]},
    (RANGE, 185): {"stage": "on-entry", "relation": "rngfunc", "integerKey": "rngfuncid",
                   "scope": "Given a readable table of the return row type, take the first row matching the integer argument in scan order or assign all NULL fields if none match."},
    (RANGE, 237): {"stage": "on-entry", "requiresComposite": "rngfunc_rescan_t", "nextval": "rngfunc_rescan_seq2",
                   "scope": "For non-NULL integer bounds and a result of integer and bigint, pair each inclusive ascending index with the corresponding successful stock nextval call."},
    (PL, 4058): {"stage": "on-entry", "arrayElement": "xy_tuple", "slice": 1,
                 "scope": "For a nonempty array of this element type with printable slices, pass each last-dimension slice unchanged to one NOTICE."},
    (PL, 2876): {"stage": "on-entry", "requiresComposite": "record_type", "map": "fipshash", "first": -8, "divisor": 2,
                 "scope": "Given a scalar text mapping and a text, integer, Boolean result descriptor, filter the stock integer series through the input bound for divisibility. Return the resolved text function of each integer spelling, the integer and its positivity in a matching row type."},
    (PL, 337): {"stage": "on-entry", "relation": "hslot", "lookup": ["hub", "name", "nslots"],
                "fields": ["hubname", "slotno", "slotname"], "label": ["HS.", "."], "maxLength": 20,
                "scope": "On a BEFORE INSERT row firing with stock text and integer operations, non-NULL input fields and bounds, at most one visible matching parent and a writable label field of sufficient length, a missing parent, out-of-range index or overlong label raises P0001. Otherwise store the trimmed key and decimal index with the indicated affixes."},
    (PL, 2192): {"stage": "after-prefix", "requiresComposite": "eitype", "preceding": 7, "result": [1, 2],
                 "scope": "Only after all earlier commands complete, if the destination and caller record both have two integer fields, the final literal SELECT replaces both cells. No assertion about earlier dynamic SQL or its effects."},
})


DYNAMIC_KEY = PL, 2192
DYNAMIC_SCOPE = ("Given this exact non-NULL identifier, visible types and caller descriptor, a readable and writable "
                 "ordinary table without constraints, policies, rules, triggers or concurrent writes, and stock operators, "
                 "insert one row. Each LIMIT 1 independently chooses a visible row after insertion. The NOTICE lists "
                 "shown assume an initially empty table. The final result is independent of both choices.")
DYNAMIC_SUFFIX = INDEPENDENT[DYNAMIC_KEY]


def dynamic_fact(table="eifoo", output="eitype", inserted=(10, 15), extra=20):
    columns = [["i", 23], ["y", 23]]
    return {"stage": "on-entry", "scope": DYNAMIC_SCOPE, "suffix": {**DYNAMIC_SUFFIX, "requiresComposite": output},
            "requiresSite": {"relationArgument": table, "table": table, "outputType": output,
                             "tableFields": columns, "compositeFields": columns, "callerTypes": [23, 23]},
            "insert": list(inserted), "expanded": [10, 1], "extra": extra,
            "emptyNotices": [[10, 1], list(inserted), [*inserted, extra]], "result": [1, 2]}


INDEPENDENT[DYNAMIC_KEY] = dynamic_fact()


def scoped(fact):
    return {**fact, "conditions": "Conditional on reaching the stated stage with stock PostgreSQL 16.15 PL/pgSQL, unshadowed built-ins, no interfering hooks and default settings unless specified. At execution, assume well-typed inputs, sufficient resources, the stated name and descriptor bindings, permissions, actual visible streams and successful external operations except for errors explicitly derived. No registration, invocation or data availability claim."}


INDEPENDENT = {key: scoped(value) for key, value in INDEPENDENT.items()}


def check_dynamic_effects(proof, effects):
    """Compare a multiset update and independent choices, imposing no physical scan order."""
    def notice(row):
        return ["NOTICE", " ".join("<NULL>" if v is None else str(v) for v in row)]

    before, after = effects["before"], effects["after"]
    site = proof["requiresSite"]
    require(site["table"] == site["relationArgument"] and site["tableFields"] == site["compositeFields"]
            and effects["fields"] == site["tableFields"] and [oid for _, oid in effects["fields"]] == site["callerTypes"],
            "wrong dynamic relation or output descriptor")
    require(Counter(map(tuple, after)) == Counter(map(tuple, [*before, proof["insert"]])),
            "dynamic INSERT did not add exactly one pair")
    expanded, selected, extended = effects["notices"]
    require(expanded == notice(proof["expanded"]) and selected in [notice(r) for r in after]
            and extended in [notice([*r, proof["extra"]]) for r in after],
            "dynamic NOTICE transfer mismatch")
    if not before:
        require(effects["notices"] == list(map(notice, proof["emptyNotices"])), "wrong isolated NOTICE sequence")
    require(proof["suffix"]["result"] == proof["result"] and
            proof["suffix"]["requiresComposite"] == site["outputType"], "lost final overwrite proof")


def check_transfer(key, proof, native):
    if proof["stage"] == "inline-entry":
        if "selectWidths" in proof:
            state = "42804" if any(w != 2 for w in proof["selectWidths"]) else "00000"
        else:
            state = "23514" if 0 in proof.get("checkedValues", []) else "00000"
        require(native["nativeCompilation"] == "00000" and native["nativeExecution"] == state,
                ("incorrect inline assignment", key))
        return
    if proof["stage"] == "compilation":
        require(native["nativeCreationSqlstate"] == proof["sqlstate"] and native["firstUse"] is None
                and native["pgProc"] is None, ("compiler rejection became an invocation", key))
        return
    if "requiresSite" in proof:
        check_dynamic_effects(proof, native["nativeEffects"])
    # Interpret each value-level transfer on the fixed catalog fixture.
    result = (CASES if key in CASES else late.CASES)[key][2]
    if "sqlstate" in proof:
        result = proof["sqlstate"]
    elif "rows" in proof:
        result = [[row["number"], row["label"]] if row else [None, None] for row in proof["rows"]]
    elif "bothNull" in proof:
        result = [[proof["bothNull"]], [False], [True], [True if proof["fallback"] == 0 else None]]
    elif "resolution" in proof:
        result = {"error": "42702", "column": [[1, 21], [2, 22]],
                  "variable": [[proof["local"], 21], [proof["local"], 22]]}[proof["resolution"]]
    elif "subtract" in proof:
        result = [[4 - proof["subtract"]]]
    elif "append" in proof:
        result = [[("red" if "requiresEnum" in proof else "fff") + proof["append"]]]
    elif "label" in proof:
        result = [[proof["label"][0] + "h" + proof["label"][1] + "2"]]
    elif "map" in proof:
        result = [[sha256(str(i).encode()).hexdigest()[:32], i, i > 0]
                  for i in range(proof["first"], -5) if i % proof["divisor"] == 0]
    elif "negate" in proof:
        result = [[None if v is None else not v] for v in (True, False, True, None)]
    elif "greaterThan" in proof:
        result = [[1 > proof["greaterThan"]]]
    elif "result" in proof:
        result = [proof["result"]]
    elif "scans" in proof:
        rows = {"tt14t": [["foo", "baz", "42"]], "found_test_tbl": [[i] for i in (2, 3, 4, 5, 6, 100)],
                "tabwithcols": [[10, 20, 30, 40], [50, 60, 70, 80]]}[proof["relation"]]
        result = sorted(rows * proof["scans"])
    expected = {"sqlstate": result} if isinstance(result, str) else {"sqlstate": "00000", "rows": result}
    require(native["nativeCreationSqlstate"] == "00000" and encoded(native["firstUse"]) == encoded(expected),
            ("incorrect on-entry obligation", key))


def verify_independent(pl, raw):
    observations = {(r["source"], r["line"]): r for group in (raw, raw["late"], raw["inline"]) for r in group["observations"]}
    seen = set()
    for row in pl["definitions"]:
        key = row["source"], row["line"]
        for form in FORMS:
            body = row["initialBodyContract"][form]
            if key not in INDEPENDENT:
                require("independentBody" not in body, ("unexpected independent body proof", key))
                continue
            proof = INDEPENDENT[key]
            blocked = (row["initialInlineRejection"][form]["status"] if proof["stage"] == "inline-entry"
                       else body["creationAssurance"]["status"])
            entry = delayed.prior_entry(key, stock_caller(body, compact=True))
            require(entry["status"] == "unsupported" and blocked == "invalid"
                    and encoded(body["independentBody"]) == encoded(proof), ("changed independent proof", key, form))
            if "requiresSite" in proof:
                require(late.dynamic_site(raw["late"]["catalog"]) == proof["requiresSite"],
                        "dynamic proof is not bound to the supplied catalog")
            check_transfer(key, proof, observations[key]["forms"][form])
        if key in INDEPENDENT:
            require(key not in seen, ("duplicate independent proof", key))
            seen.add(key)
    require(seen == INDEPENDENT.keys(), "missing independent body facts")
    return {"occurrences": len(seen),
            "compilationDefects": sum(p["stage"] == "compilation" for p in INDEPENDENT.values()),
            "fixedEntryDefects": sum(p["stage"] == "on-entry" and
                                     ("sqlstate" in p or p.get("resolution") == "error") for p in INDEPENDENT.values()),
            "retainedSuffixProofs": sum("suffix" in p for p in INDEPENDENT.values()),
            "suffixTransfers": sum(p["stage"] == "after-prefix" for p in INDEPENDENT.values()),
            "inlineTransfers": sum(p["stage"] == "inline-entry" for p in INDEPENDENT.values()),
            "entryTransfers": sum(p["stage"] == "on-entry" and "sqlstate" not in p and
                                  p.get("resolution") != "error" for p in INDEPENDENT.values())}


def independent_controls(conn, pairs):
    """Vary trigger kind, bound cursor status, type category and input nullability under rollback."""
    import psycopg
    for form in FORMS:
        with conn.transaction(force_rollback=True):
            conn.execute(pairs[CUSTOM, 26][form])
            actual = conn.execute("SELECT func_int_custom(NULL::int_custom)::text, func_int_custom('-3')::text").fetchone()
            require(actual == (None, "-3"), ("identity transfer", form, actual))
        with conn.transaction(force_rollback=True):
            conn.execute(pairs[ADDRESS, 36][form])
            conn.execute("CREATE TRIGGER tr AFTER DELETE ON fire FOR EACH STATEMENT EXECUTE FUNCTION addr_nsp.trig()")
            try:
                conn.execute("DELETE FROM fire WHERE false")
            except psycopg.Error as error:
                require(error.sqlstate == "2F005", ("statement trigger fallthrough", form, error))
            else:
                raise AssertionError("statement trigger did not fall through")
        for line, value in ((3178, 2), (3187, 42)):
            with conn.transaction(force_rollback=True):
                sql = re.sub(r'"?compostype"?', 'integer', pairs[PL, line][form])
                conn.execute(sql)
                require(conn.execute("SELECT compos()").fetchone() == (value,), ("scalar return", form, line))
        # Disable the CREATE-time validator only inside this rollback.
        # The unbound cursor is still refused at first compilation.
        for line, call in ((3025, "SELECT forc_bad()"), (4752, "SELECT fx(NULL::wslot)")):
            with conn.transaction(force_rollback=True):
                conn.execute("CREATE TYPE wslot AS (i integer)")
                conn.execute("SET LOCAL check_function_bodies = off")
                conn.execute(pairs[PL, line][form])
                try:
                    conn.execute(call)
                except psycopg.Error as error:
                    require(error.sqlstate == "42601", ("delayed compiler rejection", form, line, error))
                else:
                    raise AssertionError("compiler failure disappeared")
    # Only these two edits repair compiler errors and have successful calls.
    # The header mutations are tested separately against the proof generator.
    for key, old, new, call in (
            ((PL, 3025), "c refcursor", "c cursor for select 1 as i", "SELECT forc_bad()"),
            ((PL, 4752), "x WSlot", "x int", "SELECT fx(3)")):
        with conn.transaction(force_rollback=True):
            sql = pairs[key]["source"]
            require(sql.count(old) == 1, ("missing control operand", key))
            conn.execute(sql.replace(old, new))
            conn.execute(call)


def dynamic_controls(conn, pairs):
    """The two LIMIT 1 scans range over the table after the insertion."""
    import psycopg
    definition = pairs[DYNAMIC_KEY]
    source = definition["source"]
    variants = [(text, dynamic_fact()) for text in definition.values()]
    variants.extend([
        (source.replace("eifoo", "other_table").replace("eitype", "other_row"),
         dynamic_fact("other_table", "other_row")),
        (source.replace("values(10,15)", "values(17,53)").replace("20 from", "21 from"),
         dynamic_fact(inserted=(17, 53), extra=21)),
    ])
    for sql, proof in variants:
        site = proof["requiresSite"]
        table, composite = site["table"], site["outputType"]
        require((table, composite) in (("eifoo", "eitype"), ("other_table", "other_row")), "unreviewed dynamic names")
        for prior in ("", "(8,9)", "(NULL,7),(NULL,7)"):
            with conn.transaction(force_rollback=True):
                conn.execute(f"CREATE TABLE {table}(i int,y int); CREATE TYPE {composite} AS (i int,y int)")
                if prior:
                    conn.execute(f"INSERT INTO {table} VALUES {prior}")
                conn.execute(sql)
                call = f"SELECT * FROM execute_into_test('{table}') AS t(i int,y int)"
                rows, effects = late.observe_dynamic(conn, call, table)
                require(rows == [proof["result"]], "dynamic result depended on earlier rows")
                check_dynamic_effects(proof, effects)
    # The exact identifier and descriptors are premises, not defaults.
    for argument, fields, state in (
            ("absent_relation", "i int,y int", "42P01"),
            ("eifoo", "i bigint,y integer", "42804")):
        with conn.transaction(force_rollback=True):
            conn.execute("CREATE TABLE eifoo(i int,y int); CREATE TYPE eitype AS (i int,y int)")
            conn.execute(source)
            try:
                conn.execute(f"SELECT * FROM execute_into_test('{argument}') AS t({fields})")
            except psycopg.Error as error:
                require(error.sqlstate == state, ("wrong dynamic boundary", argument, fields, error))
            else:
                raise AssertionError(("unmet dynamic premise succeeded", argument, fields))


def transfer_controls(conn, pairs):
    """Change the bound inputs independently from the fresh-cluster and fixture receipts."""
    import psycopg
    for form in FORMS:
        def invoke(key, call, expected, setup="", attach=""):
            with conn.transaction(force_rollback=True):
                if setup:
                    conn.execute(setup)
                conn.execute(pairs[key][form])
                if attach:
                    conn.execute(attach)
                try:
                    actual = conn.execute(call).fetchall()
                except psycopg.Error as error:
                    require(isinstance(expected, str) and error.sqlstate == expected, (key, call, error))
                else:
                    require(actual == expected, (key, call, actual, expected))

        for arg, expected in [(1, "23514"), (2, "23514"), (3, [(1,)])]:
            invoke((DOM, 580), f"SELECT doubledecrement({arg})", expected)
        for line in (666, 679):
            invoke((DOM, line), "SELECT array_elem_check(NULL::numeric)", [(None,)])
            invoke((DOM, line), "SELECT array_elem_check(1234.56)", "22003")
        invoke((DOM, 709), "SELECT array_elem_check(NULL::int)", [(None,)])
        invoke((DOM, 709), "SELECT array_elem_check(1)", "23514")
        for a, b, c in [(3, 2, 4), (1, 2, 0)]:
            invoke((PL, 4099), f"SELECT testoa({a},{b},{c})", "23514")
        invoke((PL, 4099), "SELECT testoa(1,2,NULL)::int[]", [([1, None],)])
        for line in (728, 748):
            invoke((DOM, line), "SELECT dom_check(NULL)::integer, dom_check(-1)::integer", [(None, -1)])
        invoke((CASE, 206), "SELECT volfoo(NULL)::text", [(None,)])
        invoke((CASE, 226), "SELECT make_ad(NULL,4)::integer[]", [([None, 4],)])
        invoke((CASE, 233), "SELECT ad_eq(ARRAY[NULL::int]::arrdomain,ARRAY[NULL::int]::arrdomain),"
               " ad_eq(NULL::arrdomain,ARRAY[2]::arrdomain)", [(True, None)])
        invoke((ENUM, 238), "SELECT echo_me(NULL), echo_me('purple')", [(None, "purplewtf")])
        invoke((COPY, 384), "SELECT check_con_function(ROW(NULL)::check_con_tbl)", [(None,)])
        for line in (155, 228, 265):
            invoke((EXP, line), "SELECT myinteq((-1)::myint,(-1)::myint), myinteq(NULL::myint,0::myint)",
                   [(True, True if line == 265 else None)])
        invoke((EXP, 165), "SELECT myintne(NULL::myint,0::myint)", [(None,)],
               "CREATE FUNCTION myinteq(myint,myint) RETURNS bool LANGUAGE sql AS 'SELECT NULL::bool'")
        invoke((AGG, 1010), "SELECT * FROM avg_transfn(NULL::avg_state,2)", [(2, 1)])
        invoke((AGG, 1010), "SELECT * FROM avg_transfn(ROW(1,NULL)::avg_state,2)", [(3, None)])
        invoke((AGG, 1010), "SELECT * FROM avg_transfn(ROW(1,2)::avg_state,NULL)", [(None, None)])
        invoke((AGG, 1032), "SELECT avg_finalfn(ROW(-5,2)::avg_state)", [(-2,)])
        invoke((AGG, 1032), "SELECT avg_finalfn(ROW(1,0)::avg_state)", "22012")
        invoke((AGG, 1043), "SELECT sum_finalfn(ROW(2147483648,1)::avg_state)", "22003")
        invoke((FDW, 1462), 'INSERT INTO "S 1"."T 1" VALUES (NULL) RETURNING c3', [(None,)],
               attach=TRIGGERS["f_brtrig"][2])
        for name, i in [("unknown", 1), ("h", 0), ("h", 5)]:
            invoke((PL, 337), f"INSERT INTO hslot(hubname,slotno) VALUES ('{name}',{i}) RETURNING slotname",
                   "P0001", attach=TRIGGERS["tg_hslot_biu"][2])
        for line, name in [(1490, "test_table_func_rec"), (1502, "test_table_func_row")]:
            invoke((PL, line), f"SELECT * FROM {name}() WHERE a IS NULL", [(None,), (None,)],
                   "INSERT INTO found_test_tbl VALUES (NULL),(NULL)")
        invoke((PL, 3054), "SELECT count(*) FROM returnqueryf()", [(6,)],
               "INSERT INTO tabwithcols VALUES (NULL,NULL,NULL,NULL)")
        invoke((PL, 3881), "SELECT * FROM conflict_test()", "42702", "DELETE FROM int8_tbl")
        invoke((RANGE, 185), "SELECT * FROM getrngfunc9(3)", [(None, None, None)])
        invoke((RANGE, 237), "SELECT * FROM rngfunc_mat(2,3) ORDER BY i", [(2, 8), (3, 9)],
               "CREATE TYPE rngfunc_rescan_t AS (i integer,s bigint);"
               "CREATE TEMP SEQUENCE rngfunc_rescan_seq2 START 8")
        invoke((PL, 2876), "SELECT * FROM ret_query2(-7)", [("!-8", -8, False)],
               "CREATE TYPE record_type AS (x text, y int, z boolean);"
               "CREATE FUNCTION fipshash(text) RETURNS text LANGUAGE sql AS $$SELECT '!' || $1$$")
        invoke((PL, 2192), "SELECT * FROM execute_into_test('eifoo') AS t(i int,y int)", [(1, 2)],
               "CREATE TABLE eifoo (i int,y int); CREATE TYPE eitype AS (i int,y int); INSERT INTO eifoo VALUES (8,9)")
        for line in (2686, 2696):
            with conn.transaction(force_rollback=True):
                conn.execute("CREATE TEMP TABLE test_01(i int,j int)")
                conn.execute("SET LOCAL plpgsql.extra_errors='none'")
                conn.execute(pairs[PL, line][form])


def independent_cli(binary, pairs, composites, arguments):
    def read(sql, *args):
        proc = subprocess.run([binary, *args], input=sql, text=True, capture_output=True, timeout=30)
        document = strict_json(proc.stdout)
        require(not proc.stderr and proc.returncode == (0 if args[0] == "--postgres-typed" else EXIT_CODES[document["status"]]),
                ("bad independent body CLI", args, proc.stderr))
        if args[0] == "--postgres-typed":
            item, = document["statements"]
            return item["static"]["bodyAssurance"]
        return document.get("bodyAssurance", document)

    require(arguments.keys() == ARGUMENT_SITES, "incomplete argument controls")
    require(composites.keys() == COMPOSITE_SITES, "incomplete composite controls")
    for key, proof in INDEPENDENT.items():
        for sql in pairs[key].values():
            for args in (("--postgres-typed",), ("--assurance", "checked"), ("--assurance", "contract")):
                body = read(sql, *args)
                require(("signatureEntry" in body) == (key in SIGNATURE_SITES), ("signature coverage", key, args))
                require(("compositeReturn" in body) == (key in composites), ("composite coverage", key, args))
                require(("argumentEntry" in body) == (key in arguments), ("argument coverage", key, args))
                require(("installedBody" in body) == (key in INSTALLED), ("installed body", key, args))
                if key in arguments:
                    require(encoded(body["argumentEntry"]) == encoded(arguments[key]),
                            ("changed argument environment or outcome", key, args))
                if key in composites:
                    require(encoded(body["compositeReturn"]) == encoded(composites[key]),
                            ("changed composite environment or outcome", key, args))
                tier = args[-1] if args[0] == "--assurance" else "contract"
                entry = delayed.prior_entry(key, stock_caller(body), tier)
                require(entry["status"] == "unsupported" and encoded(body["independentBody"]) == encoded(proof),
                        ("changed independent body proof or discharged invocation", key, args, body))
    source = pairs[DYNAMIC_KEY]["source"]
    for old, new in [("values(10,15)", "values(10,15),(12,17)"), ("*, 20", "*, 20, 30"),
                     ("select * from", "select i from"), ("_rt.i, _rt.y", "_rt.y, _rt.i"),
                     ("limit 1", "limit 2")]:
        require(old in source and read(source.replace(old, new), "--postgres-typed")["independentBody"] == scoped(DYNAMIC_SUFFIX),
                ("a changed dynamic prefix should retain only the suffix", old))
    for changed, expected in (
            (source.replace("eifoo", "other_table").replace("eitype", "other_row"),
             dynamic_fact("other_table", "other_row")),
            (source.replace("values(10,15)", "values(17,53)").replace("20 from", "21 from"),
             dynamic_fact(inserted=(17, 53), extra=21))):
        require(read(changed, "--postgres-typed")["independentBody"] == scoped(expected),
                "dynamic derivation did not follow the changed identifier or operands")
    for key, old, new in (
            ((FDW, 1462), "NEW.c3 =", "NEW.c4 ="),
            ((AGG, 1010), "state.count + 1", "state.count + 2"),
            ((DOM, 709), "x[2] :=", "x[1] :="),
            ((EXP, 265), "coalesce($2::int, 0)", "coalesce($2::int, 1)"),
            ((PL, 337), "new.slotno < 1", "new.slotno < 2"),
            ((PL, 2192), "return _v", "return _rt"),
            ((PL, 2686), "select 1, 2, 3", "select 1, 2, 3.5"),
            ((PL, 2876), "s.x % 2", "s.x % 0"),
            ((PL, 3054), "from tabwithcols'", "from tabwithcols limit 1'"),
            ((PL, 3162), "1..3", "1..1000"),
            ((PL, 3893), "select q1,q2", "select q2,q1"),
            ((PL, 4058), "slice 1", "slice 2"),
            ((PL, 4372), "v_test || 2", "v_test || array[2]"),
            ((RANGE, 237), "for i in $1..$2", "for i in $2..$1"),
            ((CUSTOM, 26), "RETURN p_value", "RETURN FOUND"),
            ((ADDRESS, 36), "BEGIN END", "BEGIN RETURN NEW; END"),
            ((PL, 3025), "function forc_bad() returns void", "procedure forc_bad()"),
            ((CASE, 226), "volatile", "volatile stable"),
            ((EXP, 165), "immutable", "immutable stable"),
            ((EXP, 165), "myint, myint", "myint, INOUT myint"),
            ((PL, 3025), "c refcursor", "c cursor for select 1 as i"),
            ((PL, 4752), "x WSlot", "x int"),
            ((PL, 3178), "1 + 1", "2147483647 + 1"),
            ((PL, 3187), "return x", "return y")):
        sql = pairs[key]["source"]
        require(sql.count(old) == 1, ("missing adversarial operand", key))
        require("independentBody" not in read(sql.replace(old, new), "--postgres-typed"),
                ("unsupported substitution preserved a body proof", key))


def replay(args, pl):
    import psycopg
    selected = reviewed(pl)
    pairs = {}
    for key, (sql, _, expected, _) in selected.items():
        canonical = canon(args.binary, sql)
        require(digest(canonical.encode()) == expected, ("changed PL rendering before execution", key))
        pairs[key] = {"source": sql, "canonical": canonical}
    # Review the late definitions against their pinned source and canonical
    # hashes before executing the additional compiler controls.
    controls = {key: pairs[key] for key in INDEPENDENT if key in pairs}
    for key, (sql, _, expected, _) in late.review(pl).items():
        if key in INDEPENDENT:
            canonical = canon(args.binary, sql)
            require(digest(canonical.encode()) == expected, ("changed compiler control", key))
            controls[key] = {"source": sql, "canonical": canonical}
    for _, (sql, row) in inline.review(pl).items():
        key = row["source"], row["line"]
        if key in INDEPENDENT:
            canonical = canon(args.binary, sql)
            require(digest(canonical.encode()) == row["nativeDefinition"]["canonicalSha256"],
                    ("changed inline control", key))
            controls[key] = {"source": sql, "canonical": canonical}
    composites = {(row["source"], row["line"]): row["emptyCatalogContract"]["bodyContext"]["facts"]
                  for row in pl["definitions"] if (row["source"], row["line"]) in COMPOSITE_SITES}
    arguments = {(row["source"], row["line"]): row["emptyCatalogContract"]["bodyContext"]["facts"]
                 for row in pl["definitions"] if (row["source"], row["line"]) in ARGUMENT_SITES}
    independent_cli(args.binary, controls, composites, arguments)
    observations = []
    with connection(args) as pg, TemporaryDirectory() as tmp, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres",
            autocommit=True, options="-c statement_timeout=5000") as conn:
        require(conn.execute("SHOW server_version_num").fetchone()[0] == "160015", "unexpected server version")
        path = Path(tmp)/"schema.json"
        catalog = context(conn)
        independent_controls(conn, controls)
        transfer_controls(conn, controls)
        dynamic_controls(conn, controls)
        declaration_controls(args.binary, path, catalog, pairs)
        binding_controls(args.binary, path, catalog, pairs)
        for key, (name, call, _) in CASES.items():
            path.write_bytes(encoded({**catalog, **invocation(name)}))
            facts = {form: compare(args.binary, conn, path, pairs[key][form], pairs[key]["canonical"], name, call)
                     for form in FORMS}
            observations.append(record(key, selected[key], catalog, facts))
    return {"catalog": catalog, "observations": observations,
            "inline": inline.replay(args, pl, SCALARS, DESCRIPTORS),
            "late": late.replay(args, pl, DESCRIPTORS, static)}


DESCRIPTOR_DIGEST = "d0c2b774715773ceea0d561cbcf972d85f808062d7bda19320d2be2f32c6cb18"
PROC_DIGEST = "b295c5169f5bf49280a5e77c3c26b4be2740c6dcf00e1575d95636d7268a1d07"


def descriptors(catalog):
    """Normalize installation-specific OIDs after verifying cross-inventory identity."""
    data = deepcopy({k: v for k, v in catalog.items() if k != "languageRoutineState"})
    types = {t["oid"]: t for t in catalog["languageRoutineState"]["types"]}
    for fact in data["plpgsqlScalarTypes"]:
        entry = types[fact.pop("oid")]
        require(entry["schema"] == fact["schema"] and entry["name"] == fact["name"] and
                entry["ordinary"] and not entry["composite"], "wrong PL scalar identity")
        if fact["parentOid"]:
            parent = types[fact["parentOid"]]
            fact["parentOid"] = [parent["schema"], parent["name"]]
    site = data["plpgsqlArrayInvocation"]
    element = types[site["elementOid"]]
    require(site["arrayOid"] == site["elementArrayOid"] == element["arrayOid"]
            and site["elementOid"] == site["arrayElementOid"] and element["composite"]
            and (element["schema"], element["name"]) == (site["schema"], site["name"])
            and all(a.pop("relationOid") == site["relationOid"] for a in site["attributes"]),
            "wrong PL array descriptor")
    for key in ("arrayOid", "arrayElementOid", "elementOid", "elementArrayOid", "relationOid"):
        del site[key]
    return data


def provenance(pl):
    native = pl["nativeDefinitionReplay"]
    require(pl["postgresCommit"] == COMMIT and native["serverVersion"] == "160015" and
            all(re.fullmatch("[0-9a-f]{64}", s) for s in (pl["binarySha256"], native["postgresSha256"])),
            "wrong PL source report provenance")
    return {"postgresCommit": COMMIT, "serverVersion": 160015,
            "parserSha256": pl["binarySha256"], "postgresSha256": native["postgresSha256"],
            "plpgsqlReportSha256": digest((json.dumps(pl, indent=2) + "\n").encode()),
            "setupSha256": digest(encoded([SETUP, TRIGGERS]))}


def expected_tiers(expected):
    tiers = {}
    for tier, positive, negative, evidence in (
            ("contract", "valid", "invalid", "declarative-derivation"),
            ("checked", "checked", "rejected", "checker-acceptance")):
        success = [positive, None, evidence]
        body = [negative, "postgresql." + expected, "none"] if isinstance(expected, str) else success
        tiers[tier] = {"creation": success, "body": body}
    return tiers


def verify_population(pl, raw):
    """Keep all original callers, including supplied domains, composites and compilation defects."""
    def identity(row):
        return row["source"], row["line"], row["sqlSha256"]

    compiled = []
    for row in pl["definitions"]:
        key = row["source"], row["line"]
        if key in delayed.CASES:
            delayed.verify_row(key, row)
            compiled.append(identity(row))
    require(len(compiled) == len(delayed.CASES), "missing compilation comparison")
    pending = [identity(row) for row in pl["definitions"]
               if all(stock_caller(row["initialBodyContract"][f], compact=True)["status"] == "unsupported"
                      for f in FORMS)]
    observed = [identity(row) for group in (raw,raw["inline"],raw["late"]) for row in group["observations"]]
    require(len(observed) == len(set(observed)) and Counter(observed) == Counter(pending + compiled),
            "supplied PL contexts differ from the conditional and compiler-blocked bodies")


def validate(pl, report):
    """Recheck every occurrence in both forms without starting a server."""
    try:
        selected = reviewed(pl)
        raw = {k: report[k] for k in ("catalog", "observations", "inline", "late")}
        verify_population(pl, raw)
        observations_sha = digest(encoded(raw))
        require(report == {**provenance(pl), **raw, "observationsSha256": observations_sha},
                "stale PL catalog observations or source report")
        catalog = raw["catalog"]
        state = catalog["languageRoutineState"]
        language, = [lang for lang in state["languages"] if lang["name"] == "plpgsql"]
        types = {t["oid"]: t["schema"] + "." + t["name"] for t in state["types"]}
        relations = state["declarationRelations"]
        require([r["name"] for r in relations] == sorted(DECLARED_FIELDS) and all(
            r["schema"] == "public" and types[r["rowType"]] == "public." + r["name"]
            and r["columns"] == DECLARED_FIELDS[r["name"]]
            and [r["schema"], r["name"]] in state["visibleRelations"]
            and not any([ns, r["name"]] in state["visibleRelations"] for ns in state["searchPath"][:-1])
            for r in relations), "wrong PL declaration lookup facts")
        require(digest(encoded(descriptors(catalog))) == DESCRIPTOR_DIGEST
                and state["actor"] == "sqlean_test" and state["existing"] == BUILTINS and state["closedRoutines"] == NAMES
                and state["creationSchema"] == "public" and state["closedLanguages"] == ["plpgsql"]
                and state["searchPath"] == [state["temporarySchema"], "pg_catalog", "public"]
                and state["closedTypes"] is True and state["checkFunctionBodies"] is True
                and language["trusted"] is True and language["usage"] is True
                and language["validator"] == state["plpgsqlValidator"] and len(types) == len(state["types"]),
                "unexpected PL catalog descriptors")
        initial, creation, bodies, outcomes = Counter(), Counter(), Counter(), Counter()
        normalized = []
        for key, row in zip(CASES, raw["observations"], strict=True):
            forms = row["forms"]
            require(set(forms) == set(FORMS) and encoded(row) == encoded(record(key, selected[key], catalog, forms)),
                    ("wrong PL catalog identity, call or context", key))
            expected = CASES[key][2]
            outcome = {"sqlstate": expected} if isinstance(expected, str) else {"sqlstate": "00000", "rows": expected}
            tiers = expected_tiers(expected)
            for form in FORMS:
                facts = forms[form]
                proc = facts["pgProc"]
                require(facts["tiers"] == tiers and facts["nativeCreationSqlstate"] == "00000"
                        and encoded(facts["firstUse"]) == encoded(outcome) and proc["language"] == language["oid"],
                        ("PL catalog registration or execution mismatch", key, form))
                # Object identifiers depend on the initdb installation.
                normalized.append({**proc, "language": "plpgsql", "result": types[proc["result"]],
                                   "args": [types[t] for t in proc["args"]]})
            initial[row["initialCreationSqlstate"]] += 1
            creation[tiers["contract"]["creation"][0]] += 1
            bodies[tiers["contract"]["body"][0]] += 1
            outcomes[outcome["sqlstate"]] += 1
        require(digest(encoded(normalized)) == PROC_DIGEST, "changed PL pg_proc output")
        return {"independentBody": verify_independent(pl, raw),
                "inline": inline.validate(pl, raw["inline"]),
                "late": late.validate(pl, raw["late"], expected_tiers),
                "occurrences": len(selected), "forms": len(normalized), "initialRejections": dict(initial),
                "nativeCreations": len(selected), "creationContracts": dict(creation), "bodyContracts": dict(bodies),
                "firstUseSqlstates": dict(outcomes), "observationsSha256": observations_sha}
    except (KeyError, TypeError, IndexError, ValueError, AttributeError) as exc:
        raise AssertionError("malformed PL catalog evidence") from exc


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--plpgsql-report", type=Path, default=ROOT / ".lake/plpgsql-source-bodies.json")
    parser.add_argument("--report-json", type=Path, required=True)
    args = parser.parse_args()
    pl = strict_json(args.plpgsql_report.read_bytes())
    metadata = provenance(pl)

    def check_inputs():
        for path, field in ((args.binary, "parserSha256"), (args.local_bin / "postgres", "postgresSha256"),
                            (args.plpgsql_report, "plpgsqlReportSha256")):
            require(digest(path.read_bytes()) == metadata[field], ("stale PL replay input", path))

    check_inputs()
    raw = replay(args, pl)
    check_inputs()
    report = {**metadata, **raw, "observationsSha256": digest(encoded(raw))}
    summary = validate(pl, report)
    args.report_json.parent.mkdir(parents=True, exist_ok=True)
    args.report_json.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
