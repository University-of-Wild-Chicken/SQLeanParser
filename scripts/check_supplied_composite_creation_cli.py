#!/usr/bin/env python3
"""Verify PostgreSQL 16.15 table row types and their arrays in CREATE TABLE and CREATE TYPE."""
import argparse
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_polymorphic_search_path_cli import statements
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import INPUT, INPUT_SHA
from check_sql_polymorphic_families_cli import assurance
from check_supplied_table_as_cli import PAIRS, base_tables, namespace, prepare


SITES = {
    37: ("arrays", 713, "92011f9268eddcd44bdcb6a6b305a66bca523db5bedb6b034dd16cb5e9308759"),
    74: ("create_view", 665, "ed155ca35a324c246d17af9f2314500ac71bafc8718dd834097e30e228b1f819"),
    75: ("create_view", 666, "36df005d8e114ad5cb046454ab0d5399067fabd883c20d8c0c715ebdaa67e793"),
}
PROFILE = "sqlean-pg16-supplied-composite-creation-v0.1"
FORMS = "cf50289de32cfe7db275e6261f1e92b50b7d849e85a139f786aa915f7647dc7b"
NATIVE = "266945e301a8132a5c2f558e811d8da4587d7828c5c9437e7793b584920822e8"
PRIOR = "4a822cb9db0cd8c2b5d34b75e821bc152b5e4d21d0093afdc4c9d0e71988bf62"
RETAINED = "57253f268c942bf4b372cc5f908ef6e82f40c1b458edbbf07471f154cfbc9b47"
NEW = {37, 74, "mixed_type", "mixed_table", "qualified", "six", "permanent", "repeated"}
ERRORS = {75: "42704", "missing": "42704", "missing_temp": "42704", "wrong": "42704",
          "duplicate": "42701", "duplicate_temp": "42701", "occupied": "42710",
          "occupied_table": "42P07", "foreign": "3F000", "ctid_table": "42701"}


def fixtures(binary, path):
    cases = {}
    for key, (name, line, expected) in SITES.items():
        sql = dict(statements(f"src/test/regress/sql/{name}.sql"))[line]
        require(sha256(sql.encode()).hexdigest() == expected, ("changed regression input", key))
        cases[key] = sql
    cases.update(
        mixed_type="CREATE TYPE public.pairing AS (a public.int4_tbl, b int8_tbl[], c tenk1[][])",
        mixed_table="CREATE TABLE public.vectors (r public.int8_tbl, a int8_tbl[][], b int4_tbl[])",
        qualified="CREATE TEMP TABLE pg_temp.rows_in_array (v public.int8_tbl[], w onek)",
        six="CREATE TEMP TABLE matrix (v int4_tbl[][][][][][])",
        permanent="CREATE TABLE row_array (x int8_tbl[])",
        repeated="CREATE TYPE repeated_rows AS (a public.onek[], b public.onek[][])",
        missing="CREATE TYPE missing_src AS (x absent_type)",
        missing_temp="CREATE TEMP TABLE bad_array (x absent_type[])",
        duplicate="CREATE TYPE duplicated AS (x int8_tbl, x int4_tbl)",
        duplicate_temp="CREATE TEMP TABLE duplicated (x int8_tbl[], x int4_tbl)",
        occupied="CREATE TYPE int8_tbl AS (x int4_tbl)",
        occupied_table="CREATE TABLE int8_tbl (x int4_tbl[])",
        shadow="CREATE TEMP TABLE int8_tbl (x public.int4_tbl[])",
        foreign="CREATE TYPE elsewhere.bad AS (x int8_tbl)",
        stock="CREATE TYPE pg_class AS (x int8_tbl)",
        array_name="CREATE TEMP TABLE _int8_tbl (x int8_tbl[])",
        wrong="CREATE TYPE bad_schema AS (x pg_catalog.int8_tbl)",
        ctid_type="CREATE TYPE bad_attr AS (ctid int8_tbl)",
        ctid_table="CREATE TABLE bad_attr (ctid int8_tbl[])",
        nonnull="CREATE TEMP TABLE constrained (x int8_tbl[] NOT NULL)",
        nullable="CREATE TEMP TABLE explicit_null (x int8_tbl[] NULL)",
        default="CREATE TEMP TABLE populated (x int8_tbl[] DEFAULT NULL)",
        guarded="CREATE TEMP TABLE IF NOT EXISTS masked (x int8_tbl[])",
        scalar="CREATE TYPE mixed AS (x int8_tbl, n int)",
        seven="CREATE TEMP TABLE extra_rank (x int8_tbl[][][][][][][])",
        bounded="CREATE TEMP TABLE bounded (x int8_tbl[2])",
        keyword="CREATE TEMP TABLE keyword_array (x int8_tbl ARRAY)",
    )
    docs = typed(binary, path, list(cases.values()))
    return {k: [q, doc["canonical"], doc["ast"]] for (k, q), doc in zip(cases.items(), docs, strict=True)}


def descriptor(db, ast):
    table = "createTable" in ast
    declaration = ast["createTable"]["create"] if table else ast["typeDefinition"]["command"]
    name = declaration["name"]
    # Resolve the new pg_class row, its own pg_type and its automatically
    # allocated array in both directions. Never pin installation-specific OIDs.
    [(kind, persistence, schema, array_name)] = db.execute("""
        SELECT c.relkind, c.relpersistence, CASE WHEN n.oid=pg_my_temp_schema()
               THEN 'pg_temp' ELSE n.nspname END, a.typname
        FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace
        JOIN pg_type t ON t.oid=c.reltype AND t.typrelid=c.oid AND t.typtype='c'
        JOIN pg_type a ON a.oid=t.typarray AND a.typelem=t.oid AND a.typcategory='A'
        WHERE c.relname=%s AND t.typname=c.relname AND t.typnamespace=n.oid AND a.typnamespace=n.oid
              AND pg_table_is_visible(c.oid) AND pg_type_is_visible(t.oid)""", (name,)).fetchall()
    require(kind == ("r" if table else "c") and persistence == ("t" if schema == "pg_temp" else "p")
            and array_name == "_" + name, (name, kind, persistence, schema, array_name))
    # Multiple dimensions still use a single array type OID. Look up the
    # referenced row through pg_type, independently of the spelling of [].
    attrs = db.execute("""
        SELECT f.attname, t.typname, r.relname, f.attndims, NOT f.attnotnull, f.attcollation
        FROM pg_attribute f JOIN pg_type t ON f.atttypid=t.oid
        JOIN pg_type b ON b.oid=CASE WHEN f.attndims>0 THEN t.typelem ELSE t.oid END
        JOIN pg_class r ON r.oid=b.typrelid AND r.reltype=b.oid AND r.relkind='r'
        WHERE f.attrelid=%s::regclass AND f.attnum>0 AND NOT f.attisdropped AND f.atttypmod=-1
          AND r.relnamespace='public'::regnamespace AND b.typnamespace=r.relnamespace
          AND b.typtype='c' AND b.typname=r.relname AND t.typnamespace=r.relnamespace
          AND (f.attndims=0 OR (b.typarray=t.oid AND t.typcategory='A'))
        ORDER BY f.attnum""", (schema + "." + name,)).fetchall()
    expected = declaration["columns"] if table else declaration["action"]["createComposite"]["fields"]
    require(len(attrs) == len(expected) and all(nullable and not coll for *_, nullable, coll in attrs),
            ("attribute or row identity", name, attrs))
    fields = [dict(name=column, type=dict(schema="public", name=ty), rowType=dict(schema="public", name=row),
                   dimensions=rank, nullable=nullable, collation=None) for column, ty, row, rank, nullable, _ in attrs]
    return dict(schema=schema, name=name, kind="table" if table else "composite",
                temporary=persistence == "t", arrayName=array_name, fields=fields)


def native(db, key, sql, ast, view):
    with db.transaction(force_rollback=True):
        try:
            db.execute(sql)
        except psycopg.Error as exc:
            require(exc.sqlstate == ERRORS.get(key), ("unexpected SQLSTATE", key, sql, str(exc)))
            return dict(state=exc.sqlstate)
        require(key not in ERRORS, ("unexpected acceptance", key, sql))
        result = dict(state="00000")
        if key in NEW:
            result["descriptor"] = descriptor(db, ast)
        if key == 37:
            db.execute("INSERT INTO pg_temp.t1(f1) SELECT ARRAY[i] FROM public.int8_tbl i")
            values = db.execute("SELECT (f1[1]).q1, (f1[1]).q2 FROM pg_temp.t1").fetchall()
        elif key == 74:
            # The neighboring view works only when this type is installed.
            # Its independent snapshot at #75 must still hit 42704.
            db.execute(view)
            values = db.execute("SELECT ((v).x).q1, ((v).x).q2 FROM public.tt15v AS t(v)").fetchall()
        else:
            return result
        require(Counter(values) == Counter(PAIRS), ("nested row values", key, values))
        return dict(result, values=sorted(values, key=repr))


def serial_controls(db, binary, path):
    # A table named serial is a possible source row. Only unqualified
    # CREATE TABLE column types undergo PostgreSQL's serial rewrite.
    results = {}
    for alias, scalar in (("smallserial", "int2"), ("serial2", "int2"), ("serial", "int4"),
                          ("serial4", "int4"), ("bigserial", "int8"), ("serial8", "int8")):
        path.write_text(json.dumps(dict(tables=[dict(name=alias, columns=[dict(name="n", type="int")])])))
        commands = [f"CREATE TABLE t(x {alias})", f"CREATE TEMP TABLE t(x {alias}[])",
                    f"CREATE TEMP TABLE t(x public.{alias}[])", f"CREATE TYPE t AS (x {alias})"]
        docs = typed(binary, path, commands)
        with db.transaction(force_rollback=True):
            db.execute(f"CREATE TABLE public.{alias} (n int)")
            observed = []
            for i, (sql, doc) in enumerate(zip(commands, docs, strict=True)):
                try:
                    with db.transaction(force_rollback=True):
                        db.execute(sql)
                        [(stored,)] = db.execute("""
                            SELECT t.typname FROM pg_attribute a JOIN pg_type t ON t.oid=a.atttypid
                            WHERE a.attrelid='t'::regclass AND a.attname='x'""").fetchall()
                        if i >= 2:
                            verify(doc["static"], dict(state="00000", descriptor=descriptor(db, doc["ast"])), sql)
                except psycopg.Error as exc:
                    require(i == 1 and exc.sqlstate == "0A000", (sql, str(exc)))
                    stored = exc.sqlstate
                if i < 2:
                    require(doc["static"]["status"] == "unsupported" and "compositeCreation" not in doc["static"],
                            ("serial rewrite", sql, doc))
                observed.append(stored)
            require(observed == [scalar, "0A000", "_" + alias, alias], (alias, observed))
            results[alias] = observed
    return results


def postgres(bins, schema, forms, binary, path):
    with local_cluster(bins) as db:
        db.execute("SET search_path=public")
        controls = serial_controls(db, binary, path)
        prepare(db, schema["tables"])
        observed = {}
        for key, (src, printed, ast) in forms.items():
            a, b = [native(db, key, text, ast, forms[75][i]) for i, text in enumerate((src, printed))]
            require(a == b, ("native round trip", key, a, b))
            observed[key] = a
        require(db.execute("""SELECT to_regtype('public.nestedcomposite') IS NULL
            AND to_regclass('pg_temp.t1') IS NULL AND to_regclass('public.tt15v') IS NULL""").fetchone() == (True,),
            "object survived rollback")
    return observed, controls


def contexts(schema, forms):
    reg = dict(searchPath=["public"], definitions=[])
    closed = dict(schema, routineRegistry=reg)
    yield "tables", schema, forms
    yield "closed", closed, forms
    probes = {k: forms[k] for k in (37, 74)}
    public = [dict(t, schema="public", exposeUnqualified=True) for t in schema["tables"]]
    yield "qualifiedTables", dict(tables=public), probes
    yield "qualifiedClosed", dict(closed, tables=public), probes
    yield "missingSource", dict(closed, tables=[t for t in public if t["name"] != "int8_tbl"]), probes
    # The name _int8_tbl may no longer identify the array of int8_tbl.
    yield "arrayConflict", dict(schema, tables=public + [dict(public[0], name="_int8_tbl")]), probes
    yield "nonempty", dict(schema, routineRegistry=dict(reg, definitions=[
        "CREATE FUNCTION public.unrelated(integer) RETURNS integer LANGUAGE SQL AS $$SELECT $1$$"])), probes
    yield "path", dict(schema, routineRegistry=dict(reg, searchPath=["other"])), probes
    yield "registry", dict(schema, routineRegistry=dict(reg, unknown=True)), probes
    yield "extra", dict(closed, unknown=True), probes
    ns = namespace(list(base_tables(schema)), "pg_temp_3")
    ns["relations"].append(["pg_temp_3", "t1"])
    ns["types"].extend([["pg_temp_3", "t1"], ["pg_temp_3", "_t1"]])
    yield "namespace", dict(schema, tableNamespace=ns), probes
    yield "malformed", dict(closed, typeDefinitionState={"unknown": True}), probes
    for level in ("hidden", "otherSchema", "table", "column"):
        obj = dict(closed, tables=deepcopy(public))
        source, = [t for t in obj["tables"] if t["name"] == "int8_tbl"]
        if level in ("hidden", "otherSchema"):
            source["exposeUnqualified"] = False
            if level == "otherSchema":
                source["schema"] = "elsewhere"
        else:
            (source if level == "table" else source["columns"][0])["unknown"] = True
        yield level, obj, probes


def inspect(binary, path, forms):
    original = typed(binary, path, [f[0] for f in forms.values()])
    printed = typed(binary, path, [f[1] for f in forms.values()])
    for (key, (src, sql, ast)), a, b in zip(forms.items(), original, printed, strict=True):
        require(a["ast"] == b["ast"] == ast and a["canonical"] == b["canonical"] == sql
                and a["static"] == b["static"], ("typed round trip", key))
        reports = [[assurance(binary, text, tier, path) for tier in ("contract", "checked")] for text in (src, sql)]
        require(reports[0] == reports[1] and reports[0][0] == a["static"], ("direct parity", key, reports))
        doc, checked = reports[0]
        expected = dict(doc, assurance="executable")
        if doc["status"] == "valid":
            expected.update(status="checked", evidence="checker-acceptance", typePrecision="family")
        elif doc["status"] == "invalid":
            expected.update(status="rejected")
        if checked != expected:
            # The older table fallback may instead issue expanded.rejected.
            # Exact responses at both tiers are pinned for every such case.
            require("createTable" in ast and doc["status"] in ("invalid", "unsupported")
                    and checked["status"] == "rejected" and checked["evidence"] == "none"
                    and checked["profile"] == "sqlean-expanded-v0"
                    and checked["diagnostic"]["code"] == "expanded.rejected", ("tier parity", key, reports[0]))
        yield key, reports[0]


def verify(doc, live, key):
    require(doc["profile"] == PROFILE and doc["status"] == "valid"
            and doc["evidence"] == "declarative-derivation" and doc["typePrecision"] == "exact"
            and doc["outputColumns"] == doc["outputCollations"] == [] and doc["externalConditions"]
            and doc["catalogUnchanged"] is False, ("creation evidence", key, doc))
    require(doc["compositeCreation"] == live["descriptor"] and live["state"] == "00000"
            and {"outputCatalog", "outputTypeDefinitionState", "outputStructuredTypeState",
                 "staticContract", "diagnostic"}.isdisjoint(doc), ("typed descriptor", key, live, doc))


def replay(binary, path, schema, forms, live, prior=False):
    reports, held, changes, groups = [], [], [], {}
    for mode, obj, batch in contexts(schema, forms):
        path.write_text(json.dumps(obj))
        counts = groups[mode] = Counter()
        for key, pair in inspect(binary, path, batch):
            doc = pair[0]
            counts[doc["status"]] += 1
            reports.append([mode, key, pair])
            if mode in ("tables", "closed", "qualifiedTables", "qualifiedClosed") and key in NEW:
                changes.append([mode, key])
                if prior:
                    require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] in
                            {"type_definition.catalog", "ddl_shape", "ddl_namespace", "environment_type"},
                            (mode, key, doc))
                else:
                    verify(doc, live[key], key)
            else:
                require(all("compositeCreation" not in d for d in pair), ("overreach", mode, key))
                held.append(reports[-1])
    require(len(changes) == 20 and len(held) == 68 and fingerprint(held) == RETAINED,
            ("boundary drift", len(changes), len(held), fingerprint(held), fingerprint(reports)))
    if prior:
        require(fingerprint(reports) == PRIOR, ("changed prior parser", fingerprint(reports)))
    return reports, dict(contexts=len(reports), counts=sum(groups.values(), Counter()), cohorts=groups,
                         changed=changes, retained=len(held), reportsSha256=fingerprint(reports),
                         typedChecks=2*len(reports), directAssuranceChecks=4*len(reports))


def run(args, path):
    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    require(digest(INPUT) == INPUT_SHA, "changed nine-table regression catalog")
    schema = json.loads(INPUT.read_bytes())["schema"]
    path.write_text(json.dumps(schema))
    forms = fixtures(args.binary, path)
    require(fingerprint(list(forms.items())) == FORMS, "changed source, canonical form or AST")
    live, controls = postgres(args.local_bin, schema, forms, args.binary, path)
    require(fingerprint(list(live.items())) == NATIVE, "changed PostgreSQL names, descriptors, rows or errors")
    if args.prior_binary:
        original = digest(args.prior_binary)
        before, prior = replay(args.prior_binary, path, schema, forms, live, prior=True)
        require(digest(args.prior_binary) == original, "changed prior binary")
    after, result = replay(args.binary, path, schema, forms, live)
    if args.prior_binary:
        diff = [[mode, key] for (mode, key, a), (_, _, b) in zip(before, after, strict=True) if a != b]
        require(diff == result["changed"], ("unexpected change", diff))
        result.update(priorBinarySha256=original, priorCounts=prior["counts"])
    require(binary == digest(args.binary) and pg == digest(args.local_bin / "postgres"), "changed executable")
    result.update(binarySha256=binary, postgresSha256=pg, serverVersion=160015, postgresCommit=COMMIT,
                  regressionIndices=SITES, formsSha256=FORMS, driverSha256=digest(Path(__file__)),
                  priorSha256=PRIOR, retainedSha256=RETAINED, nativeSha256=NATIVE,
                  nativeChecks=2*len(live), fixtureTypedChecks=len(forms), serialControls=controls,
                  nativeStates=Counter(v["state"] for v in live.values()),
                  descriptors={k: live[k]["descriptor"] for k in (37, 74)})
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as root:
        result = run(args, Path(root) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Supplied composite creation", result["contexts"], result["counts"], len(result["changed"]), "resolved")


if __name__ == "__main__":
    main()
