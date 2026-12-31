#!/usr/bin/env python3
"""Separate PostgreSQL 16.15 SQL-function registration from CTAS invocation."""
import argparse
from collections import Counter
from copy import deepcopy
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


SOURCE = "src/test/regress/sql/select_into.sql"
SOURCES = "2a1028211754f1d6fba28adc08c433bc8d87b5fe2d6ee9e289d9e1061aebec64"
FORMS = "ed0550dbc700bfd471adcd2c60465cbe64508e5c7c1dc657430787bbd8f575bb"
NATIVE = "2c062e5a46226e858f52da233e4148dd2f62e0c693531e57318ad2ef2070adb3"
PRIOR = "f49d7c5cf63c37e9ff3540e54acc03a8d73f4d5076a542dbd8a4b41bc81b3f8c"
RETAINED = "144d8e8f0869afae1fc7c0814419741a7fb8b61f753301d47721d6e837b352ab"
CREATION = "sqlean-pg16-language-routines-v0.1"
BODY = "sqlean-pg16-routine-body-v0.1"
NEW = {"original", "qualified", "partial", "nodata", "temp", "duplicate", "excess", "overlap", "scalar"}
BAD_DEFINITION = {"atomic": "0A000", "scalar": "42P13", "unbound": "42703", "missing": "42P01",
                  "empty": "42P01"}
BAD_CALL = {"duplicate": "42701", "overlap": "42701", "excess": "42601", "stable": "0A000", "occupied": "42P07"}
EFFECTS = {"createdRelation", "outputTableNamespace", "outputCatalog", "outputMaterializationState",
           "outputTablePlacement", "relationKind", "relationPersistence", "withData"}


def fixtures(binary, path):
    sql = dict(statements(SOURCE))
    require(fingerprint({i: sql[i] for i in (90, 95, 97)}) == SOURCES, "changed function or original calls")
    base = sql[90]
    cases = dict(
        original=base,
        qualified=base.replace("make_table()", "public.make_table()").replace("created_table", "public.created_table")
                      .replace("* FROM int8_tbl", "q2 AS v, q1 AS k FROM public.int8_tbl"),
        partial=base.replace("created_table", "created_table(a)"),
        nodata=base.replace("int8_tbl;", "int8_tbl WITH NO DATA;"),
        temp=base.replace("CREATE TABLE", "CREATE TEMP TABLE"),
        duplicate=base.replace("created_table", "created_table(a,a)"),
        excess=base.replace("created_table", "created_table(a,b,c)"),
        overlap=base.replace("created_table", "created_table(q2)"),
        scalar=base.replace("RETURNS VOID", "RETURNS integer"),
        guarded=base.replace("CREATE TABLE", "CREATE TABLE IF NOT EXISTS"),
        stable=base.replace("LANGUAGE SQL", "LANGUAGE SQL STABLE"),
        atomic="CREATE FUNCTION make_table() RETURNS VOID LANGUAGE SQL BEGIN ATOMIC " + base.split("$$")[1] + "END;",
        parameter=base.replace("make_table()", "make_table(k int)"),
        multi=base.replace("int8_tbl;", "int8_tbl; SELECT 1;"),
        replace=base.replace("CREATE FUNCTION", "CREATE OR REPLACE FUNCTION"),
        unbound=base.replace("* FROM", "absent_col FROM"),
        missing=base.replace("int8_tbl", "absent_src"),
    )
    docs = typed(binary, path, list(cases.values()))
    forms = {k: [q, doc["canonical"], doc["ast"]] for (k, q), doc in zip(cases.items(), docs, strict=True)}
    return forms, sql[95], sql[97]


def execute(db, sql, expected):
    # Roll back just a failed statement. Check that the validated function
    # and any table created by the first successful call are still present.
    try:
        with db.transaction():
            result = db.execute(sql)
    except psycopg.Error as exc:
        require(exc.sqlstate == expected, (sql, expected, str(exc)))
        return exc.sqlstate
    require(expected is None, ("unexpected success", sql, expected))
    if result.description:
        require(len(result.description) == 1 and result.description[0].type_code == 2278
                and result.fetchall() == [(None,)], ("void result", sql))
    return "00000"


def snapshot(db, read):
    if db.execute("SELECT to_regclass('created_table') IS NULL").fetchone() == (True,):
        return None
    kind, persistence, location = db.execute("""
        SELECT relkind, relpersistence,
          CASE WHEN relnamespace=pg_my_temp_schema() THEN 'pg_temp'
               WHEN relnamespace='public'::regnamespace THEN 'public' END
          FROM pg_class WHERE oid='created_table'::regclass""").fetchone()
    fields = db.execute("""
        SELECT attname, upper(format_type(atttypid,atttypmod)), NOT attnotnull, attcollation
        FROM pg_attribute WHERE attrelid='created_table'::regclass
        AND attnum>0 AND NOT attisdropped ORDER BY attnum""").fetchall()
    require(len(fields) == 2 and all(f[1:] == ("BIGINT", True, 0) for f in fields), fields)
    columns = [dict(name=n, type=t, nullable=b, primaryKey=False, unique=False) for n, t, b, _ in fields]
    relation = dict(name="created_table", schema=location, exposeUnqualified=True, columns=columns,
                    primaryKey=[], uniqueKeys=[], namedKeys={}, columnCollations=[])
    return dict(relationKind=kind, relationPersistence=persistence, createdRelation=relation,
                rows=sorted(db.execute(read).fetchall(), key=repr))


def native(db, key, sql, call, read):
    with db.transaction(force_rollback=True):
        if key == "occupied":
            db.execute("CREATE TABLE created_table(q1 bigint,q2 bigint)")
            db.execute("INSERT INTO created_table VALUES (100,200)")
        if key == "empty":
            db.execute("DROP TABLE int8_tbl")
        if key == "parameter":
            call = "SELECT make_table(1)"
        before = snapshot(db, read)
        result = dict(creation=execute(db, sql, BAD_DEFINITION.get(key)))
        require(snapshot(db, read) == before, ("creation executed the body", key))
        registration = """SELECT prolang, prorettype, proretset, provolatile, pronargs, prosrc
            FROM pg_proc WHERE pronamespace='public'::regnamespace AND proname='make_table' AND prokind='f'"""
        stored = db.execute(registration).fetchall()
        if result["creation"] != "00000":
            require(not stored, ("unexpected registration", stored))
            return result
        body = sql.split("$$")[1] if "$$" in sql else sql.split("'")[1]
        require(stored == [(14, 2278, False, "s" if key == "stable" else "v", int(key == "parameter"), body)],
                ("stored procedure", key, stored))
        result["first"] = execute(db, call, BAD_CALL.get(key))
        after = snapshot(db, read)
        if result["first"] != "00000":
            require(after == before, ("failed call changed table", key, after))
        else:
            expected = [] if key == "nodata" else [(b, a) for a, b in PAIRS] if key == "qualified" else PAIRS
            require(after and after["rows"] == sorted(expected, key=repr), ("seeded result", key, after))
            result.update(after)
            result["second"] = execute(db, call, None if key == "guarded" else "42P07")
            require(after == snapshot(db, read), ("repeat call changed table", key))
        require(stored == db.execute(registration).fetchall(), ("function changed", key))
        return result


def postgres(bins, schema, forms, call, read):
    with local_cluster(bins) as db:
        prepare(db, schema["tables"])
        db.execute("SET check_function_bodies=on")
        live = {}
        for key, forms_ in dict(forms, occupied=forms["original"], empty=forms["original"]).items():
            a, b = [native(db, key, sql, call, read) for sql in forms_[:2]]
            require(a == b, ("native round trip", key, a, b))
            live[key] = a
        require(db.execute("""SELECT to_regclass('created_table') IS NULL AND
            NOT EXISTS (SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace)""").fetchone() == (True,),
                "function or destination survived rollback")
        return live


def contexts(schema, forms, output):
    registry = dict(searchPath=["public"], definitions=[])
    closed = dict(schema, routineRegistry=registry)
    yield "tables", schema, forms
    yield "closed", closed, forms
    original = {"original": forms["original"]}
    source, = [t for t in schema["tables"] if t["name"] == "int8_tbl"]
    occupied = dict(tables=schema["tables"] + [dict(source, name="created_table")])
    yield "occupied", occupied, original
    yield "occupiedClosed", dict(occupied, routineRegistry=registry), original
    # The candidate must accept its actual first-call table catalog as the
    # next call's input, with no hand-edited columns or added registry.
    yield "replayed", output["catalog"], original
    yield "empty", dict(tables=[]), original
    yield "absent", dict(closed, tables=[t for t in schema["tables"] if t != source]), original
    probes = {k: forms[k] for k in ("original", "scalar")}
    yield "nonempty", dict(schema, routineRegistry=dict(registry, definitions=[
        "CREATE FUNCTION public.unrelated(integer) RETURNS integer LANGUAGE SQL AS $$SELECT $1$$"])), probes
    yield "path", dict(schema, routineRegistry=dict(registry, searchPath=["elsewhere"])), probes
    yield "registry", dict(schema, routineRegistry=dict(registry, unknown=True)), probes
    yield "extra", dict(closed, unknown=True), probes
    yield "namespace", dict(closed, tableNamespace=namespace(list(base_tables(schema)), "pg_temp_3")), probes
    for level in ("table", "column", "flag"):
        obj = deepcopy(closed)
        t, = [t for t in obj["tables"] if t["name"] == source["name"]]
        if level == "flag":
            t["columns"][0]["unique"] = True
        else:
            (t if level == "table" else t["columns"][0])["unknown"] = True
        yield level, obj, probes


def executable(doc):
    result = dict(doc, assurance="executable")
    if doc["status"] == "valid":
        result.update(status="checked", evidence="checker-acceptance", typePrecision="family")
    elif doc["status"] == "invalid":
        result.update(status="rejected")
    if "creationAssurance" in doc:
        result["creationAssurance"] = executable(doc["creationAssurance"])
    return result


def inspect(binary, path, forms):
    original = typed(binary, path, [f[0] for f in forms.values()])
    printed = typed(binary, path, [f[1] for f in forms.values()])
    for (key, (src, sql, ast)), a, b in zip(forms.items(), original, printed, strict=True):
        require(a["ast"] == b["ast"] == ast and a["canonical"] == b["canonical"] == sql
                and a["static"] == b["static"], ("typed round trip", key))
        reports = [[assurance(binary, text, tier, path) for tier in ("contract", "checked")] for text in (src, sql)]
        doc, checked = reports[0]
        require(reports[0] == reports[1] and checked == executable(doc), ("tier parity", key, reports))
        # Script analysis reports creation first, single-command assurance
        # reports the invocation first. Both must carry the same two proofs.
        body = doc.copy()
        creation = body.pop("creationAssurance", None)
        expected = dict(creation, bodyAssurance=body) if creation else doc
        require(a["static"] == expected, ("script parity", key, a["static"], expected))
        yield key, reports[0]


def invalid(doc, state):
    require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + state
            and doc["evidence"] == "none" and EFFECTS.isdisjoint(doc)
            and {"outputColumns", "outputCollations", "bodyAssurance", "creationAssurance"}.isdisjoint(doc),
            ("wrong rejection", state, doc))


def valid(doc):
    require(doc["status"] == "valid" and doc["evidence"] == "declarative-derivation"
            and doc["typePrecision"] == "exact" and doc["outputColumns"] == doc["outputCollations"] == []
            and doc["externalConditions"], doc)


def verify(key, doc, live, base):
    body = doc.copy()
    creation = body.pop("creationAssurance", doc)
    require(creation["stage"] == "sql-creation" and creation["profile"] == CREATION
            and creation["registration"] == "stock-sql-validator" and EFFECTS.isdisjoint(creation)
            and {"outputRoutine", "outputRoutineRegistry", "invocationAssurance"}.isdisjoint(creation),
            ("registration", key, creation))
    if live["creation"] != "00000":
        require("creationAssurance" not in doc, key)
        invalid(creation, live["creation"])
        return
    valid(creation)
    require(body["stage"] == "sql-invocation" and body["profile"] == BODY, ("invocation", key, body))
    if live["first"] != "00000":
        invalid(body, live["first"])
        return
    valid(body)
    require(body["withData"] == (key != "nodata") and not body.get("catalogUnchanged")
            and {"outputMaterializationState", "outputTablePlacement"}.isdisjoint(body), (key, body))
    for field in ("createdRelation", "relationKind", "relationPersistence"):
        require(body[field] == live[field], (key, field, body[field], live[field]))
    tables = base + [live["createdRelation"]]
    require(body["outputTableNamespace"] == namespace(tables, "pg_temp"), ("namespace", key, body))
    if live["relationPersistence"] == "t":
        require("outputCatalog" not in body, ("logical temporary schema", key, body))
    else:
        require(body["outputCatalog"] == dict(tables=tables) and body["catalogUnchanged"] is False,
                ("table catalog", key, body))


def replay(binary, path, schema, forms, native_reports, prior=False):
    reports, held, changes, groups = [], [], [], {}
    base = list(base_tables(schema))
    # The old binary had no successor. Its input is reconstructed from the
    # identical native descriptor and checked against the candidate below.
    expected = dict(tables=base + [native_reports["original"]["createdRelation"]])
    output = {"catalog": expected} if prior else {}
    for mode, obj, batch in contexts(schema, forms, output):
        path.write_text(json.dumps(obj))
        counts = groups[mode] = Counter()
        for key, pair in inspect(binary, path, batch):
            doc = pair[0]
            counts[doc["status"]] += 1
            reports.append([mode, key, pair])
            if mode in ("tables", "closed", "occupied", "occupiedClosed", "replayed") and key in NEW:
                changes.append([mode, key])
                if prior:
                    require(doc["status"] == "unsupported", ("prior decision", mode, key, doc))
                else:
                    live = native_reports[key if mode in ("tables", "closed") else "occupied"]
                    verify(key, doc, live, base)
                    if (mode, key) == ("tables", "original"):
                        output["catalog"] = doc["outputCatalog"]
                        require(output["catalog"] == expected, "different second-call input")
            else:
                held.append(reports[-1])
    require(len(changes) == 21 and len(held) == 34 and fingerprint(held) == RETAINED,
            ("changed boundaries", len(changes), len(held), fingerprint(held), fingerprint(reports)))
    if prior:
        require(fingerprint(reports) == PRIOR, ("changed prior reports", fingerprint(reports)))
    return reports, dict(contexts=len(reports), counts=sum(groups.values(), Counter()), cohorts=groups,
                         changed=changes, retained=len(held), reportsSha256=fingerprint(reports),
                         typedChecks=2*len(reports), directAssuranceChecks=4*len(reports))


def run(args, path):
    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    require(digest(INPUT) == INPUT_SHA, "changed nine-table regression catalog")
    schema = json.loads(INPUT.read_bytes())["schema"]
    path.write_text(json.dumps(schema))
    forms, call, read = fixtures(args.binary, path)
    require(fingerprint(list(forms.items())) == FORMS, "changed function, canonical form or AST")
    live = postgres(args.local_bin, schema, forms, call, read)
    require(fingerprint(live) == NATIVE, "changed PostgreSQL registration, invocation, rows or descriptors")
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
                  source=SOURCE, index=442, lines=[90, 95, 97], sourcesSha256=SOURCES, formsSha256=FORMS,
                  driverSha256=digest(Path(__file__)), priorSha256=PRIOR, retainedSha256=RETAINED,
                  nativeSha256=NATIVE, fixtureTypedChecks=len(forms), nativeCases=2*len(live),
                  nativeStates={s: Counter(v[s] for v in live.values() if s in v)
                                for s in ("creation", "first", "second")})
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
    print("Supplied utility functions", result["contexts"], result["counts"], len(result["changed"]), "resolved")


if __name__ == "__main__":
    main()
