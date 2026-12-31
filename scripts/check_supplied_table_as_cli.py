#!/usr/bin/env python3
"""Check PostgreSQL 16.15 CTAS table descriptors against the supplied regression tables."""
import argparse
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import INPUT, INPUT_SHA
from check_sql_polymorphic_families_cli import assurance
from check_vendored_postgresql_cli import MANIFEST, source_spans, vendored_sources


SITES = {
    36: ("alter_table", 1642), 47: ("cluster", 253), 65: ("create_index", 650),
    68: ("create_index", 748), 72: ("create_index_spgist", 5), 282: ("join", 3135),
    291: ("join", 3395), 331: ("plancache", 5), 332: ("plancache", 25),
    423: ("rowtypes", 463), 488: ("stats", 25), 540: ("test_setup", 141),
    544: ("test_setup", 167), 567: ("write_parallel", 19), 570: ("write_parallel", 31),
}
SOURCES = "e728b00d01484c507e8fdb9c27aa6a68a7ec468fae3187f07662725b1aed4f55"
FORMS = "873e093da71c0414ff8326ca61622c49bd1b703d4ed8cdbea2f7161408879b32"
NATIVE = "50429eb8bed5c2c8f5c9ae33d105c4eaf07934c20b3c0d0559bdc73b8149fa85"
PRIOR = "02a6d698a72abb0697a188eae739c0eb841184c41bb27eced6dcd9d0dd59605c"
RETAINED = "88258a87392bd4f8e0a3490b5e870d7775e202fd0e0d24d950385be6b6e0017a"
PROFILE = "sqlean-pg16-supplied-table-as-v0.1"
HELD = {"missing", "unbound", "precedence", "guarded", "storage", "wrong_point", "wrong_stat", "wrong_group"}
ERRORS = {540: "42P07", 544: "42P07", "duplicate": "42701", "excess": "42601",
          "missing": "42P01", "unbound": "42703", "precedence": "42703",
          "wrong_point": "42883", "wrong_stat": "42703", "wrong_group": "42883"}
PAIRS = [(15, 18), (5, None), (None, 42), (15, 18)]
NUMBERS = [7, -2, 0, None]
SEED = [(17, 3, 8, "ab", "cat"), (1, 7, None, "cd", None), (None, 2, 5, None, "dog"),
        (-4, 9, 42, "x", "")]


def cases():
    require(json.loads(MANIFEST.read_text())["sources"]["postgres"]["commit"] == COMMIT, "source commit")
    files = {name: path for name, path, _ in vendored_sources()}
    sources = {}
    for key, (file, line) in SITES.items():
        name = f"src/test/regress/sql/{file}.sql"
        text = files[name].read_text()
        sql, = [text[a:b] for tag, a, b in source_spans(text)
                if tag == "sql" and text.count("\n", 0, a) + 1 == line]
        sources[key] = [name, line, sql]
    require(fingerprint(sources) == SOURCES, "changed CTAS regression statements")
    statements = {k: v[2] for k, v in sources.items()}
    statements.update(
        aliases="CREATE TABLE public.copy(a,b) AS SELECT * FROM public.int8_tbl",
        partial="CREATE TEMP TABLE tmp(a) AS SELECT * FROM int8_tbl",
        nodata="CREATE TABLE empty_copy AS SELECT * FROM int8_tbl WITH NO DATA",
        duplicate="CREATE TABLE dup(a,a) AS SELECT * FROM int8_tbl",
        excess="CREATE TEMP TABLE excess(a,b,c) AS SELECT * FROM int8_tbl",
        missing="CREATE TABLE no_src AS SELECT * FROM absent_src",
        unbound="CREATE TEMP TABLE nope AS SELECT absent_col FROM int8_tbl",
        precedence="CREATE TABLE onek2 AS SELECT absent_col FROM int8_tbl",
        guarded="CREATE TABLE IF NOT EXISTS onek2 AS SELECT * FROM int8_tbl",
        storage="CREATE TEMP TABLE options USING heap AS SELECT * FROM int8_tbl",
        wrong_point=statements[72].replace("unique1,unique2", "stringu1,stringu2"),
        wrong_stat=statements[488].replace("t.seq_scan", "t.absent_stat"),
        wrong_group=statements[570].replace("stringu1", "unique1"),
    )
    return statements


def fixtures(binary, path):
    sql = cases()
    docs = typed(binary, path, list(sql.values()))
    return {k: [q, doc["canonical"], doc["ast"]] for (k, q), doc in zip(sql.items(), docs, strict=True)}


def prepare(db, tables):
    db.execute("SET search_path=public")
    for table in tables:
        fields = ", ".join(c["name"] + " " + c["type"] for c in table["columns"])
        db.execute(f"CREATE TABLE public.{table['name']} ({fields})")
    for row in PAIRS:
        db.execute("INSERT INTO int8_tbl VALUES (%s, %s)", row)
    for n in NUMBERS:
        db.execute("INSERT INTO int4_tbl VALUES (%s)", (n,))
    for table in ("tenk1", "onek"):
        for row in SEED:
            db.execute(f"INSERT INTO {table}(unique1,unique2,tenthous,stringu1,stringu2) VALUES (%s,%s,%s,%s,%s)", row)


def rows(key, values):
    if key == 488:
        # These counters and timestamps are live observations.
        return None
    if key == 423:
        # LIMIT without ORDER BY admits any two rows, respecting multiplicity.
        require(len(values) == 2 and Counter(values) <= Counter(PAIRS), ("LIMIT", values))
        return len(values)
    if key == 47:
        expected = [(i, j, *([None] * 8), k, None, None, a, b, None) for i, j, k, a, b in SEED]
    elif key == 65:
        expected = [(i, j) for i, j, *_ in SEED]
    elif key == 68:
        expected = [(i, s) for i, _, _, _, s in SEED]
    elif key == 72:
        expected = [(f"({i},{j})" if i is not None else None,) for i, j, *_ in SEED]
    elif key == 282:
        expected = [(n, -n if n is not None else None) for n in NUMBERS]
    elif key == 291:
        expected = [(i, k) for i, _, k, *_ in SEED]
    elif key in (567, 570):
        expected = [(1,), (2,), (None,)]
    elif key in ("nodata", "guarded"):
        expected = []
    else:
        expected = PAIRS
    require(Counter(values) == Counter(expected), ("stored rows", key, values))
    return sorted(values, key=repr)


def native(db, key, sql, target, denied=False):
    failure = "42501" if denied else ERRORS.get(key)
    with db.transaction(force_rollback=True):
        if denied:
            db.execute("CREATE ROLE limited")
            db.execute("REVOKE TEMP ON DATABASE postgres FROM PUBLIC")
            db.execute("GRANT SELECT ON int8_tbl TO limited")
            db.execute("SET LOCAL ROLE limited")
        try:
            db.execute(sql)
        except psycopg.Error as exc:
            require(exc.sqlstate == failure, (key, sql, failure, str(exc)))
            return dict(state=exc.sqlstate)
        require(failure is None, ("unexpected native success", key, sql))
        kind, persistence, location = db.execute("""
            SELECT relkind, relpersistence,
              CASE WHEN relnamespace=pg_my_temp_schema() THEN 'pg_temp'
                   WHEN relnamespace='public'::regnamespace THEN 'public' END
              FROM pg_class WHERE oid=%s::regclass""", (target,)).fetchone()
        fields = db.execute("""
            SELECT attname, upper(format_type(atttypid,atttypmod)), NOT attnotnull, collname
            FROM pg_attribute LEFT JOIN pg_collation ON oid=attcollation
            WHERE attrelid=%s::regclass AND attnum>0 AND NOT attisdropped ORDER BY attnum""",
                            (target,)).fetchall()
        require(fields and all(c[2] for c in fields), ("stored nullability", key, fields))
        columns = [dict(name=n, type=t, nullable=b, primaryKey=False, unique=False) for n, t, b, _ in fields]
        collations = [dict(column=n, collation=c) for n, _, _, c in fields if c is not None]
        rel = dict(name=target, schema=location, exposeUnqualified=True, columns=columns,
                   primaryKey=[], uniqueKeys=[], namedKeys={}, columnCollations=collations)
        result = db.execute(f"SELECT {'p::text' if key == 72 else '*'} FROM {target}")
        return dict(state="00000", relationKind=kind, relationPersistence=persistence,
                    createdRelation=rel, rows=rows(key, result.fetchall()))


def postgres(bins, schema, forms):
    with local_cluster(bins) as db:
        prepare(db, schema["tables"])
        results = {}
        for key, (src, printed, _) in forms.items():
            match = re.match(r"create (?:temp )?(?:table|materialized view) (?:if not exists )?(?:public\.)?(\w+)",
                             src, re.I)
            target = match.group(1).lower()
            for denied in ([True, False] if key == 36 else [False]):
                a, b = [native(db, key, q, target, denied) for q in (src, printed)]
                require(a == b, ("native round trip", key, a, b))
                results["denied" if denied else key] = a
        db.execute("CREATE TEMP TABLE session_probe(i integer)")
        temp, = db.execute("SELECT nspname FROM pg_namespace WHERE oid=pg_my_temp_schema()").fetchone()
        db.execute("DROP TABLE session_probe")
        require(re.fullmatch(r"pg_temp_\d+", temp), temp)
        return results, temp


def namespace(tables, temp):
    schemas = ["public", temp]
    return dict(creationSchema="public", namespaces=schemas, createSchemas=schemas, searchPath=schemas[::-1],
                relations=[[t["schema"], t["name"]] for t in tables],
                types=[[t["schema"], prefix + t["name"]] for t in tables for prefix in ("", "_")])


def base_tables(schema):
    types = {"int": "INTEGER", "float8": "DOUBLE PRECISION"}
    for t in schema["tables"]:
        columns = [dict(c, type=types.get(c["type"], c["type"].upper()), primaryKey=False, unique=False)
                   for c in t["columns"]]
        yield dict(name=t["name"], schema="public", exposeUnqualified=True, columns=columns,
                   primaryKey=[], uniqueKeys=[], namedKeys={}, columnCollations=[])


def contexts(schema, forms, temp):
    reg = dict(searchPath=["public"], definitions=[])
    closed = dict(schema, routineRegistry=reg)
    yield "tables", schema, forms
    yield "closed", closed, forms
    view = dict(temporarySchema=temp, canCreateTemporary=True, views=[])
    yield "physical", dict(closed, viewDefinitions=view), {k: forms[k] for k in (36, 282, 332)}
    denied = dict(view, temporarySchema="pg_temp", canCreateTemporary=False)
    yield "denied", dict(schema, viewDefinitions=denied), {36: forms[36]}
    # Neither an explicit execution snapshot nor extra metadata can be discarded.
    probes = {k: forms[k] for k in (36, 72, 488, 570)}
    yield "namespace", dict(schema, tableNamespace=namespace(list(base_tables(schema)), temp)), probes
    yield "malformed", dict(closed, materializationState={"unknown": True}), probes
    yield "path", dict(schema, routineRegistry=dict(reg, searchPath=["other"])), probes
    yield "nonempty", dict(schema, routineRegistry=dict(reg, definitions=[
        "CREATE FUNCTION public.point(integer,integer) RETURNS integer LANGUAGE sql AS $$SELECT $1$$"])), probes
    yield "registry", dict(schema, routineRegistry=dict(reg, unknown=True)), probes
    yield "extra", dict(closed, unknown=True), probes
    for level in ("table", "column"):
        obj = deepcopy(closed)
        for relation in obj["tables"]:
            (relation if level == "table" else relation["columns"][0])["unknown"] = True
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
        require(checked == expected, ("tier parity", key, doc, checked))
        yield key, reports[0]


def verify(mode, key, doc, live, base, temp, canonical):
    require(doc["profile"] == PROFILE and "staticContract" not in doc, (mode, key, doc))
    if live["state"] != "00000":
        require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + live["state"],
                ("SQLSTATE", mode, key, doc))
        return
    require(doc["status"] == "valid" and doc["evidence"] == "declarative-derivation"
            and doc["typePrecision"] == "exact" and doc["outputColumns"] == doc["outputCollations"] == []
            and doc["externalConditions"] and not doc.get("catalogUnchanged")
            and doc["withData"] == (key != "nodata"), ("creation evidence", mode, key, doc))
    relation = live["createdRelation"]
    if key == 72:
        # The schema printer qualifies catalog atoms. Check PostgreSQL's
        # actual type first, then use the corresponding SQL spelling.
        field, = relation["columns"]
        require(field["type"] == "POINT", field)
        relation = dict(relation, columns=[dict(field, type='"pg_catalog"."point"')])
    if mode == "physical":
        relation = dict(relation, schema=temp)
    require(doc["createdRelation"] == relation and doc["relationPersistence"] == live["relationPersistence"]
            and doc["relationKind"] == live["relationKind"], ("stored relation", mode, key, relation, doc))
    tables = base + [relation]
    ns = namespace(tables, temp if mode == "physical" else "pg_temp")
    after = doc["outputTableNamespace"]
    require(sorted(after["types"]) == sorted(ns["types"]) and dict(after, types=[]) == dict(ns, types=[]),
            ("namespace", key, after, ns))
    if relation["schema"] != "pg_temp" and live["relationKind"] == "r":
        require(doc["outputCatalog"] == dict(tables=tables), ("catalog", mode, key, doc["outputCatalog"]))
    else:
        require("outputCatalog" not in doc, ("unexpected physical table catalog", mode, key))
    if live["relationKind"] == "m":
        require(doc["materializedViewQuery"] == canonical.split(" AS ", 1)[1].removesuffix(" WITH DATA;"),
                ("stored definition", key, doc))
    else:
        require("materializedViewQuery" not in doc, key)


def replay(binary, path, schema, forms, live, temp, prior=False):
    reports, held, changes, cohorts = [], [], [], {}
    base = list(base_tables(schema))
    for mode, obj, batch in contexts(schema, forms, temp):
        path.write_text(json.dumps(obj))
        counts = cohorts[mode] = Counter()
        for key, pair in inspect(binary, path, batch):
            doc = pair[0]
            status = doc["status"]
            counts[status] += 1
            reports.append([mode, key, pair])
            require({"outputMaterializationState", "outputTablePlacement"}.isdisjoint(doc), (key, doc))
            if mode in {"tables", "closed", "physical", "denied"} and key not in HELD:
                changes.append([mode, key])
                if prior:
                    require(status == "unsupported", ("prior status", mode, key, doc))
                else:
                    verify(mode, key, doc, live["denied" if mode == "denied" else key], base, temp, batch[key][1])
            else:
                held.append(reports[-1])
            if status != "valid":
                require(doc["evidence"] == "none" and {"createdRelation", "outputTableNamespace", "outputCatalog",
                        "outputColumns", "materializedViewQuery"}.isdisjoint(doc), (mode, key, doc))
    require(len(changes) == 44 and len(held) == 48 and fingerprint(held) == RETAINED,
            ("boundary drift", len(changes), len(held), fingerprint(held), fingerprint(reports)))
    if prior:
        require(fingerprint(reports) == PRIOR, ("changed prior evidence", fingerprint(reports)))
    return reports, dict(contexts=len(reports), counts=sum(cohorts.values(), Counter()), cohorts=cohorts,
                         changed=changes, retained=len(held), reportsSha256=fingerprint(reports),
                         typedChecks=2*len(reports), directAssuranceChecks=4*len(reports))


def run(args, path):
    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    require(digest(INPUT) == INPUT_SHA, "changed nine-table regression catalog")
    schema = json.loads(INPUT.read_bytes())["schema"]
    path.write_text(json.dumps(schema))
    forms = fixtures(args.binary, path)
    require(fingerprint(list(forms.items())) == FORMS, "changed source, canonical form or AST")
    live, temp = postgres(args.local_bin, schema, forms)
    require(fingerprint(list(live.items())) == NATIVE, "changed native descriptors, rows or errors")
    if args.prior_binary:
        original = digest(args.prior_binary)
        before, prior = replay(args.prior_binary, path, schema, forms, live, temp, prior=True)
        require(digest(args.prior_binary) == original, "changed prior binary")
    after, result = replay(args.binary, path, schema, forms, live, temp)
    if args.prior_binary:
        diff = [[mode, key] for (mode, key, a), (_, _, b) in zip(before, after, strict=True) if a != b]
        require(diff == result["changed"], ("unexpected change", diff))
        result.update(priorBinarySha256=original, priorCounts=prior["counts"])
    require(binary == digest(args.binary) and pg == digest(args.local_bin / "postgres"), "changed executable")
    result.update(binarySha256=binary, postgresSha256=pg, serverVersion=160015, postgresCommit=COMMIT,
                  regressionIndices=SITES, sourcesSha256=SOURCES, formsSha256=FORMS, driverSha256=digest(Path(__file__)),
                  priorSha256=PRIOR, retainedSha256=RETAINED, nativeSha256=NATIVE,
                  nativeChecks=2*len(live), fixtureTypedChecks=len(forms),
                  nativeStates=Counter(v["state"] for v in live.values()),
                  regressionStates={k: live[k]["state"] for k in SITES})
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
    print("Supplied CTAS", result["contexts"], result["counts"], len(result["changed"]), "resolved")


if __name__ == "__main__":
    main()
