#!/usr/bin/env python3
"""Replay literal PL/pgSQL EXPLAIN ANALYZE destinations against PostgreSQL 16.15."""
import argparse
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg
from psycopg import sql

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_plpgsql_inline_population_cli import FIRST, SECOND, source
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import INPUT, INPUT_SHA
from check_sql_polymorphic_families_cli import assurance
from check_supplied_table_as_cli import base_tables, namespace, prepare


PROFILE = "sqlean-pg16-supplied-inline-population-v0.1"
FORMS = "536a20f8b31b9b0740d5eeb00828d06fb648cbdf904b0fdb787a9f857918423f"
NATIVE = "4f4fcbf8e84bd30f84bdc0487fb0f97f825e761d8ee4beac0ca6a1c6663c497a"
PRIOR = "384f76a5dcf68d6ef7d778783f01e1ab6eb34fb19ed165260b8d40f72e62fe8d"
RETAINED = "bf074e3950cac86924f477411bd88308d927aa44a6771154d262c7df287e31ae"
HELD = {"plan", "project", "qualified", "guarded"}
FAILURES = {"occupied-first": ("42P07", 1), "occupied-second": ("42P07", 2),
            "duplicate": ("42P07", 2), "missing-first": ("42P01", 1),
            "missing-second": ("42P01", 2), "precedence": ("42P01", 2)}


def cases():
    raw = source()
    chain = SECOND.replace("int8_tbl WITH NO DATA", "easi WITH DATA")
    none = "EXPLAIN ANALYZE CREATE TABLE easi AS SELECT * FROM int8_tbl WITH NO DATA"
    third = "EXPLAIN ANALYZE SELECT * INTO TABLE final_copy FROM easi2"
    return {
        443: raw,
        "chain": raw.replace(SECOND, chain),
        "three": raw.replace(SECOND, chain + "'; EXECUTE '" + third),
        "empty-chain": raw.replace(FIRST, none).replace(SECOND, chain),
        "single": raw.replace("EXECUTE '" + SECOND + "';", ""),
        "different": raw.replace(SECOND, SECOND.replace("int8_tbl WITH NO DATA", "int4_tbl WITH DATA")),
        "occupied-first": raw.replace("TABLE easi FROM", "TABLE onek FROM"),
        "occupied-second": raw.replace("TABLE easi2 AS", "TABLE tenk2 AS"),
        "duplicate": raw.replace("TABLE easi2 AS", "TABLE easi AS"),
        "missing-first": raw.replace(FIRST, FIRST.replace("int8_tbl", "missing")),
        "missing-second": raw.replace(SECOND, SECOND.replace("int8_tbl", "missing")),
        "precedence": raw.replace(SECOND, SECOND.replace("easi2", "easi").replace("int8_tbl", "missing")),
        "plan": raw.replace("EXPLAIN ANALYZE", "EXPLAIN"),
        "project": raw.replace("SELECT *", "SELECT q1"),
        "qualified": raw.replace("FROM int8_tbl", "FROM public.int8_tbl"),
        "guarded": raw.replace("CREATE TABLE easi2", "CREATE TABLE IF NOT EXISTS easi2"),
    }


def fixtures(binary, path):
    inputs = cases()
    docs = typed(binary, path, list(inputs.values()))
    return {k: [text, doc["canonical"], doc["ast"]] for (k, text), doc in zip(inputs.items(), docs, strict=True)}


def commands(text):
    return [line.split("'", 1)[0] for line in text.split("EXECUTE '")[1:]]


def action(command):
    words = command.split()
    create = words[2] == "CREATE"
    return dict(source=words[words.index("FROM")+1], target=words[words.index("TABLE")+1],
                command="create-table-as" if create else "select-into", withData="WITH NO DATA" not in command)


def inventory(db):
    return db.execute("""
        SELECT c.relname, t.typname, a.typname, c.oid, t.oid, a.oid
        FROM pg_class c JOIN pg_type t ON t.oid = c.reltype JOIN pg_type a ON a.oid = t.typarray
        WHERE c.relnamespace = 'public'::regnamespace ORDER BY c.relname""").fetchall()


def stored(db, name):
    rel = db.execute("""
        SELECT c.relkind, c.relpersistence, c.relispopulated, t.typname, a.typname
        FROM pg_class c JOIN pg_type t ON t.oid=c.reltype JOIN pg_type a ON a.oid=t.typarray
        WHERE c.relnamespace='public'::regnamespace AND c.relname=%s""", (name,)).fetchone()
    require(rel == ("r", "p", True, name, "_" + name), (name, rel))
    attributes = db.execute("""
        SELECT attname, upper(format_type(atttypid,atttypmod)), NOT attnotnull, attcollation
        FROM pg_attribute WHERE attrelid=%s::regclass AND attnum>0 AND NOT attisdropped ORDER BY attnum""",
                            ("public." + name,)).fetchall()
    require(attributes and all(nullable and coll == 0 for _, _, nullable, coll in attributes), attributes)
    columns = [dict(name=n, type=t, nullable=b, primaryKey=False, unique=False) for n, t, b, _ in attributes]
    return dict(name=name, schema="public", exposeUnqualified=True, columns=columns,
                primaryKey=[], uniqueKeys=[], namedKeys={}, columnCollations=[])


def read(db, name):
    return db.execute(sql.SQL("SELECT * FROM public.{}").format(sql.Identifier(name))).fetchall()


def native(db, key, text, source_sql):
    before = inventory(db)
    expected = FAILURES.get(key)
    statements = commands(source_sql)
    try:
        with db.transaction(force_rollback=True):
            db.execute(text)
            require(expected is None, ("unexpected success", key, text))
            if key in HELD:
                return dict(state="00000")
            steps = [action(cmd) for cmd in statements]
            relations, contents = [], []
            for step in steps:
                name = step["target"]
                relations.append(stored(db, name))
                rows = read(db, name)
                want = read(db, step["source"]) if step["withData"] else []
                require(Counter(rows) == Counter(want), ("row bag", key, step, rows, want))
                contents.append(sorted(rows, key=repr))
            require(len(inventory(db)) == len(before) + len(steps), ("unexpected table count", key))
            return dict(state="00000", relations=relations, rows=contents)
    except psycopg.Error as err:
        require(expected and err.sqlstate == expected[0], (key, text, str(err)))
        command = statements[expected[1]-1]
        require(command in (err.diag.context or "") or command == err.diag.internal_query,
                ("wrong failing command", command, str(err)))
        return dict(state=err.sqlstate, failedAt=expected[1])
    finally:
        require(inventory(db) == before, ("relation escaped rollback", key))


def postgres(bins, schema, forms):
    live = {}
    with local_cluster(bins) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        prepare(db, schema["tables"])
        for key, (raw, printed, _) in forms.items():
            a, b = [native(db, key, text, raw) for text in (raw, printed)]
            require(a == b, ("native spelling drift", key, a, b))
            live[key] = a
    return live


def contexts(schema, forms):
    registry = dict(searchPath=["public"], definitions=[])
    closed = dict(schema, routineRegistry=registry)
    yield "tables", schema, forms
    yield "closed", closed, forms
    probe = {443: forms[443]}
    yield "empty", dict(tables=[]), probe
    yield "namespace", dict(schema, tableNamespace=namespace(list(base_tables(schema)), "pg_temp")), probe
    yield "path", dict(schema, routineRegistry=dict(registry, searchPath=["other"])), probe
    yield "registry", dict(schema, routineRegistry=dict(registry, definitions=[
        "CREATE FUNCTION public.extra(integer) RETURNS integer LANGUAGE sql AS $$SELECT $1$$"])), probe
    yield "extra", dict(closed, unknown=True), probe
    yield "views", dict(schema, viewDefinitions=dict(temporarySchema="pg_temp", views=[])), probe
    for level in ("table", "column"):
        altered = deepcopy(closed)
        for table in altered["tables"]:
            (table if level == "table" else table["columns"][0])["unknown"] = True
        yield level, altered, probe


def read_report(binary, path, forms):
    original = typed(binary, path, [v[0] for v in forms.values()])
    printed = typed(binary, path, [v[1] for v in forms.values()])
    for (key, (raw, canonical, ast)), a, b in zip(forms.items(), original, printed, strict=True):
        require(a["ast"] == b["ast"] == ast and a["canonical"] == b["canonical"] == canonical, key)
        reports = []
        for text, row in ((raw, a), (canonical, b)):
            item = dict(row["static"])
            compilation = item.pop("inlineCompilation")
            stored_body = (text.split("$$")[1] if text == raw else
                           text.removeprefix("DO LANGUAGE plpgsql '").removesuffix("';").replace("''", "'"))
            require(compilation == dict(stage="plpgsql-inline-compilation", status="valid", source=stored_body),
                    ("inline compilation", key, text, compilation))
            direct, checked = [assurance(binary, text, tier, path) for tier in ("contract", "checked")]
            expected = dict(item, assurance="executable")
            if item["status"] == "valid":
                expected.update(status="checked", typePrecision="family", evidence="checker-acceptance")
            elif item["status"] == "invalid":
                expected.update(status="rejected")
            require(item == direct and expected == checked, ("tier drift", key, item, direct, checked))
            reports.append([item, checked])
        require(reports[0] == reports[1], ("spelling drift", key, reports))
        yield key, reports[0]


def verify(key, doc, raw, native_result, base):
    steps = [action(cmd) for cmd in commands(raw)]
    failed = native_result.get("failedAt")
    explained = dict(stage="inline-execution", commands=steps, failedAt=failed,
                     completed=failed-1 if failed else len(steps))
    require(doc["profile"] == PROFILE and doc["externalConditions"] and doc["explainedPopulation"] == explained
            and "staticContract" not in doc, ("command order", key, doc))
    if failed:
        require(doc["status"] == "invalid" and doc["evidence"] == "none"
                and doc["diagnostic"]["code"] == "postgresql." + native_result["state"]
                and "catalogUnchanged" not in doc and not any(k.startswith("output") for k in doc),
                ("failed block leaked a successor", key, doc))
        return
    tables = base + native_result["relations"]
    ns = namespace(tables, "pg_temp")
    after = doc["outputTableNamespace"]
    require(doc["status"] == "valid" and doc["evidence"] == "declarative-derivation"
            and doc["typePrecision"] == "exact" and doc["outputColumns"] == doc["outputCollations"] == []
            and doc["catalogUnchanged"] is False and doc["outputCatalog"] == dict(tables=tables)
            and sorted(ns["types"]) == sorted(after["types"]) and dict(ns, types=[]) == dict(after, types=[]),
            ("descriptor mismatch", key, doc))


def replay(binary, path, schema, forms, live, prior=False):
    reports, held, changed, cohorts = [], [], [], {}
    base = list(base_tables(schema))
    for mode, obj, batch in contexts(schema, forms):
        path.write_text(json.dumps(obj))
        counts = cohorts[mode] = Counter()
        for key, pair in read_report(binary, path, batch):
            doc = pair[0]
            counts[doc["status"]] += 1
            reports.append([mode, key, pair])
            require({"outputMaterializationState", "outputTablePlacements", "resultRows"}.isdisjoint(doc), doc)
            if mode in {"tables", "closed"} and key not in HELD:
                changed.append([mode, key])
                if prior:
                    require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "plpgsql_dynamic_sql",
                            ("prior deferral", mode, key, doc))
                else:
                    verify(key, doc, batch[key][0], live[key], base)
            else:
                require(doc["profile"] != PROFILE, ("unexpected projection", mode, key, doc))
                held.append(reports[-1])
    require(len(changed) == 24 and len(held) == 16 and fingerprint(held) == RETAINED,
            ("boundary drift", len(changed), len(held), fingerprint(held), fingerprint(reports)))
    if prior:
        require(fingerprint(reports) == PRIOR, ("prior drift", fingerprint(reports)))
    return reports, dict(contexts=len(reports), counts=sum(cohorts.values(), Counter()), cohorts=cohorts,
                         changed=changed, retained=len(held), reportsSha256=fingerprint(reports),
                         typedChecks=2*len(reports), directAssuranceChecks=4*len(reports))


def run(args, path):
    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    require(digest(INPUT) == INPUT_SHA, "changed nine-table inventory")
    schema = json.loads(INPUT.read_bytes())["schema"]
    path.write_text(json.dumps(schema))
    forms = fixtures(args.binary, path)
    require(fingerprint(list(forms.items())) == FORMS, "changed source, printed form or AST")
    live = postgres(args.local_bin, schema, forms)
    require(fingerprint(list(live.items())) == NATIVE, "changed native rows, descriptors or errors")
    if args.prior_binary:
        original = digest(args.prior_binary)
        before, prior = replay(args.prior_binary, path, schema, forms, live, prior=True)
        require(original == digest(args.prior_binary), "changed prior parser")
    after, result = replay(args.binary, path, schema, forms, live)
    if args.prior_binary:
        diff = [[m, k] for (m, k, a), (_, _, b) in zip(before, after, strict=True) if a != b]
        require(diff == result["changed"], ("unexpected changes", diff))
        result.update(priorBinarySha256=original, priorCounts=prior["counts"])
    require(binary == digest(args.binary) and pg == digest(args.local_bin / "postgres"), "changed executable")
    result.update(binarySha256=binary, postgresSha256=pg, driverSha256=digest(Path(__file__)),
                  serverVersion=160015, postgresCommit=COMMIT, regressionIndex=443,
                  inventorySha256=INPUT_SHA, formsSha256=FORMS, nativeSha256=NATIVE,
                  priorSha256=PRIOR, retainedSha256=RETAINED, nativeChecks=2*len(live),
                  fixtureTypedChecks=len(forms), nativeStates=Counter(r["state"] for r in live.values()))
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
    print("Supplied inline population", result["contexts"], result["counts"], len(result["changed"]), "resolved")


if __name__ == "__main__":
    main()
