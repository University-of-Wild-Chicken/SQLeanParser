#!/usr/bin/env python3
"""Compare parallel_workers changes against PostgreSQL 16.15 relation options."""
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
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import INPUT, INPUT_SHA
from check_relation_alterations_cli import PROFILE as FULL_PROFILE, RELS, SETUP
from check_supplied_table_as_cli import base_tables, inspect, namespace
from check_vendored_postgresql_cli import MANIFEST, source_spans, vendored_sources


SITES = {24: 1244, 448: 82, 454: 108, 457: 118, 458: 124, 464: 173, 465: 174}
SOURCES = "cea1898acdad4d0c64c2038e689771ef82ce721a3753c18c02f4d8704f28a65e"
PROFILE = "sqlean-pg16-supplied-parallel-workers-v0.1"
FORMS = "f513660cd901c3218f9502273753416d2eacc446b995c13222d6579b5054e211"
NATIVE = "66a39a618df211ea3167d2da11b0375e9cb67658c939e2b2f591537447084a85"
PRIOR = "7288ca8d1ebfac1f8a2a6c56b32a3f76555a197e5fe20b6f7326a7e77d87f511"
RETAINED = "5311c39148d99a72614e67bca6ac24ed684ebfccc0a9431267667836a54fcc30"
VALUES = {24: "4", 448: "4", 454: "0", 457: None, 458: "2", 464: "0", 465: "1",
          "upper": "1024", "high": "1025", "low": "-1", "reset": None}
ERRORS = {"high": "22023", "low": "22023", "missing": "42P01"}
RICH = (24, 457, "upper", "high", "low")


def fixtures(binary, path):
    require(json.loads(MANIFEST.read_text())["sources"]["postgres"]["commit"] == COMMIT, "source commit")
    files = {name: source for name, source, _ in vendored_sources()}
    sources = {}
    for index, line in SITES.items():
        name = "src/test/regress/sql/" + ("aggregates.sql" if index == 24 else "select_parallel.sql")
        text = files[name].read_text()
        sql, = [text[a:b] for tag, a, b in source_spans(text)
                if tag == "sql" and text.count("\n", 0, a) + 1 == line]
        sources[index] = [name, line, sql]
    require(fingerprint(sources) == SOURCES, "changed upstream ALTER TABLE slices")
    queries = {index: row[2] for index, row in sources.items()}
    queries.update(
        upper="ALTER TABLE public.tenk1 SET (parallel_workers=1024)",
        high="ALTER TABLE tenk1 SET (parallel_workers=1025)",
        low="ALTER TABLE tenk1 SET (parallel_workers=-1)",
        reset="ALTER TABLE public.tenk1 RESET (parallel_workers)",
        missing="ALTER TABLE absent SET (parallel_workers=2)",
        only="ALTER TABLE ONLY tenk1 SET (parallel_workers=2)",
        guarded="ALTER TABLE IF EXISTS tenk1 SET (parallel_workers=2)",
        quoted="ALTER TABLE tenk1 SET (parallel_workers='2')",
        combined="ALTER TABLE tenk1 SET (parallel_workers=2, fillfactor=85)",
        other="ALTER TABLE tenk1 RESET (fillfactor)",
    )
    docs = typed(binary, path, list(queries.values()))
    return {k: [sql, doc["canonical"], doc["ast"]] for (k, sql), doc in zip(queries.items(), docs, strict=True)}


def options(db):
    return {name: opts for name, opts in db.execute("""
        SELECT relname, coalesce((SELECT jsonb_object_agg(option_name, option_value)
            FROM pg_options_to_table(reloptions)), '{}'::jsonb)
        FROM pg_class WHERE relnamespace='public'::regnamespace AND relname IN ('tenk1','tenk2')""")}


def native(db, key, sql, before):
    state = "00000"
    with db.transaction(force_rollback=True):
        try:
            with db.transaction():
                db.execute(sql)
        except psycopg.Error as exc:
            state = exc.sqlstate
        require(state == ERRORS.get(key, "00000"), ("native error", key, sql, state))
        after = options(db)
        expected = deepcopy(before)
        if state == "00000":
            target = expected["tenk2" if key in (454, 457, 458, 465) else "tenk1"]
            if key == "other":
                target.pop("fillfactor", None)
            elif VALUES.get(key, "2") is None:
                target.pop("parallel_workers", None)
            else:
                target["parallel_workers"] = VALUES.get(key, "2")
                if key == "combined":
                    target["fillfactor"] = "85"
        require(after == expected, ("changed unrelated options", key, before, after))
        return dict(state=state, after=after)


def rich_state(db):
    # Read the same detailed projection as the full relation-alteration driver.
    db.execute(SETUP.split(" CREATE TABLE tab", 1)[0])
    relations, = db.execute(RELS.replace("('tab','idx','ft')", "('tenk1','tenk2')")).fetchone()
    database, path, superuser = db.execute("""
        SELECT current_database(), current_schemas(true), rolsuper FROM pg_roles WHERE rolname=current_user""").fetchone()
    require(path == ["pg_catalog", "public"] and len(relations) == 2, (database, path))
    return dict(database=database, schemas=path, usableSchemas=path, searchPath=path,
                tablespaces=["pg_default", "pg_global"], writableSpaces=["pg_default", "pg_global"],
                defaultSpace="pg_default", methods=["heap"], superuser=superuser,
                closedNames=["tenk1", "tenk2"], relations=relations)


def postgres(bins, schema, forms):
    live = []
    with local_cluster(bins) as db:
        db.execute("SET search_path=public")
        for table in schema["tables"]:
            columns = ", ".join(c["name"] + " " + c["type"] for c in table["columns"])
            db.execute(f"CREATE TABLE public.{table['name']} ({columns})")
        for seeded in (False, True):
            if seeded:
                for name in ("tenk1", "tenk2"):
                    db.execute(f"ALTER TABLE {name} SET (fillfactor=79, autovacuum_enabled=false, parallel_workers=7)")
            before = options(db)
            expected = dict(fillfactor="79", autovacuum_enabled="false", parallel_workers="7") if seeded else {}
            require(before == {"tenk1": expected, "tenk2": expected}, ("initial options", before))
            observed = {}
            for key, (src, printed, _) in forms.items():
                a, b = [native(db, key, sql, before) for sql in (src, printed)]
                require(a == b and options(db) == before, ("native parity or rollback", key))
                observed[key] = a
            live.append((before, observed))
        rich = rich_state(db)
    return live, rich


def contexts(schema, forms, rich):
    registry = dict(searchPath=["public"], definitions=[])
    closed = dict(schema, routineRegistry=registry)
    yield "tables", schema, forms
    yield "closed", closed, forms
    yield "rich", dict(schema, relationAlterState=rich), {k: forms[k] for k in RICH}
    probes = {k: forms[k] for k in (24, 457, "high")}
    yield "malformed", dict(closed, relationAlterState={"unknown": True}), probes
    yield "namespace", dict(schema, tableNamespace=namespace(list(base_tables(schema)), "pg_temp_3")), probes
    yield "nonempty", dict(schema, routineRegistry=dict(registry, definitions=[
        "CREATE FUNCTION public.unrelated(integer) RETURNS integer LANGUAGE SQL AS $$SELECT $1$$"])), probes
    yield "path", dict(schema, routineRegistry=dict(registry, searchPath=["other"])), probes
    yield "registry", dict(schema, routineRegistry=dict(registry, unknown=True)), probes
    yield "extra", dict(closed, unknown=True), probes
    for level in ("table", "column"):
        obj = deepcopy(closed)
        for table in obj["tables"]:
            (table if level == "table" else table["columns"][0])["unknown"] = True
        yield level, obj, probes


def verify(doc, key, live, rich=False):
    state = live[1][1][key]["state"]
    require(doc["profile"] == (FULL_PROFILE if rich else PROFILE), (key, doc))
    if state != "00000":
        require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + state
                and doc["evidence"] == "none" and "outputColumns" not in doc
                and "outputRelationAlterState" not in doc, ("SQLSTATE", key, doc))
    else:
        require(doc["status"] == "valid" and doc["evidence"] == "declarative-derivation"
                and doc["typePrecision"] == "exact" and doc["externalConditions"]
                and doc["outputColumns"] == doc["outputCollations"] == [], ("accepted", key, doc))
    if rich:
        if state == "00000":
            relations = doc["outputRelationAlterState"]["relations"]
            require({r["id"]["name"]: dict(r["options"]) for r in relations} == live[1][1][key]["after"],
                    ("full relation transition", key, relations))
        return
    require({"outputCatalog", "outputRelationAlterState", "catalogUnchanged", "staticContract"}.isdisjoint(doc),
            ("unexpected catalog assertion", key, doc))
    name = "tenk2" if key in (454, 457, 458, 465) else "tenk1"
    option = dict(name=name, schema="public", key="parallel_workers", value=VALUES[key], reset=VALUES[key] is None)
    require(doc["relationOption"] == option, ("option", key, doc))
    for before, results in live:
        predicted = deepcopy(before)
        edit = doc["relationOption"]
        if state == "00000":
            if edit["reset"]:
                predicted[edit["name"]].pop(edit["key"], None)
            else:
                predicted[edit["name"]][edit["key"]] = edit["value"]
        require(predicted == results[key]["after"], (key, predicted, results[key]))


def replay(binary, path, schema, forms, live, rich, prior=False):
    reports, held, changes, groups = [], [], [], {}
    for mode, obj, batch in contexts(schema, forms, rich):
        path.write_text(json.dumps(obj))
        counts = groups[mode] = Counter()
        for key, pair in inspect(binary, path, batch):
            doc = pair[0]
            counts[doc["status"]] += 1
            reports.append([mode, key, pair])
            if mode in ("tables", "closed") and key in VALUES:
                changes.append([mode, key])
                if prior:
                    require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "relation_alter.catalog",
                            ("prior decision", key, doc))
                else:
                    verify(doc, key, live)
            else:
                held.append(reports[-1])
                if mode == "rich":
                    verify(doc, key, live, rich=True)
    require(len(changes) == 22 and len(held) == 41 and fingerprint(held) == RETAINED,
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
    forms = fixtures(args.binary, path)
    require(fingerprint(list(forms.items())) == FORMS, "changed statement, canonical form or AST")
    live, rich = postgres(args.local_bin, schema, forms)
    require(fingerprint([[b, list(r.items())] for b, r in live]) == NATIVE, "changed PostgreSQL options or errors")
    if args.prior_binary:
        original = digest(args.prior_binary)
        before, prior = replay(args.prior_binary, path, schema, forms, live, rich, prior=True)
        require(digest(args.prior_binary) == original, "changed prior binary")
    after, result = replay(args.binary, path, schema, forms, live, rich)
    if args.prior_binary:
        diff = [[mode, key] for (mode, key, a), (_, _, b) in zip(before, after, strict=True) if a != b]
        require(diff == result["changed"], ("unexpected change", diff))
        result.update(priorBinarySha256=original, priorCounts=prior["counts"])
    require(binary == digest(args.binary) and pg == digest(args.local_bin / "postgres"), "changed executable")
    result.update(binarySha256=binary, postgresSha256=pg, serverVersion=160015, postgresCommit=COMMIT,
                  regressionIndices=SITES, sourcesSha256=SOURCES, formsSha256=FORMS, driverSha256=digest(Path(__file__)),
                  priorSha256=PRIOR, retainedSha256=RETAINED, nativeSha256=NATIVE,
                  nativeChecks=4*len(forms), fixtureTypedChecks=len(forms),
                  nativeStates=Counter(v["state"] for _, batch in live for v in batch.values()))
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
    print("Supplied parallel workers", result["contexts"], result["counts"], len(result["changed"]), "resolved")


if __name__ == "__main__":
    main()
