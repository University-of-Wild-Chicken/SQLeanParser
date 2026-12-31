#!/usr/bin/env python3
"""Check PG16 CHECK and UNIQUE renames between ADD and DROP on the same heap."""
import argparse
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_alter_int4_check_cli import condition, negative, snapshot
from check_alter_unique_cli import KEY, catalog, compare, observations
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_polymorphic_search_path_cli import statements
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import INPUT, INPUT_SHA
from check_relation_alterations_cli import PROFILE as ALTER
from check_relation_production_pairs_cli import OPTIONS
from check_rename_cli import PROFILE as RENAME
from check_supplied_table_as_cli import inspect
from check_vendored_postgresql_cli import MANIFEST


SITES = {"add_index": 283, "index": 284, "drop_index_key": 285,
         "add_check": 288, "check": 289, "drop_check": 290,
         "add_key": 293, "probe_old": 294, "key": 295, "probe_new": 296, "drop_key": 297}
SOURCES = "8ad40592bb229c55bf4f4bd5e637584b35908f7bd13913c2ea98374f8cb52aa5"
FORMS = "4f96419f14d7621611315925be2799cd0812c351928123aa64ceab376ee1d322"
NATIVE = "625fa88844feafed541471943ff8110506838a3a3b5e76a159e086e67e00b74a"
PRIOR = "9bcb4ef549fecf1d16c39f2934056e83abdb510ca264fe1de8204ac1b2ccf9b6"
RETAINED = "060c43f4e4fcba3021140980847f15d411b197683ba8881743a6ef55d9e2f6ce"
CHAINS = {"index": ("add_index", "index", "drop_index_key"),
          "check": ("add_check", "check", "drop_check"),
          "key": ("add_key", "key", "drop_key")}


def fixtures(binary, path):
    require(json.loads(MANIFEST.read_text())["sources"]["postgres"]["commit"] == COMMIT, "source commit")
    src = dict(statements("src/test/regress/sql/alter_table.sql"))
    require(fingerprint({n: src[n] for n in SITES.values()}) == SOURCES, "changed constraint rename source")
    sql = {label: src[line] for label, line in SITES.items()}
    for key in ("index", "key"):
        sql[key + "_taken"] = sql[key].replace(KEY + "_foo", "onek")
    sql.update(qualified_index=sql["index"].replace("INDEX ", "INDEX public."),
               qualified_key=sql["key"].replace("TABLE ", "TABLE public."),
               guarded=sql["key"].replace("TABLE ", "TABLE IF EXISTS "),
               guarded_index=sql["index"].replace("INDEX ", "INDEX IF EXISTS "),
               absent_table=sql["key"].replace("TABLE onek ", f"TABLE IF EXISTS {KEY} "),
               check_table_name=sql["check"].replace("onek_check_constraint_foo", "onek"))
    rows = typed(binary, path, list(sql.values()))
    return {k: [s, row["canonical"], row["ast"]] for (k, s), row in zip(sql.items(), rows, strict=True)}


def addresses(db):
    # Check identity independently of the name-based relation projection.
    # conbin also detects any change to an existing CHECK's bound expression.
    return db.execute("""
        SELECT conrelid, oid, conindid, conbin::text, convalidated FROM pg_constraint
        WHERE conrelid='public.onek'::regclass ORDER BY oid
    """).fetchall()


def series(db, base, sql):
    cases = {}

    def run(label, stmt, expected="00000", witness=False):
        before, ids = catalog(db, base, witness)
        original = addresses(db)
        try:
            with db.transaction():
                db.execute(sql[stmt])
            code = "00000"
        except psycopg.Error as error:
            code = error.sqlstate
        after, new_ids = catalog(db, base, witness)
        require(code == expected, (label, stmt, expected, code))
        result = dict(state=code)
        if code != "00000":
            require(before == after and addresses(db) == original and ids == new_ids, ("partial write", label))
        else:
            result["after"] = after
            if stmt == "add_check":
                result["condition"] = condition(db, label)
            if label.startswith("skip_"):
                require(before == after and original == addresses(db), ("guarded write", label))
            elif not stmt.startswith(("add_", "drop_")):
                require(before != after and original and original == addresses(db) and ids == new_ids,
                        ("rename changed a catalog address or CHECK expression", label))
                if stmt not in ("check", "check_table_name"):
                    require(ids is not None, ("missing linked index", label))
        cases[label] = (stmt, before, result)

    for route, (add, rename, drop) in CHAINS.items():
        with db.transaction(force_rollback=True):
            if route == "key":
                db.execute("ALTER TABLE onek RENAME TO source; CREATE TABLE onek (pad int, LIKE source); "
                           "ALTER TABLE onek DROP COLUMN pad")
            witness = route != "index"
            if witness:
                db.execute("INSERT INTO onek(unique1) VALUES (0),(NULL),(2),(NULL)")
            run(add, add, witness=witness)
            if route == "key":
                # The upstream DROP INDEX probes fail before and after the
                # rename. They are native dependency checks only.
                run("probe_old", "probe_old", "2BP01", witness)
            run(rename, rename, witness=witness)
            if route == "key":
                run("probe_new", "probe_new", "2BP01", witness)
            run(drop, drop, witness=witness)
            require(cases[drop][2]["after"] == cases[add][1], ("DROP failed to restore projection", route))

    run("skip_index", "guarded_index")
    run("skip_heap", "absent_table")
    for stmt, code in [("index", "42P01"), ("check", "42704"), ("key_taken", "42704"), ("guarded", "42704")]:
        run("missing_" + stmt, stmt, code)
    for route in ("index", "key", "check"):
        with db.transaction(force_rollback=True):
            db.execute(sql[CHAINS[route][0]])
            if route == "check":
                with db.transaction(force_rollback=True):
                    run("check_table_name", "check_table_name")
                name = "onek_check_constraint_foo"
            else:
                with db.transaction(force_rollback=True):
                    run("qualified_" + route, "qualified_" + route)
                with db.transaction(force_rollback=True):
                    run("guarded_" + route, "guarded_index" if route == "index" else "guarded")
                run("occupied_" + route, route + "_taken", "42P07")
                name = KEY + "_foo"
            db.execute(f"ALTER TABLE onek ADD CONSTRAINT {name} CHECK (unique2 > 0)")
            run("duplicate_" + route, route, "42710")

    with db.transaction(force_rollback=True):
        db.execute("INSERT INTO onek(unique1) VALUES (-1)")
        db.execute(sql["add_check"].replace(";", " NOT VALID;"))
        run("unvalidated", "check", witness=True)
        require(not condition(db, "unvalidated")["validated"], "rename validated the CHECK")
    with db.transaction(force_rollback=True):
        db.execute("INSERT INTO onek(unique1) VALUES (NULL),(1)")
        db.execute(sql["add_key"].replace("UNIQUE", "UNIQUE NULLS NOT DISTINCT"))
        db.execute(sql["add_check"])
        run("null_policy", "key", witness=True)
        link, = cases["null_policy"][2]["after"]["relationships"]["uniqueIndexes"]
        require(link["nullsNotDistinct"], "NULL policy lost")
    return cases


def postgres(bins, tables, forms):
    with local_cluster(bins) as db:
        db.execute("SET search_path=public")
        db.execute(OPTIONS)
        table, = [t for t in tables["tables"] if t["name"] == "onek"]
        fields = ", ".join(c["name"] + " " + c["type"] for c in table["columns"])
        db.execute(f"CREATE TABLE public.onek ({fields})")
        base = snapshot(db, False)
        a, b = [series(db, base, {k: v[i] for k, v in forms.items()}) for i in (0, 1)]
        require(a == b, "canonical spelling changed PostgreSQL transitions")
        require(a["key"][2]["after"]["relationships"]["uniqueIndexes"][0]["attnum"] == 2, "dropped slot")
        require(base == snapshot(db, False), "rollback failed to restore original heap")
        return a


def controls(tables, live):
    # Explicit renameState takes precedence over a detailed heap snapshot.
    role = dict(name="sqlean_test", superuser=True, inherited=True, settable=True,
                createDatabaseObjects=True, createSchemas=["public"], useWrappers=[])
    owners = dict(database="postgres", actor=role["name"], sessionUser=role["name"], roles=[role],
                  searchPath=["pg_catalog", "public"], usableSchemas=["pg_catalog", "public"], objects=[])
    empty = dict(owners=owners, relations=[], members=[], signatures=[])
    ready = dict(tables=[], relationAlterState=live["key"][1])
    yield "explicit", "key", dict(ready, renameState=empty), "postgresql.42P01"
    yield "malformed_explicit", "key", dict(ready, renameState={}), "rename.catalog"
    yield "multiple", "key", dict(ready, tables=tables["tables"]), None
    unclosed = deepcopy(ready)
    unclosed["relationAlterState"]["closedNames"].remove(KEY + "_foo")
    yield "guarded_open_destination", "guarded", unclosed, None
    for stmt in CHAINS:
        code = "rename.missing_relation" if stmt == "index" else None
        yield "compact_" + stmt, stmt, tables, code
        closed = dict(tables, routineRegistry=dict(searchPath=["public"], definitions=[]))
        yield "closed_" + stmt, stmt, closed, None
        fields = ["environment", "tables", "superuser", "children", "unknown"]
        if stmt != "check":
            fields.extend(["uniqueIndexes", "closure", "attnum"])
        for field in fields:
            state = deepcopy(live[stmt][1])
            links = state["relationships"]
            if field in ("environment", "uniqueIndexes"):
                del links[field]
            elif field == "tables":
                links["tables"] = []
            elif field == "superuser":
                state["superuser"] = False
            elif field == "children":
                state["relations"][0]["hasChildren"] = True
            elif field == "unknown":
                state["unmodeled"] = True
            elif field == "closure":
                state["closedNames"].remove(KEY + "_foo")
            else:
                links["uniqueIndexes"][0]["attnum"] += 1
            yield stmt + "_" + field, stmt, dict(tables=[], relationAlterState=state), None


def replay(binary, path, tables, forms, live, *, prior=False):
    reports, held, changes, groups, outputs = {}, {}, [], {}, {}
    feed = {dest: src for add, rename, drop in CHAINS.values() for src, dest in [(add, rename), (rename, drop)]}

    def check(label, stmt, schema, group, profile):
        path.write_text(json.dumps(schema))
        [(_, pair)] = inspect(binary, path, {stmt: forms[stmt]})
        doc = pair[0]
        require(doc["profile"] == profile and "outputRenameCatalog" not in doc, (label, stmt, doc))
        reports[label] = [stmt, pair]
        groups.setdefault(group, Counter())[doc["status"]] += 1
        return doc

    for label, (stmt, before, result) in live.items():
        if stmt.startswith("probe_"):
            continue
        rename = not stmt.startswith(("add_", "drop_"))
        if not prior and label in feed:
            # Serialize the preceding parser output verbatim, including the
            # renamed key, complete row values and physical attribute numbers.
            state = outputs[feed[label]]
            require(state == before, ("chain diverged from native input", label))
        else:
            state = before
        group = "alter" if not rename else "upstream" if label in CHAINS else "renameControls"
        doc = check(label, stmt, dict(tables=[], relationAlterState=state), group, RENAME if rename else ALTER)
        if rename:
            changes.append(label)
        else:
            held[label] = reports[label]
        if prior and rename:
            negative(doc, label, "unsupported", "rename.catalog")
        else:
            if label.startswith("skip_"):
                require(doc.get("catalogUnchanged") is True, ("expected skipped rename", label, doc))
                compare({k: v for k, v in doc.items() if k != "catalogUnchanged"}, label, result)
            else:
                compare(doc, label, result)
            if doc["status"] == "valid":
                outputs[label] = doc["outputRelationAlterState"]
    for label, stmt, schema, code in controls(tables, live):
        group = "compact" if label.startswith(("compact_", "closed_")) else "precedence" if code else "deferred"
        doc = check(label, stmt, schema, group, RENAME)
        negative(doc, label, "invalid" if code else "unsupported", code or "rename.catalog")
        held[label] = reports[label]
    require(fingerprint(held) == RETAINED, ("changed controls", fingerprint(held), fingerprint(reports)))
    if prior:
        require(fingerprint(reports) == PRIOR, ("changed baseline", fingerprint(reports)))
    return reports, dict(contexts=len(reports), counts=sum(groups.values(), Counter()), cohorts=groups,
                         changed=changes, retained=len(held), reportsSha256=fingerprint(reports),
                         typedChecks=len(reports)*2, directAssuranceChecks=len(reports)*4)


def run(args, path):
    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    require(digest(INPUT) == INPUT_SHA, "changed regression tables")
    tables = json.loads(INPUT.read_bytes())["schema"]
    path.write_text(json.dumps(tables))
    forms = fixtures(args.binary, path)
    require(fingerprint(forms) == FORMS, ("changed typed forms", fingerprint(forms)))
    live = postgres(args.local_bin, tables, forms)
    native = fingerprint(observations(live))
    require(native == NATIVE, ("changed native transitions", native))
    if args.prior_binary:
        original = digest(args.prior_binary)
        before, prior = replay(args.prior_binary, path, tables, forms, live, prior=True)
        require(original == digest(args.prior_binary), "changed prior binary")
    after, result = replay(args.binary, path, tables, forms, live)
    if args.prior_binary:
        diff = [label for label in after if before[label] != after[label]]
        require(diff == result["changed"], ("unexpected changes", diff))
        result.update(priorBinarySha256=original, priorCounts=prior["counts"], priorCohorts=prior["cohorts"])
    require(binary == digest(args.binary) and pg == digest(args.local_bin / "postgres"), "changed executable")
    result.update(binarySha256=binary, postgresSha256=pg, postgresCommit=COMMIT, serverVersion=160015,
                  driverSha256=digest(Path(__file__)), regressionSites=SITES, sourcesSha256=SOURCES, formsSha256=FORMS,
                  nativeSha256=NATIVE, priorSha256=PRIOR, retainedSha256=RETAINED, fixtureTypedChecks=len(forms),
                  chains=CHAINS, nativeChecks=len(live)*2, nativeOnlyProbes=["probe_old", "probe_new"],
                  nativeStates=Counter(v["state"] for _, _, v in live.values()))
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
    print("Constraint renames", result["contexts"], result["cohorts"])


if __name__ == "__main__":
    main()
