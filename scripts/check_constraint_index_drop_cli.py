#!/usr/bin/env python3
"""Check direct removal of a UNIQUE constraint's index on PostgreSQL 16.15."""
import argparse
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

import check_constraint_rename_cli as rename
from check_alter_int4_check_cli import TABLE, negative, snapshot
from check_alter_unique_cli import KEY, catalog, compare, observations
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import INPUT, INPUT_SHA
from check_supplied_table_as_cli import inspect


PROFILE = "sqlean-pg16-object-drop-catalog-v0.1"
FORMS = "e909c74d6bb8977457093a704a4041ac732b9def479f00595c273c0fe9201f44"
NATIVE = "3f88c2b0e8cb5267db41d51240629b1f6355b0a2ea51926215855fdc0b7f5d87"
PRIOR = "624b948c5a4df41a380569743fed0287eaf8f1838d53b59f392fdc47e767dff3"
RETAINED = "0dba6ab8cac74f9508e37494e8b7b16f175b70d5047271933a95b6c74ab1a5a7"
# Each probe consumes the actual output of the specified ALTER statement.
PARENTS = dict(probe_old="add_key", probe_new="key", guarded_drop="add_index", cascade="add_index",
               qualified="add_index", guarded_cascade="add_index", nulls_equal="add_nnd")


def fixtures(binary, path, tables):
    path.write_text(json.dumps(tables))
    forms = rename.fixtures(binary, path)
    require(fingerprint(forms) == rename.FORMS, "changed upstream SQL, canonical spelling or AST")
    drop = forms["probe_old"][0]
    guarded = drop.replace("INDEX ", "INDEX IF EXISTS ")
    qualified = drop.replace(KEY, "public." + KEY)
    extra = dict(guarded_drop=guarded, cascade=drop.replace(";", " CASCADE;"), qualified=qualified,
                 guarded_cascade=guarded.replace(";", " CASCADE;"),
                 add_nnd=forms["add_key"][0].replace("UNIQUE", "UNIQUE NULLS NOT DISTINCT"),
                 nulls_equal=qualified.replace(";", " RESTRICT;"),
                 concurrent=drop.replace("INDEX ", "INDEX CONCURRENTLY "),
                 multiple=drop.replace(";", ", " + KEY + "_foo;"),
                 other_kind=drop.replace("INDEX ", "SEQUENCE "), wrong_object=drop.replace(KEY, "onek"),
                 other_schema=drop.replace(KEY, "front." + KEY))
    docs = typed(binary, path, list(extra.values()))
    forms.update({k: [s, d["canonical"], d["ast"]] for (k, s), d in zip(extra.items(), docs, strict=True)})
    require(fingerprint(forms) == FORMS, ("changed DROP forms", fingerprint(forms)))
    return forms


def variants(db, base, forms, spelling):
    cases = {}
    for add in ("add_index", "add_nnd"):
        with db.transaction(force_rollback=True):
            witness = add == "add_nnd"
            if witness:
                db.execute(f"INSERT INTO {TABLE['name']}(unique1) VALUES (NULL),(1)")
            before, _ = catalog(db, base, witness)
            db.execute(forms[add][spelling])
            linked, ids = catalog(db, base, witness)
            link, = linked["relationships"]["uniqueIndexes"]
            require(ids and link["nullsNotDistinct"] == witness, ("wrong NULL policy", add))
            cases[add] = add, before, dict(state="00000", after=linked)
            original = rename.addresses(db)
            for label, parent in PARENTS.items():
                if parent != add:
                    continue
                try:
                    with db.transaction():
                        db.execute(forms[label][spelling])
                    code = "00000"
                except psycopg.Error as error:
                    code = error.sqlstate
                require(code == "2BP01" and catalog(db, base, witness) == (linked, ids)
                        and rename.addresses(db) == original, ("unexpected DROP result", label, code))
                cases[label] = label, linked, dict(state=code)
    return cases


def postgres(bins, tables, forms):
    upstream = rename.postgres(bins, tables, forms)
    require(fingerprint(observations(upstream)) == rename.NATIVE, "changed upstream transitions")
    with local_cluster(bins) as db:
        db.execute(rename.OPTIONS)
        table, = [t for t in tables["tables"] if t["name"] == TABLE["name"]]
        fields = ", ".join(c["name"] + " " + c["type"] for c in table["columns"])
        db.execute(f"CREATE TABLE public.onek ({fields})")
        base = snapshot(db, False)
        a, b = [variants(db, base, forms, i) for i in (0, 1)]
        require(a == b and a["add_index"] == upstream["add_index"] and base == snapshot(db, False),
                "changed canonical spelling, initial state or rollback")
    live = {k: upstream[k] for k in ("add_key", "probe_old", "key", "probe_new", "drop_key")}
    live.update(a)
    require(fingerprint(observations(live)) == NATIVE, ("changed native cases", fingerprint(observations(live))))
    return live, 2 * (len(upstream) + len(a))


def missing_inventory():
    # A complete DROP ledger explicitly excludes the key. It takes precedence
    # over the conflicting ALTER projection, even though that shows the index.
    role = dict(name="sqlean_test", superuser=True, inherited=True, settable=True,
                createDatabaseObjects=True, createSchemas=["public"], useWrappers=[])
    owners = dict(database="postgres", actor=role["name"], sessionUser=role["name"], roles=[role],
                  searchPath=["pg_catalog", "public"], usableSchemas=["pg_catalog", "public"], objects=[])
    names = dict(owners=owners, relations=[], members=[], signatures=[])
    graph = dict(names=names, columns=[], additional=[], dependencies=[], closed=[], pinned=[], temporarySchema=None)
    return dict(graph=graph, closedNames=[["pg_class", KEY]])


def controls(outputs):
    ready = dict(tables=[], relationAlterState=outputs["add_key"])
    for label in ("missing_link", "wrong_slot", "environment", "superuser", "open_name", "temp_path",
                  "unknown_field", "other_schema", "shadowed"):
        schema = deepcopy(ready)
        state = schema["relationAlterState"]
        links = state["relationships"]
        if label == "missing_link":
            del links["uniqueIndexes"]
        elif label == "wrong_slot":
            links["uniqueIndexes"][0]["attnum"] += 1
        elif label == "environment":
            del links["environment"]
        elif label == "superuser":
            state["superuser"] = False
        elif label == "open_name":
            state["closedNames"].remove(KEY)
        elif label == "unknown_field":
            links["uniqueIndexes"][0]["unmodeled"] = True
        else:
            namespace = "pg_temp" if label == "temp_path" else "front"
            for field in ("schemas", "usableSchemas", "searchPath"):
                state[field].insert(0, namespace)
            if label == "shadowed":
                # The first hit has the same unqualified name as the index.
                heap = state["relations"][0]
                state["relations"].append(dict(heap, id=dict(schema=namespace, name=KEY), constraints=[]))
        yield label, "other_schema" if label == "other_schema" else "probe_old", schema, None
    for label in ("multiple", "concurrent", "wrong_object", "other_kind"):
        yield label, label, ready, None
    yield "renamed_away", "probe_old", dict(tables=[], relationAlterState=outputs["key"]), None
    yield "removed", "probe_new", dict(tables=[], relationAlterState=outputs["drop_key"]), None
    yield "mixed", "probe_old", dict(ready, rawModeVariables=["v"]), None
    yield "extra_key", "probe_old", dict(ready, unregistered=True), None
    yield "explicit", "probe_old", dict(ready, objectDropState=missing_inventory()), "postgresql.42704"
    yield "malformed_explicit", "probe_old", dict(ready, objectDropState={}), "object_drop.catalog"


def replay(binary, path, forms, live, *, prior=False):
    outputs, reports, transitions = {}, {}, {}

    def check(key, schema, profile=PROFILE):
        path.write_text(json.dumps(schema))
        [(_, pair)] = inspect(binary, path, {key: forms[key]})
        require(pair[0]["profile"] == profile, (key, pair))
        return pair

    for key in ("add_key", "key", "drop_key", "add_index", "add_nnd"):
        _, before, result = live[key]
        predecessor = {"key": "add_key", "drop_key": "key"}.get(key)
        state = outputs[predecessor] if predecessor else before
        require(state == before, ("unexpected ALTER input", key))
        pair = check(key, dict(tables=[], relationAlterState=state), rename.RENAME if key == "key" else rename.ALTER)
        compare(pair[0], key, result)
        outputs[key] = pair[0]["outputRelationAlterState"]
        transitions[key] = pair

    for key, parent in PARENTS.items():
        state = outputs[parent]
        _, before, result = live[key]
        require(state == before and result == {"state": "2BP01"}, ("unexpected DROP input or SQLSTATE", key))
        pair = check(key, dict(tables=[], relationAlterState=state))
        doc = pair[0]
        if prior:
            negative(doc, key, "unsupported", "object_drop.catalog")
        else:
            negative(doc, key, "invalid", "postgresql." + result["state"])
            require(doc["refutation"] == "constraint-owned-index" and doc["externalConditions"]
                    and not {"outputObjectDropState", "removedAddresses", "resolvedObjectAddresses",
                             "objectEffect", "skipped", "catalogUnchanged", "staticContract"}.intersection(doc),
                    (key, doc))
        reports[key] = pair

    retained = {}
    for label, key, schema, code in controls(outputs):
        pair = check(key, schema)
        negative(pair[0], label, "invalid" if code else "unsupported", code or "object_drop.catalog")
        retained[label] = pair
    require(fingerprint(retained) == RETAINED, ("changed controls", fingerprint(retained)))
    # Reconstruct only the prior lookup requests. The unlinked inventory
    # retains both original reports with the same single-target obligation.
    previous = deepcopy(reports)
    if not prior:
        for key in PARENTS:
            cmd = forms[key][2]["objectRemoval"]["command"]
            previous[key] = deepcopy(retained["missing_link"])
            for doc in previous[key]:
                doc["staticContract"].update(ifExists=cmd["ifExists"], cascade=cmd["cascade"])
    require(fingerprint(previous) == PRIOR, ("changed prior DROP inventory", fingerprint(previous)))
    return {**transitions, **reports, **retained}


def run(args, path):
    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    require(digest(INPUT) == INPUT_SHA, "changed regression tables")
    tables = json.loads(INPUT.read_bytes())["schema"]
    forms = fixtures(args.binary, path, tables)
    live, attempts = postgres(args.local_bin, tables, forms)
    original = None
    if args.prior_binary:
        original = digest(args.prior_binary)
        before = replay(args.prior_binary, path, forms, live, prior=True)
        require(original == digest(args.prior_binary), "changed prior binary")
    reports = replay(args.binary, path, forms, live)
    if args.prior_binary:
        require(reports.keys() == before.keys() and {k for k in reports if before[k] != reports[k]} == PARENTS.keys(),
                "unexpected changes from prior binary")
    require(binary == digest(args.binary) and pg == digest(args.local_bin / "postgres"), "changed executable")
    return dict(binarySha256=binary, priorBinarySha256=original, driverSha256=digest(Path(__file__)),
                postgresSha256=pg, postgresCommit=COMMIT, serverVersion=160015,
                upstreamSourcesSha256=rename.SOURCES, upstreamFormsSha256=rename.FORMS,
                upstreamNativeSha256=rename.NATIVE, sites=rename.SITES, nativeChecks=attempts,
                formsSha256=FORMS, nativeSha256=NATIVE, priorSha256=PRIOR, retainedSha256=RETAINED,
                reportsSha256=fingerprint(reports), changed=list(PARENTS), predecessors=PARENTS,
                contexts=len(reports), typedChecks=2*len(reports), directAssuranceChecks=4*len(reports),
                counts=Counter(pair[0]["status"] for pair in reports.values()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as root:
        report = run(args, Path(root) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["contexts"], "constraint index drop contexts,", len(report["changed"]), "ownership refutations")


if __name__ == "__main__":
    main()
