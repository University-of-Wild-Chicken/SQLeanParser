#!/usr/bin/env python3
"""Replay PostgreSQL 16.15 UNIQUE constraints and their dependent B-tree indexes."""
import argparse
from collections import Counter
from copy import deepcopy
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_alter_int4_check_cli import TABLE, condition, negative, snapshot
from check_alter_productions_cli import NAMES_SQL, PROJECTION, TYPE_SQL
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_polymorphic_search_path_cli import statements
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import INPUT, INPUT_SHA
from check_relation_alterations_cli import PROFILE
from check_relation_production_pairs_cli import OPTIONS
from check_supplied_table_as_cli import inspect
from check_vendored_postgresql_cli import MANIFEST


SITES = {"30": 283, "rename_index": 284, "31": 285, "32": 288, "rename_check": 289, "34": 290}
SOURCES = "c80eda55d0cd4217b12d7e4bc6b03994ea7350463a999d9cf95addb2022db91c"
FORMS = "571cbb1cab9e4f6232dd51d9abc767dd94221fb2a9f7d31b8239688847812d85"
NATIVE = "8143bca8449059ecb03db60e01fa71b96e25cc53b0a64e4519da69553521cfcb"
PRIOR = "ad45cb7163f48feeb42fce540c777be5604f47541a46dfe6914238a02c31a2b1"
RETAINED = "97a91b7fab52052b3e525ccf1822cf53d540d788ad07671de201c5a00184c852"
KEY = "onek_unique1_constraint"
NAMES = ["onek", KEY, KEY + "_foo"]
PROJECT = PROJECTION.replace(NAMES_SQL, str(tuple(NAMES))).replace(TYPE_SQL, "('onek')")


def fixtures(binary, path):
    require(json.loads(MANIFEST.read_text())["sources"]["postgres"]["commit"] == COMMIT, "source commit")
    src = dict(statements("src/test/regress/sql/alter_table.sql"))
    require(fingerprint({n: src[n] for n in SITES.values()}) == SOURCES, "changed onek statements")
    queries = {key: src[n] for key, n in SITES.items()}
    add = queries["30"]
    queries.update(distinct=add.replace("UNIQUE", "UNIQUE NULLS DISTINCT"),
                   together=add.replace("UNIQUE", "UNIQUE NULLS NOT DISTINCT"),
                   absent=add.replace("(unique1)", "(absent_column)"),
                   drop=queries["31"].replace("_foo", ""), cascade=queries["31"].replace(";", " CASCADE;"),
                   multikey=add.replace("(unique1)", "(unique1,unique2)"),
                   deferred=add.replace(";", " DEFERRABLE;"))
    docs = typed(binary, path, list(queries.values()))
    return {k: [sql, r["canonical"], r["ast"]] for (k, sql), r in zip(queries.items(), docs, strict=True)}


def unique_link(db):
    # Join using OIDs, never equal names alone. The index is internally
    # dependent on its constraint. The constraint depends on the heap column.
    rows = db.execute("""
        SELECT k.oid, k.conindid, k.conname, ns.nspname, idx.relname, a.attname, a.attnum,
               i.indnullsnotdistinct, am.oid, am.amname, opc.oid, opc.opcname, opc.opcfamily,
               EXISTS (SELECT FROM pg_depend d JOIN pg_constraint fk ON fk.oid=d.objid
                  WHERE d.classid='pg_constraint'::regclass AND d.refclassid='pg_class'::regclass
                    AND d.refobjid=k.conindid AND d.deptype='n' AND fk.contype='f'
                    AND fk.confrelid=k.conrelid AND fk.conindid=k.conindid)
        FROM pg_constraint k JOIN pg_index i ON i.indexrelid=k.conindid AND i.indrelid=k.conrelid
          JOIN pg_class idx ON idx.oid=i.indexrelid JOIN pg_namespace ns ON ns.oid=idx.relnamespace
          JOIN pg_am am ON am.oid=idx.relam JOIN pg_opclass opc ON opc.oid=i.indclass[0]
          JOIN pg_attribute a ON a.attrelid=k.conrelid AND k.conkey=ARRAY[a.attnum] AND i.indkey[0]=a.attnum
          JOIN pg_depend ic ON ic.classid='pg_class'::regclass AND ic.objid=k.conindid
            AND ic.refclassid='pg_constraint'::regclass AND ic.refobjid=k.oid AND ic.deptype='i'
          JOIN pg_depend ca ON ca.classid='pg_constraint'::regclass AND ca.objid=k.oid
            AND ca.refclassid='pg_class'::regclass AND ca.refobjid=k.conrelid
            AND ca.refobjsubid=a.attnum AND ca.deptype='a'
        WHERE k.conrelid='public.onek'::regclass AND k.contype='u' AND k.convalidated AND k.conislocal
          AND NOT k.condeferrable AND NOT k.condeferred AND k.connoinherit AND a.atttypid=23
          AND NOT a.attisdropped AND i.indnatts=1 AND i.indnkeyatts=1 AND i.indisunique
          AND i.indisvalid AND i.indisready AND i.indislive AND i.indimmediate AND NOT i.indisprimary
          AND i.indoption[0]=0 AND i.indcollation[0]=0 AND i.indpred IS NULL AND i.indexprs IS NULL
          AND opc.opcdefault AND opc.opcintype=23 AND opc.opcmethod=am.oid
    """).fetchall()
    [(oid, index_oid, name, schema, index, column, attnum, nnd, am, method, cls, opname, family, ref)] = rows
    require(name == index and oid != index_oid and (am, method, cls, opname, family)
            == (403, "btree", 1978, "int4_ops", 1976), ("index signature", rows))
    link = dict(table=TABLE, constraintName=name, index=dict(schema=schema, name=index), column=column,
                attnum=attnum, nullsNotDistinct=nnd, referenced=ref)
    return (oid, index_oid), link


def catalog(db, base, witness):
    rels, tables, indexes, types = db.execute(PROJECT).fetchone()[0]
    require(len(tables) == len(types) == 1 and len(rels) == 1 + len(indexes) and rels[0]["id"] == TABLE,
            "incomplete projection")
    state = deepcopy(base)
    state.update(relations=rels, closedNames=NAMES)
    links = state["relationships"]
    links.update(tables=tables, types=types, indexes=indexes)
    values = [v for v, in db.execute("SELECT unique1 FROM public.onek ORDER BY ctid")]
    for rel in rels:
        # All indexes in these fixtures cover every row, including NULLs.
        rel["empty"] = not values
    if witness:
        links["int4Values"] = [dict(table=TABLE, column="unique1", values=values)]
    ids = None
    if any(c["kind"] == "u" for c in rels[0]["constraints"]):
        ids, link = unique_link(db)
        links["uniqueIndexes"] = [link]
        require(indexes[0]["id"] == link["index"] and rels[1]["columns"][0]["ordinal"] == 1, link)
        if link["referenced"]:
            links["environment"]["independentHeaps"] = []
            rels[0]["constraints"][0]["independent"] = False
    return state, ids


def series(db, base, sql):
    cases = {}

    def run(label, key, expected="00000", witness=False):
        before, _ = catalog(db, base, witness)
        try:
            with db.transaction():
                db.execute(sql[key])
            state = "00000"
        except psycopg.Error as err:
            state = err.sqlstate
        after, ids = catalog(db, base, witness)
        require(state == expected and (state == "00000" or before == after), (label, key, state, expected))
        result = dict(state=state)
        if state == "00000":
            result["after"] = after
            if key == "32":
                result["condition"] = condition(db, label)
        cases[label] = (key, before, result)
        return ids

    with db.transaction(force_rollback=True):
        run("fresh31", "31", "42704")
        run("fresh34", "34", "42704")
        original = run("empty", "30")
        run("again", "30", "42P07")
        with db.transaction(force_rollback=True):
            run("drop", "drop")
        db.execute(sql["rename_index"])
        renamed, ids = catalog(db, base, False)
        require(ids == original and ids is not None and
                renamed["relationships"]["uniqueIndexes"][0]["constraintName"] == KEY + "_foo",
                "rename lost the index or constraint OID")
        with db.transaction(force_rollback=True):
            db.execute("CREATE TABLE referring(k integer REFERENCES public.onek(unique1))")
            run("referenced", "31", "2BP01")
            run("cascade", "cascade")
            require(not db.execute("SELECT EXISTS(SELECT FROM pg_constraint WHERE conrelid='referring'::regclass)"
                                   ).fetchone()[0], "cascade left the FK installed")
        run("renamed", "31")
        run("check", "32")
        check_oid = db.execute("SELECT oid FROM pg_constraint WHERE conrelid='onek'::regclass").fetchone()
        db.execute(sql["rename_check"])
        require(check_oid == db.execute("SELECT oid FROM pg_constraint WHERE conrelid='onek'::regclass AND "
                                       "conname='onek_check_constraint_foo'").fetchone(), "CHECK OID after rename")
        run("drop_check", "34")
    for label, key, values, state in [
        ("distinct_values", "30", [-2, 0, 1, None, None], "00000"),
        ("nulls", "distinct", [None, None], "00000"),
        ("nnd", "together", [0, None, 1], "00000"),
        ("nnd_nulls", "together", [None, None], "23505"),
        ("repeated", "30", [None, 4, 4], "23505"),
    ]:
        with db.transaction(force_rollback=True):
            db.execute("INSERT INTO onek(unique1) SELECT unnest(%s::int4[])", (values,))
            run(label, key, state, True)
            if state == "00000":
                run("drop_" + label, "drop", witness=True)
    for label, setup, state in [
        ("index", f"CREATE INDEX {KEY} ON onek(unique2)", "42P07"),
        ("index_first", f"INSERT INTO onek(unique1) VALUES(1),(1); CREATE INDEX {KEY} ON onek(unique2)", "42P07"),
        ("check_name", f"ALTER TABLE onek ADD CONSTRAINT {KEY} CHECK (unique1 >= 0)", "42710"),
        ("gap", "ALTER TABLE onek RENAME TO source; CREATE TABLE onek (pad int, LIKE source); "
                "ALTER TABLE onek DROP COLUMN pad", "00000"),
    ]:
        with db.transaction(force_rollback=True):
            db.execute(setup)
            run(label, "30", state, label == "index_first")
            if label == "gap":
                run("drop_gap", "drop")
    with db.transaction(force_rollback=True):
        run("absent", "absent", "42703")
    return cases


def key_matrix(db, base, tables, forms, binary, path):
    """Exhaust ordered columns of up to three rows over NULL, zero and both int4 bounds."""
    keys = ("30", "distinct", "together")
    sql = [forms[k][0] for k in keys]
    counts = {k: Counter() for k in keys}

    def check_column(values, nullable):
        db.execute("INSERT INTO onek(unique1) SELECT unnest(%s::int4[])", (list(values),))
        before, _ = catalog(db, base, True)
        require(before["relationships"]["int4Values"][0]["values"] == list(values)
                and before["relations"][0]["columns"][0]["notNull"] == (not nullable),
                ("matrix input", nullable, values))
        path.write_text(json.dumps(dict(tables, relationAlterState=before)))
        for key, text, row in zip(keys, sql, typed(binary, path, sql), strict=True):
            try:
                with db.transaction(force_rollback=True):
                    db.execute(text)
                    result = dict(state="00000", after=catalog(db, base, True)[0])
            except psycopg.errors.UniqueViolation:
                result = dict(state="23505")
            compare(row["static"], (key, nullable, values), result)
            counts[key][result["state"]] += 1

    bounds = (-2147483648, 0, 2147483647)
    for nullable, domain in [(True, (None, *bounds)), (False, bounds)]:
        with db.transaction(force_rollback=True):
            if not nullable:
                db.execute("ALTER TABLE onek ALTER COLUMN unique1 SET NOT NULL")
            for size in range(4):
                for values in product(domain, repeat=size):
                    with db.transaction(force_rollback=True):
                        check_column(values, nullable)
    require(counts["30"] == counts["distinct"] == {"00000": 68, "23505": 57}
            and counts["together"] == {"00000": 57, "23505": 68}, ("matrix outcomes", counts))
    return counts


def postgres(bins, tables, forms, binary, path):
    with local_cluster(bins) as db:
        db.execute("SET search_path=public")
        db.execute(OPTIONS)
        for table in tables["tables"]:
            fields = ", ".join(c["name"] + " " + c["type"] for c in table["columns"])
            db.execute(f"CREATE TABLE public.{table['name']} ({fields})")
        base = snapshot(db, False)
        a, b = [series(db, base, {k: v[i] for k, v in forms.items()}) for i in (0, 1)]
        require(a == b, "canonical SQL changed the native transition")
        matrix = key_matrix(db, base, tables, forms, binary, path)
    require(a["gap"][2]["after"]["relationships"]["uniqueIndexes"][0]["attnum"] == 2, "dropped slot")
    require(a["referenced"][1]["relationships"]["uniqueIndexes"][0]["referenced"], "missing FK dependency")
    require(a["drop"][2]["after"] == a["renamed"][2]["after"] == a["drop_check"][2]["after"] == a["empty"][1],
            "DROP did not restore the input projection")
    return a, matrix


def observations(live):
    # Exclude the host's role inventory and OIDs of newly created objects
    # from the stable digest. Compare complete live successors in replay.
    def projection(state):
        links = state["relationships"]
        return [state["relations"], links["indexes"], links.get("uniqueIndexes"), links.get("int4Values")]

    return {k: [stmt, projection(before), r["state"], projection(r["after"]) if "after" in r else None]
            for k, (stmt, before, r) in live.items()}


def contexts(tables, live):
    for mode, schema in [("tables", tables), ("closed", dict(tables, routineRegistry=dict(
            searchPath=["public"], definitions=[])))]:
        for stmt in ("30", "31", "32", "34", "distinct", "together"):
            yield mode, stmt, schema, "compact"
    for label, (stmt, before, _) in live.items():
        if label in ("fresh31", "fresh34", "check", "drop_check"):
            group = "control"
        elif label == "cascade":
            group = "cascade"
        else:
            group = "linked" if "uniqueIndexes" in before["relationships"] else "install"
        yield label, stmt, dict(tables, relationAlterState=before), group
    # Old catalogs contain neither pg_constraint.conindid nor a proof of
    # the index dependency. Equal names are insufficient to dispose of it.
    for label, source in [("closure", "empty"), ("values", "repeated"), ("environment", "empty"),
                          ("linkless", "renamed"), ("foreign", "referenced")]:
        stmt, state, _ = deepcopy(live[source])
        if label == "closure":
            state["closedNames"] = ["onek"]
        elif label == "values":
            del state["relationships"]["int4Values"]
            other = deepcopy(live["distinct_values"][1])
            del other["relationships"]["int4Values"]
            require(state == other, "value-free snapshots unexpectedly distinguish duplicates")
        elif label == "environment":
            del state["relationships"]["environment"]
        else:
            del state["relationships"]["uniqueIndexes"]
        yield label, stmt, dict(tables, relationAlterState=state), "legacy"
    for stmt in ("multikey", "deferred"):
        yield "legacy", stmt, dict(tables, relationAlterState=live["empty"][1]), "legacy"
    for label in ("index", "constraintName", "column", "attnum", "referenced", "duplicate", "cluster", "unknown"):
        state = deepcopy(live["renamed"][1])
        links = state["relationships"]
        binding, = links["uniqueIndexes"]
        if label == "index":
            binding["index"]["name"] = KEY
        elif label == "constraintName":
            binding["constraintName"] = KEY
        elif label == "column":
            binding["column"] = "unique2"
        elif label == "attnum":
            binding["attnum"] = 2
        elif label == "referenced":
            binding["referenced"] = True
        elif label == "duplicate":
            links["uniqueIndexes"].append(deepcopy(binding))
        elif label == "cluster":
            links["indexes"] = []
        else:
            binding["extra"] = True
        yield "bad_" + label, "31", dict(tables, relationAlterState=state), "malformed" if label == "unknown" else "corrupt"


def compare(doc, label, result):
    if result["state"] != "00000":
        negative(doc, label, "invalid", "postgresql." + result["state"])
        return
    keys = {"assurance", "evidence", "externalConditions", "outputCollations", "outputColumns",
            "outputRelationAlterState", "profile", "status", "typePrecision"}
    if "condition" in result:
        keys.add("checkCondition")
        require(doc["checkCondition"] == result["condition"], ("CHECK binding", label))
    require(set(doc) == keys and doc["status"] == "valid" and doc["evidence"] == "declarative-derivation" and
            doc["externalConditions"] and doc["typePrecision"] == "exact" and
            doc["outputColumns"] == doc["outputCollations"] == [], ("valid transition", label, doc))
    require(doc["outputRelationAlterState"] == result["after"],
            ("changed projection", label, doc["outputRelationAlterState"], result["after"]))


def replay(binary, path, tables, forms, live, prior=False):
    reports, held, changes, groups, outputs = [], [], [], {}, {}
    # DROP consumes the actual JSON emitted by ADD. This also checks that
    # the nullable key values survive creation and removal of the index.
    feed = {"again": "empty", "drop": "empty", "drop_gap": "gap", "drop_distinct_values": "distinct_values",
            "drop_nulls": "nulls", "drop_nnd": "nnd"}
    for label, stmt, schema, group in contexts(tables, live):
        if not prior and label in feed:
            state = outputs[feed[label]]
            require(schema["relationAlterState"] == state, ("ADD catalog did not round trip", label))
            schema = dict(schema, relationAlterState=state)
        path.write_text(json.dumps(schema))
        [(_, pair)] = inspect(binary, path, {stmt: forms[stmt]})
        doc = pair[0]
        require(doc["profile"] == PROFILE, (label, stmt, doc))
        reports.append([label, stmt, pair])
        groups.setdefault(group, Counter())[doc["status"]] += 1
        if group == "compact":
            negative(doc, label, "unsupported", "relation_alter.catalog")
        elif group == "legacy" or (prior and group == "install"):
            negative(doc, label, "unsupported", "relation_alter.coverage")
        elif group == "malformed" or (prior and group in ("linked", "cascade", "corrupt")):
            negative(doc, label, "invalid", "relation_alter.catalog")
        elif group in ("cascade", "corrupt"):
            negative(doc, label, "unsupported", "relation_alter.coverage")
        else:
            compare(doc, label, live[label][2])
            if doc["status"] == "valid":
                outputs[label] = doc["outputRelationAlterState"]
        if group in ("compact", "legacy", "control"):
            held.append(reports[-1])
        elif group != "malformed":
            changes.append([label, stmt])
    require(fingerprint(held) == RETAINED, ("changed controls", fingerprint(held), fingerprint(reports)))
    if prior:
        require(fingerprint(reports) == PRIOR, ("changed prior reports", fingerprint(reports)))
    return reports, dict(contexts=len(reports), counts=sum(groups.values(), Counter()), cohorts=groups,
                         changed=changes, retained=len(held), reportsSha256=fingerprint(reports),
                         typedChecks=len(reports)*2, directAssuranceChecks=len(reports)*4)


def run(args, path):
    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    require(digest(INPUT) == INPUT_SHA, "changed nine-table regression schema")
    tables = json.loads(INPUT.read_bytes())["schema"]
    path.write_text(json.dumps(tables))
    forms = fixtures(args.binary, path)
    require(fingerprint(forms) == FORMS, ("changed typed statements", fingerprint(forms)))
    live, matrix = postgres(args.local_bin, tables, forms, args.binary, path)
    native = fingerprint(observations(live))
    require(native == NATIVE, ("changed PostgreSQL results", native))
    if args.prior_binary:
        original = digest(args.prior_binary)
        before, prior = replay(args.prior_binary, path, tables, forms, live, prior=True)
        require(original == digest(args.prior_binary), "changed prior binary")
    after, result = replay(args.binary, path, tables, forms, live)
    if args.prior_binary:
        diff = [[label, stmt] for (label, stmt, a), (_, _, b) in zip(before, after, strict=True) if a != b]
        require(diff == result["changed"], ("unexpected changes", diff))
        result.update(priorBinarySha256=original, priorCounts=prior["counts"], priorCohorts=prior["cohorts"])
    require(binary == digest(args.binary) and pg == digest(args.local_bin / "postgres"), "changed executable")
    result.update(binarySha256=binary, postgresSha256=pg, postgresCommit=COMMIT, serverVersion=160015,
                  driverSha256=digest(Path(__file__)), regressionSites=SITES, sourcesSha256=SOURCES, formsSha256=FORMS,
                  nativeSha256=NATIVE, priorSha256=PRIOR, retainedSha256=RETAINED, fixtureTypedChecks=len(forms),
                  keyMatrix=matrix, nativeChecks=len(live)*2, nativeRenames=4,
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
    print("ALTER TABLE UNIQUE", result["contexts"], result["cohorts"])


if __name__ == "__main__":
    main()
