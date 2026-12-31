#!/usr/bin/env python3
"""Compare int4 CHECK installation and row validation with PostgreSQL 16.15."""
import argparse
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import psycopg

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


SITES = {30: 283, 31: 285, 32: 288, 34: 290}
SOURCES = "6ba7b4620be6ac25e80a21d39e5ed607d67a8e19cd02d313c91b41c2a81785a1"
FORMS = "e6d1eaae1f1f5b20bcbacde37233fcd164eba8e63b293fe33388a79d95684258"
NATIVE = "85849104550565f393a7e7f82c2480f3b806948e837946c2c2625091d0ac25cc"
PRIOR = "aa168d78dec7d57737c663feace8a27a91177f35cc2bcd5b22bdb2dc84d5e404"
RETAINED = "178af42ca3a5e154cb5eb5d629306e6673025cb781b5d0a52bae6124bfb8f34b"
PROJECT = PROJECTION.replace(NAMES_SQL, "('onek')").replace(TYPE_SQL, "('onek')")
TABLE = dict(schema="public", name="onek")
OIDS = {"=": 96, "<>": 518, "<": 97, "<=": 523, ">": 521, ">=": 525}
# Expression, passing and failing non-NULL values. All scans also encounter NULL.
SCANS = {
    "eq": ("unique1 = -2", -2, 0),
    "ne": ("-2 <> unique1", 0, -2),
    "lt": ("-3 < unique1", -2, -3),
    "le": ("unique1 <= -1", -1, 0),
    "gt": ("3 > unique1", 2, 3),
    "ge": ("unique1 >= 0", 0, -1),
}


def fixtures(binary, path):
    require(json.loads(MANIFEST.read_text())["sources"]["postgres"]["commit"] == COMMIT, "source commit")
    upstream = dict(statements("src/test/regress/sql/alter_table.sql"))
    queries = {str(i): upstream[n] for i, n in SITES.items()}
    require(fingerprint(queries) == SOURCES, ("changed ALTER TABLE regression cases", fingerprint(queries)))
    for key, (expr, _, _) in SCANS.items():
        queries[key] = f"ALTER TABLE public.onek ADD CONSTRAINT rule_{key} CHECK ({expr});"
    q = queries["32"]
    queries.update(unvalidated=q.replace(";", " NOT VALID;"), absent=q.replace("unique1", "absent_column"),
                   anonymous=q.replace("CONSTRAINT onek_check_constraint ", ""),
                   compound=q.replace(">= 0", ">= 0 OR unique1 IS NULL"),
                   widened=q.replace(">= 0", ">= 2147483648"))
    docs = typed(binary, path, list(queries.values()))
    return {k: [sql, r["canonical"], r["ast"]] for (k, sql), r in zip(queries.items(), docs, strict=True)}


def snapshot(db, include_values):
    relations, links, indexes, types = db.execute(PROJECT).fetchone()[0]
    require(len(relations) == len(links) == len(types) == 1 and not indexes, "unexpected relation projection")
    # The shared projection assumes empty production fixtures. Measure the actual heap here.
    relations[0]["empty"], owner = db.execute("""
        SELECT NOT EXISTS (TABLE public.onek), pg_get_userbyid(relowner) FROM pg_class
        WHERE oid='public.onek'::regclass AND NOT EXISTS (SELECT FROM pg_index WHERE indrelid='public.onek'::regclass)
    """).fetchone()
    state, = db.execute("""
        SELECT jsonb_build_object('database',current_database(), 'schemas',current_schemas(true),
          'usableSchemas',current_schemas(true), 'searchPath',current_schemas(true),
          'tablespaces',ARRAY(SELECT spcname FROM pg_tablespace ORDER BY 1),
          'writableSpaces',ARRAY(SELECT spcname FROM pg_tablespace WHERE has_tablespace_privilege(oid,'CREATE') ORDER BY 1),
          'defaultSpace',(SELECT spcname FROM pg_database JOIN pg_tablespace ON dattablespace=pg_tablespace.oid
                          WHERE datname=current_database()),
          'methods',ARRAY(SELECT amname FROM pg_am WHERE amtype='t' ORDER BY 1),'superuser',rolsuper)
        FROM pg_roles WHERE rolname=current_user
    """).fetchone()
    env, = db.execute("""
        SELECT jsonb_build_object('actor',current_user,'sessionRole',session_user,
          'roles',ARRAY(SELECT rolname FROM pg_roles ORDER BY rolname COLLATE "C"),
          'stockScalars',NOT EXISTS(SELECT FROM pg_cast WHERE oid>=16384)
                     AND NOT EXISTS(SELECT FROM pg_operator WHERE oid>=16384))
    """).fetchone()
    require(env["stockScalars"] and state["searchPath"] == ["pg_catalog", "public"] and owner == env["actor"], state)
    env.update(independentHeaps=[[TABLE, owner]], closedCollations=[], collations=[])
    state.update(relations=relations, closedNames=["onek"], relationships=dict(
        tables=links, indexes=indexes, types=types, closedTypes=["onek"], environment=env))
    if include_values:
        values = [v for v, in db.execute("SELECT unique1 FROM public.onek ORDER BY ctid")]
        require((not values) == relations[0]["empty"], "incorrect occupancy")
        state["relationships"]["int4Values"] = [dict(table=TABLE, column="unique1", values=values)]
    return state


def condition(db, key):
    # Recover operand order and OIDs independently of the CLI. The deparser
    # supplies the signed constant without decoding machine-sized Datum bytes.
    [(schema, table, name, column, attnum, valid, text, tree)] = db.execute("""
        SELECT n.nspname,c.relname,k.conname,a.attname,a.attnum,k.convalidated,
               pg_get_expr(k.conbin,k.conrelid),k.conbin::text
        FROM pg_constraint k JOIN pg_class c ON c.oid=k.conrelid
          JOIN pg_namespace n ON n.oid=c.relnamespace
          JOIN pg_attribute a ON a.attrelid=k.conrelid AND k.conkey=ARRAY[a.attnum]
        WHERE k.conrelid='public.onek'::regclass AND k.contype='c' AND k.conislocal AND k.coninhcount=0
          AND NOT k.connoinherit AND NOT k.condeferrable AND NOT k.condeferred AND NOT a.attisdropped
    """).fetchall()
    numbers = {n: int(value) for n, value in re.findall(r":(opno|vartype|consttype|varattno) (\d+)", tree)}
    lhs, op, rhs = text[1:-1].split()
    first = lhs == column
    constant = int((rhs if first else lhs).removesuffix("::integer").strip("'"))
    require((lhs if first else rhs) == column == "unique1" and first == (":args ({VAR " in tree) and
            numbers == dict(opno=OIDS[op], vartype=23, consttype=23, varattno=attnum) and
            attnum == (2 if key == "gap" else 1) and valid == (key != "unvalidated"), (key, text, tree))
    return dict(schema=schema, table=table, name=name, column=column, attnum=attnum, validated=valid,
                operatorOid=numbers["opno"], columnFirst=first, constant=constant)


def native(db, key, sql, before, include_values):
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            check = condition(db, key)
            after = snapshot(db, include_values)
            expected = deepcopy(before)
            expected["relations"][0]["constraints"] = [dict(name=check["name"], kind="c",
                validated=check["validated"], deferrable=False, deferred=False, independent=True)]
            require(after == expected, ("unrelated table change", key))
            return dict(state="00000", condition=check, after=after)
    except psycopg.Error as error:
        return dict(state=error.sqlstate)


def experiments():
    # Label, statement, table contents, provide a value inventory, native SQLSTATE.
    for key in ("empty", "gap"):
        yield key, "32", [], False, "00000"
    for key in ("duplicate", "different"):
        yield key, "32", [], False, "42710"
    yield "absent", "absent", [], False, "42703"
    yield "unvalidated", "unvalidated", [-1, None], False, "00000"
    yield "passing", "32", [0, None], False, "00000"
    yield "violating", "32", [-1, None], False, "23514"
    yield "nulls", "32", [None, None], True, "00000"
    for key, (_, good, bad) in SCANS.items():
        yield key + "_empty", key, [], False, "00000"
        yield key, key, [None, good, good], True, "00000"
        yield key + "_bad", key, [None, good, bad], True, "23514"


def postgres(bins, tables, forms):
    observations = {}
    with local_cluster(bins) as db:
        db.execute("SET search_path=public")
        db.execute(OPTIONS)
        for t in tables["tables"]:
            cols = ", ".join(c["name"] + " " + c["type"] for c in t["columns"])
            db.execute(f"CREATE TABLE public.{t['name']} ({cols})")
        for key, stmt, values, witness, state in experiments():
            with db.transaction(force_rollback=True):
                if key == "gap":
                    db.execute("""ALTER TABLE onek RENAME TO original;
                                  CREATE TABLE onek (pad int, LIKE original);
                                  ALTER TABLE onek DROP COLUMN pad""")
                elif key in ("duplicate", "different"):
                    db.execute(forms["32"][0].replace(">= 0", "< 42" if key == "different" else ">= 0"))
                if values:
                    db.execute("INSERT INTO onek(unique1) SELECT unnest(%s::int4[])", (values,))
                before = snapshot(db, witness)
                a, b = [native(db, key, text, before, witness) for text in forms[stmt][:2]]
                require(a == b and a["state"] == state and before == snapshot(db, witness),
                        ("native round trip or rollback", key, a, b))
                observations[key] = (stmt, before, a)
    require(observations["passing"][1] == observations["violating"][1] and
            observations["duplicate"][1] == observations["different"][1] == observations["empty"][2]["after"],
            "unexpected projected difference between control snapshots")
    return observations


def contexts(tables, live):
    # A compact table declaration provides no independent-heap or occupancy proof.
    compact = [str(i) for i in SITES] + ["unvalidated", "absent", "ne"]
    yield "tables", tables, compact, "compact"
    yield "closed", dict(tables, routineRegistry=dict(searchPath=["public"], definitions=[])), compact, "compact"
    empty = live["empty"][1]
    yield "other", dict(tables, relationAlterState=empty), [
        "30", "31", "34", "anonymous", "compound", "widened"], "legacy"
    for key, (stmt, before, _) in live.items():
        group = "validation" if "int4Values" in before["relationships"] else "installation"
        if key in ("passing", "violating"):
            group = "legacy"
        yield key, dict(tables, relationAlterState=before), [stmt], group
    for key in ("stock", "owner", "environment", "physical"):
        state = deepcopy(empty)
        links = state["relationships"]
        if key == "stock":
            links["environment"]["stockScalars"] = False
        elif key == "owner":
            links["environment"]["independentHeaps"] = []
        elif key == "environment":
            del links["environment"]
        else:
            state["relationships"] = None
        yield key, dict(tables, relationAlterState=state), ["32"], "legacy"
    # Well-formed JSON can describe an impossible or incomplete projection.
    for key in ("overflow", "underflow", "no_rows", "repeated", "missing_link", "other_column", "unknown"):
        state = deepcopy(live["nulls"][1])
        links = state["relationships"]
        row, = links["int4Values"]
        if key == "overflow":
            row["values"][1] = 2147483648
        elif key == "underflow":
            row["values"][1] = -2147483649
        elif key == "no_rows":
            row["values"] = []
        elif key == "repeated":
            links["int4Values"].append(deepcopy(row))
        elif key == "missing_link":
            links["tables"] = []
        elif key == "other_column":
            row["column"] = "unique2"
        else:
            row["extra"] = True
        yield key, dict(tables, relationAlterState=state), ["32"], "malformed" if key == "unknown" else "witness"


def negative(doc, key, status, code):
    require(doc["status"] == status and doc["diagnostic"]["code"] == code and doc["evidence"] == "none" and
            not {"checkCondition", "outputRelationAlterState", "outputColumns", "outputCatalog"} & doc.keys(),
            (key, status, code, doc))


def compare(doc, key, result):
    if result["state"] != "00000":
        negative(doc, key, "invalid", "postgresql." + result["state"])
        return
    require(doc["status"] == "valid" and doc["evidence"] == "declarative-derivation" and
            doc["typePrecision"] == "exact" and doc["externalConditions"] and not doc.get("catalogUnchanged", False) and
            doc["outputColumns"] == doc["outputCollations"] == [] and doc["checkCondition"] == result["condition"],
            ("bound CHECK", key, result["condition"], doc))
    require(doc["outputRelationAlterState"] == result["after"], ("successor", key, doc["outputRelationAlterState"]))


def replay(binary, path, tables, forms, live, prior=False):
    reports, held, changes, groups = [], [], [], {}
    for label, schema, keys, group in contexts(tables, live):
        path.write_text(json.dumps(schema))
        for key, pair in inspect(binary, path, {k: forms[k] for k in keys}):
            doc = pair[0]
            require(doc["profile"] == PROFILE, (label, key, doc))
            groups.setdefault(group, Counter())[doc["status"]] += 1
            reports.append([label, key, pair])
            if group == "compact":
                negative(doc, label, "unsupported", "relation_alter.catalog")
            elif group == "legacy" and key in ("31", "34"):
                negative(doc, label, "invalid", "postgresql.42704")
            elif group == "legacy" or (prior and group == "installation"):
                negative(doc, label, "unsupported", "relation_alter.coverage")
            elif group == "malformed" or prior:
                # The old wire format rejects even a complete new value inventory.
                negative(doc, label, "invalid", "relation_alter.catalog")
            elif group == "witness":
                negative(doc, label, "unsupported", "relation_alter.coverage")
            else:
                compare(doc, label, live[label][2])
            if group in ("compact", "legacy"):
                held.append(reports[-1])
            elif group != "malformed":
                changes.append([label, key])
    require(fingerprint(held) == RETAINED, ("changed legacy controls", fingerprint(held), fingerprint(reports)))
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
    require(fingerprint(forms) == FORMS, ("changed typed CHECKs", fingerprint(forms)))
    live = postgres(args.local_bin, tables, forms)
    # Never fingerprint host role catalogs. Full live catalog projections are
    # compared directly, including every supplied row and dropped slot.
    observations = {k: dict(state=r["state"], condition=r.get("condition")) for k, (_, _, r) in live.items()}
    require(fingerprint(observations) == NATIVE, ("changed PostgreSQL results", fingerprint(observations)))
    if args.prior_binary:
        original = digest(args.prior_binary)
        before, prior = replay(args.prior_binary, path, tables, forms, live, prior=True)
        require(original == digest(args.prior_binary), "changed prior binary")
    after, result = replay(args.binary, path, tables, forms, live)
    if args.prior_binary:
        diff = [[label, key] for (label, key, a), (_, _, b) in zip(before, after, strict=True) if a != b]
        require(diff == result["changed"], ("unexpected change", diff))
        result.update(priorBinarySha256=original, priorCounts=prior["counts"], priorCohorts=prior["cohorts"])
    require(binary == digest(args.binary) and pg == digest(args.local_bin / "postgres"), "changed executable")
    result.update(binarySha256=binary, postgresSha256=pg, postgresCommit=COMMIT, serverVersion=160015,
                  driverSha256=digest(Path(__file__)), regressionIndices=SITES, sourcesSha256=SOURCES, formsSha256=FORMS,
                  nativeSha256=NATIVE, priorSha256=PRIOR, retainedSha256=RETAINED, fixtureTypedChecks=len(forms),
                  nativeChecks=len(live)*2, nativeStates=Counter(v["state"] for v in observations.values()))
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
    print("ALTER TABLE int4 checks", result["contexts"], result["cohorts"])


if __name__ == "__main__":
    main()
