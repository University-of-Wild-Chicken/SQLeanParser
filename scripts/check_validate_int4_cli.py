#!/usr/bin/env python3
"""Replay populated local int4 CHECK validation on an isolated PostgreSQL 16.15 heap."""
import argparse
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import psycopg

from check_alter_int4_check_cli import OIDS, negative
from check_alter_productions_cli import NAMES_SQL, PROJECTION, TYPE_SQL
from check_alter_unique_cli import compare
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_polymorphic_search_path_cli import statements
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_relation_alterations_cli import PROFILE as ALTER
from check_relation_production_pairs_cli import OPTIONS
from check_rename_cli import PROFILE as RENAME
from check_supplied_table_as_cli import inspect
from check_vendored_postgresql_cli import MANIFEST


LINES = [341, 354, 355, 388, 389, 390, 391, 392, 393]
SOURCES = "1fb5758b9964fd9bda5ee37c6da0d2298b0b600dccacff22cd095263f4b1ed8e"
FORMS = "25e8141017963a68a9adeba7e39b367caf141de0c2e1d4297a09f38c567960b7"
NATIVE = "861b8dc9139e5d9a926348b2d5e92c4530b9f3ee701308c37269a2b4bca45563"
PRIOR = "d662e9a9853753b18d592015375cfed5a2dbe54b54e79c042ffadb35a8bcbbc7"
RETAINED = "2d2182327d0a2477b21ac390c7b152500e6567fd5e9f157ae030273b5966d409"
HEAP = dict(schema="public", name="attmp3")
PROJECT = PROJECTION.replace(NAMES_SQL, "('attmp3')").replace(TYPE_SQL, "('attmp3')")
# For rows [NULL, 10], check operand direction and SQL UNKNOWN independently.
OPERATORS = {
    "eq": ("b = 10", True), "ne": ("10 <> b", False), "lt": ("b < 11", True),
    "le": ("11 <= b", False), "gt": ("b > 10", False), "ge": ("10 >= b", True),
    "signed": ("-2147483648 < b", True),
}


def fixtures(binary, path):
    require(json.loads(MANIFEST.read_text())["sources"]["postgres"]["commit"] == COMMIT, "source commit")
    upstream = dict(statements("src/test/regress/sql/alter_table.sql"))
    source = {str(n): upstream[n] for n in LINES}
    require(source["390"] == source["392"] == source["393"], "validation spelling changed")
    sql = dict(immediate=source["388"], deferred=source["389"], validate=source["390"],
               rename="ALTER TABLE attmp3 RENAME CONSTRAINT b_greater_than_ten TO moved;",
               moved="ALTER TABLE attmp3 VALIDATE CONSTRAINT moved;",
               drop="ALTER TABLE attmp3 DROP CONSTRAINT moved;",
               replacement="ALTER TABLE attmp3 ADD CONSTRAINT moved CHECK (b < 50) NOT VALID;",
               drop_column="ALTER TABLE attmp3 DROP COLUMN b CASCADE;",
               change_type="ALTER TABLE attmp3 ALTER COLUMN b TYPE bigint;")
    docs = typed(binary, path, list(sql.values()))
    forms = {k: [s, doc["canonical"], doc["ast"]] for (k, s), doc in zip(sql.items(), docs, strict=True)}
    return source, forms


def definitions(db):
    # Inspect conbin independently of the parser. Fail closed on extra nodes,
    # casts, unbound slots, inherited CHECKs or other expression shapes.
    rows = db.execute("""
        SELECT k.oid,k.conname,k.convalidated,a.attname,a.attnum,
               pg_get_expr(k.conbin,k.conrelid),k.conbin::text
        FROM pg_constraint k JOIN pg_attribute a ON a.attrelid=k.conrelid AND k.conkey=ARRAY[a.attnum]
        WHERE k.conrelid='public.attmp3'::regclass AND k.contype='c' AND k.conislocal AND k.coninhcount=0
          AND NOT k.connoinherit AND NOT k.condeferrable AND NOT k.condeferred AND NOT a.attisdropped
          AND a.atttypid=23 AND a.atttypmod=-1 AND a.attcollation=0 ORDER BY k.oid
    """).fetchall()
    defs, ids, flags = [], {}, {}
    for oid, name, valid, col, attnum, text, tree in rows:
        lhs, op, rhs = text[1:-1].split()
        first = lhs == col
        const = int((rhs if first else lhs).removesuffix("::integer").strip("'"))
        nodes = re.findall(r"[{]([A-Z_]+) ", tree)
        numbers = {key: int(value) for key, value in re.findall(r":(opno|vartype|consttype|varattno) (\d+)", tree)}
        require(nodes == (["OPEXPR", "VAR", "CONST"] if first else ["OPEXPR", "CONST", "VAR"]) and
                (lhs if first else rhs) == col and
                numbers == dict(opno=OIDS[op], vartype=23, consttype=23, varattno=attnum), (text, tree))
        defs.append(dict(table=HEAP, constraintName=name, column=col, attnum=attnum,
                         operatorOid=numbers["opno"], columnFirst=first, constant=const))
        ids[oid] = tree
        flags[name] = valid
    return defs, ids, flags


def snapshot(db):
    relations, tables, indexes, types = db.execute(PROJECT).fetchone()[0]
    require(len(relations) == len(tables) == len(types) == 1 and not indexes, "projection")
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
        FROM pg_class WHERE oid='public.attmp3'::regclass AND pg_get_userbyid(relowner)=current_user
          AND NOT EXISTS (SELECT FROM pg_index WHERE indrelid='public.attmp3'::regclass)
          AND NOT EXISTS (SELECT FROM pg_trigger WHERE tgrelid='public.attmp3'::regclass)
          AND NOT EXISTS (SELECT FROM pg_inherits WHERE 'public.attmp3'::regclass IN (inhrelid,inhparent))
    """).fetchone()
    require(env["stockScalars"] and state["searchPath"] == ["pg_catalog", "public"], state)
    env.update(independentHeaps=[[HEAP, env["actor"]]], closedCollations=[], collations=[])
    defs, ids, flags = definitions(db)
    rel, = relations
    require(flags == {c["name"]: c["validated"] for c in rel["constraints"]}, ("nonlocal constraint", rel))
    cols = [col["name"] for col in rel["columns"]]
    rows = db.execute("SELECT * FROM public.attmp3 ORDER BY ctid").fetchall()
    rel["empty"] = not rows
    data = [dict(table=HEAP, column=col, values=[row[i] for row in rows]) for i, col in enumerate(cols)]
    state.update(relations=relations, closedNames=["attmp3"], relationships=dict(
        tables=tables, indexes=indexes, types=types, closedTypes=["attmp3"], environment=env,
        int4Values=data, int4Checks=defs))
    return state, ids


def series(db, source, sql):
    cases = {}

    def run(label, key, expected="00000", feed=None, refresh=False):
        before, old = snapshot(db)
        try:
            with db.transaction():
                db.execute(sql[key])
            code = "00000"
        except psycopg.Error as error:
            code = error.sqlstate
        after, new = snapshot(db)
        require(code == expected and label not in cases, (label, key, expected, code))
        if code != "00000" or label == "393":
            require(before == after and old == new, ("unexpected write", label))
        elif key in ("validate", "moved", "rename"):
            require(before != after and old == new, ("changed expression or constraint oid", label))
        elif key in ("immediate", "deferred", "replacement"):
            require(len(new) == len(old)+1 and old.items() <= new.items(), ("bad ADD", label))
        elif key == "drop":
            require(len(new)+1 == len(old) and new.items() <= old.items(), ("bad DROP", label))
        cases[label] = dict(key=key, before=before, after=after, code=code, feed=feed, refresh=refresh)

    # Isolate the two surviving source rows. The unrelated foreign key,
    # inheritance setup, and other regression side effects are not asserted.
    with db.transaction(force_rollback=True):
        for lineno in ("354", "355"):
            db.execute(source[lineno])
        run("388", "immediate", "23514")
        run("389", "deferred")
        run("390", "validate", "23514", "389")
        require(db.execute(source["391"]).rowcount == 1, "repair")
        run("392", "validate", feed="389", refresh=True)
        run("393", "validate", feed="392")

    with db.transaction(force_rollback=True):
        db.execute(source["354"])
        run("add", "deferred")
        run("rename", "rename", feed="add")
        run("absent", "validate", "42704", "rename")
        run("renamed_failure", "moved", "23514", "rename")
        run("drop", "drop", feed="rename")
        run("reuse", "replacement", feed="drop")
        run("different_predicate", "moved", feed="reuse")
        run("drop_reused", "drop", feed="different_predicate")
        run("drop_attribute", "drop_column", feed="drop_reused")

    with db.transaction(force_rollback=True):
        db.execute(source["355"])
        db.execute("ALTER TABLE attmp3 ADD CONSTRAINT a_reject CHECK (a < 0) NOT VALID")
        db.execute(sql["deferred"])
        run("side_rename", "rename")
        run("side_validate", "moved", feed="side_rename")
        run("side_drop", "drop", feed="side_validate")
        require(cases["side_drop"]["after"]["relationships"]["int4Checks"] ==
                cases["side_rename"]["before"]["relationships"]["int4Checks"][:1], "unrelated CHECK")

    with db.transaction(force_rollback=True):
        db.execute(source["355"])
        db.execute("ALTER TABLE attmp3 DROP COLUMN a")
        run("hole_add", "deferred")
        run("hole_validate", "validate", feed="hole_add")
        require(cases["hole_validate"]["before"]["relationships"]["int4Checks"][0]["attnum"] == 2, "attnum hole")

    for label, (expr, passes) in OPERATORS.items():
        with db.transaction(force_rollback=True):
            db.execute("INSERT INTO attmp3 VALUES (1,NULL),(1,10)")
            db.execute(source["389"].replace("b > 10", expr))
            run(label, "validate", "00000" if passes else "23514")

    # PostgreSQL may erase or rebind a dependent CHECK on a column edit.
    # The current profile must defer these, never carry a stale expression.
    for key in ("drop_column", "change_type"):
        with db.transaction(force_rollback=True):
            db.execute(source["355"])
            db.execute(sql["deferred"])
            require(snapshot(db)[0] == cases["392"]["before"], "column edit control")
            db.execute(sql[key])
            bindings = db.execute("""
                SELECT a.atttypid,k.convalidated FROM pg_constraint k JOIN pg_attribute a
                  ON a.attrelid=k.conrelid AND k.conkey=ARRAY[a.attnum]
                WHERE k.conrelid='public.attmp3'::regclass AND NOT a.attisdropped
            """).fetchall()
            require(bindings == ([] if key == "drop_column" else [(20, False)]), ("column dependency", key))

    for label, value in (("unknown", "NULL"), ("empty", None)):
        with db.transaction(force_rollback=True):
            if value:
                db.execute("INSERT INTO attmp3 VALUES (1,NULL)")
            db.execute(sql["deferred"])
            run(label, "validate")
    return cases


def postgres(bins, source, forms):
    with local_cluster(bins) as db:
        db.execute("SET search_path=public")
        db.execute(OPTIONS)
        db.execute(source["341"])
        before = snapshot(db)
        a, b = [series(db, source, {k: v[i] for k, v in forms.items()}) for i in (0, 1)]
        require(a == b and before == snapshot(db), "canonical mismatch or dirty rollback")
        return a


def legacy(state):
    result = deepcopy(state)
    del result["relationships"]["int4Checks"]
    return result


def controls(cases):
    for key in ("drop_column", "change_type"):
        yield key, key, cases["392"]["before"]
    for label in ("no_definition", "no_values", "other_values", "other_definition", "other_table",
                  "unknown_operator", "wrong_attnum", "wrong_type", "bad_name", "underflow", "overflow",
                  "duplicate", "contradiction", "not_independent", "wrong_kind", "deferrable", "children",
                  "no_owner", "not_stock", "unknown_field"):
        state = deepcopy(cases["390"]["before"])
        links = state["relationships"]
        rel, = state["relations"]
        check, = rel["constraints"]
        d, = links["int4Checks"]
        if label == "no_definition":
            links["int4Checks"] = []
        elif label == "no_values":
            del links["int4Values"]
        elif label == "other_values":
            links["int4Values"].pop()
        elif label == "other_definition":
            state = deepcopy(cases["side_rename"]["before"])
            state["relationships"]["int4Checks"].pop()
        elif label == "other_table":
            d["table"] = dict(HEAP, name="other")
        elif label == "unknown_operator":
            d["operatorOid"] = 410
        elif label == "wrong_attnum":
            d["attnum"] = 1
        elif label == "wrong_type":
            links["tables"][0]["fields"][1]["typeOid"] = 20
        elif label == "bad_name":
            d["constraintName"] = "absent"
        elif label == "underflow":
            d["constant"] = -2147483649
        elif label == "overflow":
            d["constant"] = 2147483648
        elif label == "duplicate":
            links["int4Checks"].append(deepcopy(d))
        elif label == "contradiction":
            check["validated"] = True
        elif label == "not_independent":
            check["independent"] = False
        elif label == "wrong_kind":
            check["kind"] = "f"
        elif label == "deferrable":
            check["deferrable"] = True
        elif label == "children":
            rel["hasChildren"] = True
        elif label == "no_owner":
            links["environment"]["independentHeaps"] = []
        elif label == "not_stock":
            links["environment"]["stockScalars"] = False
        elif label == "unknown_field":
            d["unchecked"] = True
        yield label, "validate", state


def scan(case):
    if case["key"] not in ("validate", "moved"):
        return False
    name = "moved" if case["key"] == "moved" else "b_greater_than_ten"
    rel, = case["before"]["relations"]
    return not rel["empty"] and any(c["name"] == name and not c["validated"] for c in rel["constraints"])


def compare_native(label, doc, case, attached):
    if not attached and scan(case):
        negative(doc, label, "unsupported", "relation_alter.coverage")
        return
    result = dict(state=case["code"], after=case["after"] if attached else legacy(case["after"]))
    if case["code"] == "00000" and (case["key"] in ("deferred", "replacement") or scan(case)):
        name = "moved" if case["key"] in ("replacement", "moved") else "b_greater_than_ten"
        d, = [x for x in case["after"]["relationships"]["int4Checks"] if x["constraintName"] == name]
        result["condition"] = {k: v for k, v in d.items() if k not in ("table", "constraintName")}
        result["condition"].update(schema=HEAP["schema"], table=HEAP["name"], name=name, validated=scan(case))
    if label == "393":
        require(doc.get("catalogUnchanged") is True, "validated constraint changed")
        doc = {k: v for k, v in doc.items() if k != "catalogUnchanged"}
    compare(doc, label, result)


def replay(binary, path, forms, cases, *, prior):
    reports, held, outputs, groups, changed = {}, {}, {}, {}, []

    def check(label, group, key, schema, retained):
        path.write_text(json.dumps(schema))
        [(_, pair)] = inspect(binary, path, {key: forms[key]})
        doc = pair[0]
        require(doc["profile"] == (RENAME if key == "rename" else ALTER) and "outputRenameCatalog" not in doc,
                ("profile", label, doc))
        groups.setdefault(group, Counter())[doc["status"]] += 1
        reports[label] = [key, pair]
        if retained:
            held[label] = reports[label]
        else:
            changed.append(label)
        return doc

    compact = dict(tables=[dict(name=HEAP["name"], columns=[
        dict(name=col, type="int", nullable=True) for col in ("a", "b")])])
    for label, schema in (("compact", compact), ("registry", dict(
            compact, routineRegistry=dict(searchPath=["public"], definitions=[])))):
        doc = check(label, "compact", "validate", schema, True)
        negative(doc, label, "unsupported", "relation_alter.catalog")

    for label, case in cases.items():
        key = case["key"]
        old = check("legacy_" + label, "legacy", key, dict(tables=[], relationAlterState=legacy(case["before"])), True)
        compare_native(label, old, case, False)
        state = case["before"]
        if not prior and case["feed"]:
            # Reuse the parser's own emitted state. The one external DELETE
            # refreshes only complete attribute values, never constraint facts.
            state = deepcopy(outputs[case["feed"]])
            if case["refresh"]:
                state["relationships"]["int4Values"] = case["before"]["relationships"]["int4Values"]
            require(state == case["before"], ("chained native input", label))
        group = "populatedValidation" if scan(case) else "transport"
        doc = check(label, group, key, dict(tables=[], relationAlterState=state), False)
        if prior:
            if key == "rename":
                negative(doc, label, "unsupported", "rename.catalog")
            else:
                negative(doc, label, "invalid", "relation_alter.catalog")
        else:
            compare_native(label, doc, case, True)
            if doc["status"] == "valid":
                outputs[label] = doc["outputRelationAlterState"]

    for label, key, state in controls(cases):
        malformed = label == "unknown_field"
        doc = check(label, "controls", key, dict(tables=[], relationAlterState=state), malformed)
        if prior or malformed:
            negative(doc, label, "invalid", "relation_alter.catalog")
        else:
            negative(doc, label, "unsupported", "relation_alter.coverage")
    require(fingerprint(held) == RETAINED, ("legacy or malformed control drift", fingerprint(held)))
    if prior:
        require(fingerprint(reports) == PRIOR, ("prior report drift", fingerprint(reports)))
    return reports, dict(contexts=len(reports), counts=sum(groups.values(), Counter()), cohorts=groups,
                         retained=len(held), retainedSha256=fingerprint(held), reportsSha256=fingerprint(reports),
                         typedChecks=len(reports)*2, directAssuranceChecks=len(reports)*4, changed=changed)


def observations(cases):
    # The complete catalog projection, including all role names, is compared
    # directly. Pin only host-independent facts across isolated PG16 builds.
    def projection(state):
        links = state["relationships"]
        rel, = state["relations"]
        return [rel["constraints"], links["int4Checks"], links["int4Values"]]
    return {k: [v["key"], v["code"], projection(v["before"]), projection(v["after"])] for k, v in cases.items()}


def run(args, path):
    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    path.write_text('{"tables":[]}')
    source, forms = fixtures(args.binary, path)
    require(fingerprint(source) == SOURCES and fingerprint(forms) == FORMS, "upstream source or AST drift")
    live = postgres(args.local_bin, source, forms)
    require(legacy(live["eq"]["before"]) == legacy(live["gt"]["before"]) and
            live["eq"]["code"] != live["gt"]["code"], "flags determine expression")
    native = fingerprint(observations(live))
    require(native == NATIVE, ("native transition drift", native))
    if args.prior_binary:
        original = digest(args.prior_binary)
        before, prior = replay(args.prior_binary, path, forms, live, prior=True)
        require(original == digest(args.prior_binary), "changed baseline")
    after, result = replay(args.binary, path, forms, live, prior=args.before)
    if args.before:
        del result["changed"]
    if args.prior_binary:
        diff = [k for k in after if before[k] != after[k]]
        require(diff == result["changed"], ("unreviewed change", diff))
        result.update(priorBinarySha256=original, priorCounts=prior["counts"], priorCohorts=prior["cohorts"])
    require(binary == digest(args.binary) and pg == digest(args.local_bin / "postgres"), "changed executable")
    result.update(binarySha256=binary, postgresSha256=pg, postgresCommit=COMMIT, serverVersion=160015,
                  driverSha256=digest(Path(__file__)), sourceLines=LINES, sourcesSha256=SOURCES, formsSha256=FORMS,
                  nativeSha256=native, priorSha256=PRIOR, fixtureTypedChecks=len(forms),
                  nativeChecks=len(live)*2, nativeStates=Counter(v["code"] for v in live.values()), columnProbes=4)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    pair = parser.add_mutually_exclusive_group()
    pair.add_argument("--prior-binary", type=Path)
    pair.add_argument("--before", action="store_true")
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as root:
        result = run(args, Path(root) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("ALTER TABLE int4 validation", result["contexts"], result["cohorts"])


if __name__ == "__main__":
    main()
