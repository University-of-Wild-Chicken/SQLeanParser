#!/usr/bin/env python3
"""Check composite routine signatures and missing rule and policy targets on PostgreSQL 16.15."""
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
from check_supplied_table_as_cli import inspect
from check_vendored_postgresql_cli import MANIFEST, source_spans, vendored_sources


SITES = {"190": ("join", 1618), "424": ("rules", 1028)}
SOURCES = "6f5eeac2340eedce930dff3102719852b9fcf9f7ea2ae8f4ffe92ed0cb2244dd"
FORMS = "687f88d46de1eebc39709a45e74c827c02406c833ef2c1de6eaff0c74eb7cc37"
NATIVE = "98ed6a2aedb0716363900661fef041bfc85b3c7a3bdbff0ccbffbe42c49aaaf0"
PRIOR = "ce736e1eba14cd70ad1ca6fde846c8ab817c5d965a2977e42971f360e37fe604"
RETAINED = "cdbe192ac35e4188c90afd9394210f003c5e9ffbf454c5eac1b21765ced249a7"
PROFILES = {
    "routineRemoval": "sqlean-pg16-routine-drop-catalog-v0.1",
    "dropRoutine": "sqlean-pg16-drop-routine-v0.1",
    "rule": "sqlean-pg16-rule-v0.1",
    "rowPolicy": "sqlean-pg16-row-policy-v0.1",
}
REGISTRY = dict(searchPath=["public"], definitions=[])
INSTALLED = "CREATE FUNCTION public.f_field_select(t onek) RETURNS int LANGUAGE SQL AS $$SELECT t.unique2$$"
MANY = "f_missing(t onek), public.other_fn(a integer, r public.int4_tbl)"
DROPS = {
    "bare": "DROP FUNCTION f_field_select(onek)",
    "public": "DROP FUNCTION public.f_missing(IN a public.int8_tbl)",
    "in": "DROP FUNCTION f_input(IN a int4_tbl)",
    "unnamed": "DROP FUNCTION f_field_select(IN onek)",
    "procedure": "DROP PROCEDURE p_missing(t onek)",
    "routine": "DROP ROUTINE public.f_field_select(IN t public.onek)",
    "cascade": "DROP FUNCTION f_field_select(t onek) CASCADE",
    "pair": "DROP FUNCTION f_pair(x onek, y int4_tbl)",
    "mixed": "DROP FUNCTION public.two_args(onek, integer)",
    "many": "DROP FUNCTION " + MANY,
    "scalar_first": "DROP FUNCTION f_missing(a integer), public.other_fn(r public.int4_tbl)",
}
GUARDED = {
    "skip": "DROP FUNCTION IF EXISTS f_field_select(t onek)",
    "skip_bare": "DROP FUNCTION IF EXISTS f_field_select(onek)",
    "skip_many": "DROP FUNCTION IF EXISTS " + MANY + " CASCADE",
}
TARGETS = {
    "rule": "CREATE RULE rr AS ON INSERT TO missing_rules DO INSTEAD NOTHING",
    "public_rule": "CREATE RULE rr AS ON UPDATE TO public.missing_rules DO INSTEAD NOTHING",
    "policy": "CREATE POLICY rp ON absent_policy USING (true)",
    "public_policy": "CREATE POLICY rp ON public.absent_policy USING (true)",
}
HELD = {
    "stock": ("DROP FUNCTION length(t onek)", "42883"),
    "unknown": ("DROP FUNCTION f_other(t no_such_row)", "42704"),
    "array": ("DROP FUNCTION f_other(t onek[])", "42883"),
    "stock_rule": ("CREATE RULE rr AS ON DELETE TO pg_class DO INSTEAD NOTHING", "42501"),
    "return_rule": ('CREATE RULE "_RETURN" AS ON INSERT TO missing_rules DO INSTEAD NOTHING', "42P01"),
    "present_rule": ("CREATE RULE rr AS ON DELETE TO onek DO INSTEAD NOTHING", "00000"),
    "present_policy": ("CREATE POLICY rp ON public.onek USING (true)", "00000"),
}


def fixtures(binary, path):
    require(json.loads(MANIFEST.read_text())["sources"]["postgres"]["commit"] == COMMIT, "source commit")
    files = {name: source for name, source, _ in vendored_sources()}
    queries = {}
    for key, (file, line) in SITES.items():
        src = files[f"src/test/regress/sql/{file}.sql"].read_text()
        queries[key], = [src[a:b] for tag, a, b in source_spans(src)
                         if tag == "sql" and src.count("\n", 0, a) + 1 == line]
    require(fingerprint(queries) == SOURCES, "changed upstream DROP or CREATE RULE")
    queries.update(DROPS | GUARDED | TARGETS | {k: sql for k, (sql, _) in HELD.items()})
    docs = typed(binary, path, list(queries.values()))
    forms = {k: [sql, r["canonical"], r["ast"]] for (k, sql), r in zip(queries.items(), docs, strict=True)}
    drop = forms["190"][2]["routineRemoval"]["command"]
    require(not drop["ifExists"] and not drop["cascade"] and drop["first"]["arguments"][0]["name"] == "t",
            ("altered DROP identity", drop))
    return forms


def execute(db, sql, expected, *, missing=None, removed=None, rule=False):
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            require(expected == "00000", ("unexpected success", sql, expected))
            if removed is not None:
                require(not db.execute("SELECT EXISTS(SELECT FROM pg_proc WHERE oid=%s)", (removed,)).fetchone()[0],
                        ("routine survived DROP", sql))
            if rule:
                require(db.execute("""
                    SELECT rulename, ev_type, is_instead FROM pg_rewrite WHERE ev_class='rules_src'::regclass
                """).fetchall() == [("r7", "4", True)], ("rule not registered", sql))
    except psycopg.Error as err:
        require(err.sqlstate == expected and (not missing or f'"{missing}"' in err.diag.message_primary),
                (sql, expected, missing, str(err)))
        return err.sqlstate
    return "00000"


def native(db, sql):
    expected = {"190": "42883", "424": "42P01", **dict.fromkeys(DROPS, "42883"),
                **dict.fromkeys(GUARDED, "00000"), **dict.fromkeys(TARGETS, "42P01"),
                **{k: code for k, (_, code) in HELD.items()}}
    require(db.execute("""
        SELECT current_schemas(true), NOT EXISTS (SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace)
    """).fetchone() == (["pg_catalog", "public"], True), "expected an empty public routine inventory")
    result = {k: execute(db, sql[k], state, missing="rules_src" if k == "424" else None)
              for k, state in expected.items()}
    # Parameter labels are retained by the parser but lookup uses the
    # composite type's OID. Absence of that type precedes routine lookup.
    with db.transaction(force_rollback=True):
        db.execute("ALTER TABLE public.onek RENAME TO former")
        result["missing_row"] = execute(db, sql["190"], "42704", missing="onek")
    with db.transaction(force_rollback=True):
        db.execute(INSTALLED)
        [(oid,)] = db.execute("""
            SELECT p.oid FROM pg_proc p JOIN pg_class c ON p.proargtypes[0]=c.reltype
            WHERE c.oid='public.onek'::regclass AND p.pronamespace='public'::regnamespace
              AND p.proname='f_field_select' AND p.pronargs=1 AND p.prokind='f'
        """).fetchall()
        result["installed"] = execute(db, sql["190"], "00000", removed=oid)
        result["installed_bare"] = execute(db, sql["bare"], "00000", removed=oid)
    # Two distinct lookup failures share 42P01. Check the relation that
    # failed, then create both targets and inspect the installed rule.
    with db.transaction(force_rollback=True):
        db.execute("CREATE TABLE rules_src(f1 integer, f2 integer)")
        result["source_only"] = execute(db, sql["424"], "42P01", missing="rules_log")
        db.execute("CREATE TABLE rules_log(f1 integer, f2 integer)")
        result["both"] = execute(db, sql["424"], "00000", rule=True)
    return result


def argument_limits(db, binary, path):
    # PostgreSQL checks the limit when it reaches each signature. IF EXISTS
    # must continue past a missing function to the next target.
    cases = []
    for kind in ("FUNCTION", "PROCEDURE", "ROUTINE"):
        for guarded in (False, True):
            prefix = f"DROP {kind} " + ("IF EXISTS " if guarded else "")
            miss = "00000" if guarded else "42883"
            for size in (100, 101):
                signature = "large_fn(" + ", ".join(["onek"] * size) + ")"
                cases.append((prefix + signature, miss if size == 100 else "54023"))
                if size == 101:
                    cases.append((prefix + "first_fn(onek), " + signature, "54023" if guarded else miss))
    rows = typed(binary, path, [text for text, _ in cases])
    printed = typed(binary, path, [row["canonical"] for row in rows])
    counts = Counter()
    for (text, expected), original, canonical in zip(cases, rows, printed, strict=True):
        require(original["static"] == canonical["static"] and original["ast"] == canonical["ast"],
                ("large signature round trip", text))
        for sql in (text, original["canonical"]):
            counts[execute(db, sql, expected)] += 1
        doc = original["static"]
        if expected == "00000":
            require(doc["status"] == "valid" and doc["catalogUnchanged"] and not doc["routineDropped"]
                    and doc["outputRoutineRegistry"] == REGISTRY, ("guarded boundary", text, doc))
        else:
            require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + expected
                    and "outputRoutineRegistry" not in doc, ("lookup order", text, doc))
    return counts


def postgres(bins, tables, forms, binary, path):
    with local_cluster(bins) as db:
        db.execute("SET search_path=public")
        for table in tables["tables"]:
            fields = ", ".join(c["name"] + " " + c["type"] for c in table["columns"])
            db.execute(f"CREATE TABLE public.{table['name']} ({fields})")
        a, b = [native(db, {k: v[i] for k, v in forms.items()}) for i in (0, 1)]
        require(a == b, "canonical SQL changed native results")
        path.write_text(json.dumps(dict(tables, routineRegistry=REGISTRY)))
        limits = argument_limits(db, binary, path)
    return a, limits


def contexts(tables, forms):
    closed = dict(tables, routineRegistry=REGISTRY)
    yield "tables", tables, forms
    yield "closed", closed, forms
    yield "missing_row", dict(closed, tables=[t for t in tables["tables"] if t["name"] != "onek"]), ("190", "bare")
    test = ("190", "424", "policy")
    unrelated = "CREATE FUNCTION public.other(integer) RETURNS integer LANGUAGE SQL AS $$SELECT $1$$"
    for label, definitions in [("installed", [INSTALLED]), ("unrelated", [unrelated])]:
        yield label, dict(closed, routineRegistry=dict(REGISTRY, definitions=definitions)), (*test, "bare")
    yield "path", dict(closed, routineRegistry=dict(REGISTRY, searchPath=["other"])), test
    yield "registry", dict(closed, routineRegistry=dict(REGISTRY, unknown=True)), test
    yield "root", dict(closed, unknown=True), test
    for mode in ("table", "column"):
        schema = deepcopy(closed)
        row, = [t for t in schema["tables"] if t["name"] == "onek"]
        target = row if mode == "table" else row["columns"][0]
        target["unknown"] = True
        yield mode, schema, test
    # Supply real target descriptors to keep a missing action relation
    # separate from an absent target, even when both produce 42P01.
    schema = deepcopy(closed)
    for label, name in [("source_only", "rules_src"), ("both", "rules_log")]:
        schema["tables"].append(dict(name=name, columns=[dict(name=f, type="int", nullable=True)
                                                          for f in ("f1", "f2")]))
        yield label, schema, ("424",)


def target_result(key, kind, live, doc):
    family = "rule" if kind == "rule" else "policy"
    name = "rules_src" if key == "424" else "missing_rules" if family == "rule" else "absent_policy"
    target = ["public", name] if key.startswith("public_") else [name]
    code = family + ".missing_relation"
    claim = doc.get("staticContract", {})
    require(live[key] == "42P01" and doc["status"] == "invalid" and doc["evidence"] == "none" and
            doc["diagnostic"]["code"] == code and doc["refutation"] == "closed-" + family + "-target" and
            claim["obstruction"] == code and claim["resolution"] == "closed-tables" and
            claim["missingRelation"] == claim["target"] == target and
            doc["externalConditions"] and claim["conditions"] == doc["externalConditions"],
            ("missing target", key, doc))


def drop_result(key, live, doc):
    keys = {"assurance", "evidence", "externalConditions", "profile", "status"}
    require(doc.get("externalConditions"), ("missing DROP conditions", key, doc))
    if key in GUARDED:
        keys.update({"catalogUnchanged", "outputCollations", "outputColumns", "typePrecision",
                     "outputRoutineRegistry", "routineDropped"})
        require(set(doc) == keys and live[key] == "00000" and doc["status"] == "valid" and
                doc["evidence"] == "declarative-derivation" and doc["typePrecision"] == "exact" and
                doc["catalogUnchanged"] is True and doc["routineDropped"] is False and
                doc["outputRoutineRegistry"] == REGISTRY and doc["outputColumns"] == doc["outputCollations"] == [],
                ("unchanged registry", key, doc))
    else:
        require(set(doc) == keys | {"diagnostic"} and live[key] == "42883" and doc["status"] == "invalid" and
                doc["evidence"] == "none" and doc["diagnostic"]["code"] == "postgresql." + live[key],
                ("absent routine", key, doc))


def replay(binary, path, tables, forms, live, prior=False):
    reports, held, changes, groups, targets = [], [], [], {}, {}
    for mode, schema, which in contexts(tables, forms):
        path.write_text(json.dumps(schema))
        for key, pair in inspect(binary, path, {k: forms[k] for k in which}):
            doc = pair[0]
            kind, = forms[key][2]
            require(doc["profile"] == PROFILES[kind], (mode, key, doc))
            reports.append([mode, key, pair])
            changed = mode == "closed" and key not in HELD
            target = key == "424" or key in TARGETS
            if changed:
                changes.append([mode, key])
                group = "missingTarget" if target else "guarded" if key in GUARDED else "absentRoutine"
            else:
                held.append(reports[-1])
                group = "tables" if mode == "tables" else "controls"
            groups.setdefault(group, Counter())[doc["status"]] += 1
            if mode == "tables" and target:
                target_result(key, kind, live, doc)
                targets[key] = pair
            elif changed and not prior:
                if target:
                    require(pair == targets[key], ("different closed target contracts", key, pair, targets[key]))
                else:
                    drop_result(key, live, doc)
            elif mode == "tables" and key == "return_rule":
                require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "rule.return_rule",
                        ("reserved rule name", doc))
            else:
                code = {"routineRemoval": "routine_drop.catalog", "rule": "rule.catalog",
                        "rowPolicy": "policy.catalog", "dropRoutine": "drop_routine_type"}[kind]
                if kind == "dropRoutine" and mode in ("tables", "installed"):
                    code = "call_environment" if mode == "tables" else "call_registry"
                require(doc["status"] == "unsupported" and doc["evidence"] == "none" and
                        doc["diagnostic"]["code"] == code, (mode, key, doc))
    require(fingerprint(held) == RETAINED, ("changed controls", fingerprint(held)))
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
    live, limits = postgres(args.local_bin, tables, forms, args.binary, path)
    require(fingerprint(live) == NATIVE, ("changed PostgreSQL results", fingerprint(live)))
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
                  nativeChecks=len(live)*2, nativeStates=Counter(live.values()), argumentLimits=limits)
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
    print("Closed target lookup", result["contexts"], result["cohorts"])


if __name__ == "__main__":
    main()
