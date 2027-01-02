#!/usr/bin/env python3
"""Check early-bound nextval(regclass) descriptors against session-local PostgreSQL 16.15 sequences."""
from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE, ROOT
from check_initial_database_transitions_cli import local_cluster
from check_installed_identity_explain_cli import child, context, paired
from check_installed_queries_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_regression_explain_cli import FORMS as PLANS, select as explanations
from check_regression_tables_cli import INPUT, INPUT_SHA, FORMS as QUERIES, describe, select, verify

PROFILE = "sqlean-pg16-supplied-temporary-sequence-v0.1"
EXPLAIN = "sqlean-pg16-explain-v0.1"
INDICES = [263, 264, 401, 300, 301]
FILES = [("statement_families", "limit.sql", 100), ("factor_sources", "subselect.sql", 783)]
NAMES = ["testseq", "ts1"]
MAX = 9223372036854775807
SHADOW = "CREATE FUNCTION public.nextval(text) RETURNS integer LANGUAGE SQL AS 'SELECT 41'"
FORMS = "fdc3ee3e1c719287f9197a9501db4933d966b68863cca4e32814e84a7b80d804"
SYNTAX = "11ffb8bb6468b831192bb89fe8a2b400c3e0eb4c97b6a6815f99e74c5b9c754f"
NATIVE = "8ab342e167a087d85ec6830670052266d2296267ac799e8b228a30fd606b585b"
BEFORE = "a8eea2994d702750bf2b2fe390ffee96c8b1295b7febe43bc79408a1629c4804"
GUARDS = "9a8ae10977e24a1681161bdef05fbfe89267e2c449f4f6578abe72323d469dfb"


def inputs(report):
    require(digest(INPUT) == INPUT_SHA, "changed table inventory")
    tables = json.loads(INPUT.read_bytes())["schema"]
    queries, plans = select(report, tables), explanations(report, tables)
    rows = [queries[i] if i in INDICES[:3] else plans[i] for i in INDICES]
    ddl = [(ROOT / "fixtures" / family / "sources/postgres/src/test/regress/sql" / name)
           .read_text().splitlines()[line-1] for family, name, line in FILES]
    ledger = [[i, r["locations"][0][:2], r["sql"], r["canonical"]] for i, r in zip(INDICES, rows, strict=True)]
    pin = fingerprint([FILES, ddl, ledger])
    require(ddl == [f"create temp sequence {n};" for n in NAMES] and pin == FORMS, ("changed inputs", pin))
    for key in ("sql", "canonical"):
        require([child(r[key]) for r in rows[3:]] == [r[key] for r in rows[:2]], ("EXPLAIN child drift", key))
    return tables, ddl, rows


def syntax(binary, path, tables, ddl, rows):
    path.write_text(json.dumps(tables))
    docs = typed(binary, path, [*ddl, *[r["sql"] for r in rows]])
    rendered = [d["canonical"] for d in docs]
    printed = typed(binary, path, rendered)
    require(rendered[2:] == [r["canonical"] for r in rows] and
            all(a[k] == b[k] for a, b in zip(docs, printed, strict=True) for k in ("ast", "canonical")),
            "changed syntax or unstable rendering")
    pin = fingerprint([[d["ast"], d["canonical"]] for d in docs])
    require(pin == SYNTAX, ("changed query or sequence AST", pin))


def counters(db):
    return [db.execute(f"SELECT last_value,is_called FROM pg_temp.{name}").fetchone() for name in NAMES]


def inventory(db, tables, ns, exhausted):
    expected = [(MAX, True)]*2 if exhausted else [(1, False)]*2
    require(counters(db) == expected, ("wrong counter snapshot", counters(db)))
    entries = []
    for name, (last, called) in zip(NAMES, expected, strict=True):
        row = db.execute("""SELECT c.relpersistence,pg_get_userbyid(c.relowner),seqtypid::regtype::text,
                seqincrement,seqmin,seqmax,seqstart,seqcache,seqcycle,
                NOT EXISTS (SELECT FROM pg_depend d WHERE d.classid='pg_class'::regclass
                    AND d.objid=c.oid AND d.refclassid='pg_class'::regclass AND d.deptype IN ('a','i'))
            FROM pg_sequence s JOIN pg_class c ON c.oid=s.seqrelid
            WHERE c.relnamespace=pg_my_temp_schema() AND c.relname=%s""", (name,)).fetchall()
        require(row == [("t", "sqlean_test", "bigint", 1, 1, MAX, 1, 1, False, True)], (name, row))
        params = dict(type="bigint", increment=1, min=1, max=MAX, start=1, last=last,
                      called=called, cache=1, cycle=False)
        entries.append(dict(id=dict(schema=ns, name=name), owner="sqlean_test", params=params,
                            ownedBy=None, identity=False, persistence="t"))
    state = dict(actor="sqlean_test", closedNames=NAMES.copy(), createSchemas=["public"],
                 usageSchemas=[ns, "public"], defaultAclSchemas=[], tables=[], entries=entries,
                 tempNamespace=ns, tempPrivilege=True)
    return dict(context(tables), sequenceState=state)


def descriptor(index):
    if index in (300, 301):
        return ["00000", [["QUERY PLAN", 25, -1]]]
    if index == 401:
        return ["00000", [["ten", 23, -1]]]
    return ["00000", [["unique1", 23, -1], ["unique2", 23, -1], ["nextval", 20, -1]]]


def inspect(db, rows):
    before = counters(db)
    observations = []
    for i, row in zip(INDICES, rows, strict=True):
        for form in ("sql", "canonical"):
            sql = row[form]
            result = describe(db, sql)
            require(result == descriptor(i) and counters(db) == before, ("descriptor", i, form, result))
            if i in (300, 301):
                require(not re.search(r"\banaly[sz]e\b", sql, re.I), ("executing plan", sql))
                plan = db.execute(sql)
                require(plan.description[0].type_code == 25 and plan.fetchall() and counters(db) == before,
                        ("planning changed counters", i, form))
        observations.append(result)
    return observations


def execute_children(db, rows):
    # Exercise only the pinned queries on an isolated fixture. This is a
    # runtime comparison, not an assertion of a general evaluation order.
    samples = []
    for form in ("sql", "canonical"):
        for name in NAMES:
            db.execute("SELECT setval(%s::regclass,1,false)", (name,))
        values = [db.execute(r[form]).fetchall() for r in rows[:3]]
        require(values == [[(5, 7, 1), (6, 9, 2), (2, 11, 3)], [(6, 9, 4), (2, 11, 5), (5, 7, 6)],
                           [(2,), (5,)]] and counters(db) == [(6, True), (2, True)], (values, counters(db)))
        samples.append(dict(rows=values, counters=counters(db)))
    require(samples[0] == samples[1], "changed runtime observation")
    return samples[0]


def native(bins, tables, ddl, rows):
    with local_cluster(bins) as db:
        db.execute("SET search_path=public")
        for table in tables["tables"]:
            cols = ", ".join(c["name"] + " " + c["type"] for c in table["columns"])
            db.execute(f"CREATE TABLE public.{table['name']} ({cols})")
        db.execute("""INSERT INTO tenk1(unique1,unique2,tenthous,ten) VALUES
            (2,11,23,2), (5,7,44,5), (6,9,8,5)""")
        for row in rows:
            for key in ("sql", "canonical"):
                require(describe(db, row[key]) == ["42P01", None], ("unexpected relation", row[key]))
        for declaration in ddl:
            db.execute(declaration)
        ns, path, allowed = db.execute("""SELECT pg_my_temp_schema()::regnamespace::text,current_schemas(true),
            has_database_privilege(current_database(),'TEMP') AND has_schema_privilege(pg_my_temp_schema(),'USAGE')
            AND has_schema_privilege('public','USAGE') AND has_schema_privilege('public','CREATE')
            AND NOT EXISTS (SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace)
            AND NOT EXISTS (SELECT FROM pg_default_acl WHERE defaclnamespace='public'::regnamespace)""").fetchone()
        require(re.fullmatch(r"pg_temp_[1-9][0-9]*", ns) and path == [ns, "pg_catalog", "public"] and allowed,
                ("unexpected temp namespace", ns, path))
        proc = db.execute("""SELECT oid,proargtypes::oid[],prorettype::oid,provolatile,proretset
            FROM pg_proc WHERE proname='nextval' AND pg_function_is_visible(oid)""").fetchall()
        require(proc == [(1574, [2205], 20, "v", False)], proc)
        fresh = inventory(db, tables, ns, False)
        observed = inspect(db, rows)
        sample = execute_children(db, rows)
        for name in NAMES:
            db.execute("SELECT setval(%s::regclass,%s,true)", (name, MAX))
        exhausted = inventory(db, tables, ns, True)
        require(inspect(db, rows) == observed, "counter availability changed a descriptor")
        for row in rows[:3]:
            for form in ("sql", "canonical"):
                try:
                    db.execute(row[form]).fetchall()
                except psycopg.Error as exc:
                    require(exc.sqlstate == "2200H", (row[form], exc.sqlstate))
                else:
                    raise AssertionError(("unexpected next value", row[form]))
        with db.transaction(force_rollback=True):
            db.execute(SHADOW)
            for form in ("sql", "canonical"):
                shadowed = describe(db, rows[0][form])
                expected = descriptor(263)
                expected[1][-1][1] = 23
                require(shadowed == expected and
                        db.execute(rows[0][form]).fetchall() == [(5, 7, 41), (6, 9, 41), (2, 11, 41)],
                        ("user overload", shadowed))
        require(counters(db) == [(MAX, True)]*2, "unexpected exhausted sequence change")
    result = dict(descriptors=observed, runtime=sample, shadowed=shadowed, missing="42P01", exhausted="2200H")
    require(fingerprint(result) == NATIVE, ("native drift", fingerprint(result)))
    return {"fresh": fresh, "exhausted": exhausted}, result


def controls(schema, rows):
    sql = [r["sql"] for r in rows]
    tables = dict(tables=schema["tables"])
    yield "tables", tables, sql
    yield "closed", context(tables), sql
    yield "no-registry", dict(tables, sequenceState=schema["sequenceState"]), [sql[0]]
    yield "shadow", dict(context(tables, SHADOW), sequenceState=schema["sequenceState"]), [sql[0], sql[2], sql[3]]
    yield "extra", dict(schema, rawModeVariables=[]), [sql[0]]
    ns = schema["sequenceState"]["tempNamespace"]
    for label, invalid in (("zero", "pg_temp_0"), ("overflow", "pg_temp_262144")):
        # Keep every reference consistent so only the namespace bound fails.
        yield label, json.loads(json.dumps(schema).replace('"' + ns + '"', '"' + invalid + '"')), [sql[0]]
    for label, update in [
        ("not-closed", dict(closedNames=["ts1"])), ("no-usage", dict(usageSchemas=["public"])),
        ("temp-privilege", dict(tempPrivilege=False)), ("no-public", dict(usageSchemas=[ns])),
    ]:
        yield label, dict(schema, sequenceState=dict(schema["sequenceState"], **update)), [sql[0]]
    for label, update in [
        ("persistent", dict(persistence="p")), ("other-owner", dict(owner="another")),
        ("other-schema", dict(id=dict(schema="public", name="testseq"))), ("identity", dict(identity=True)),
    ]:
        changed = deepcopy(schema)
        changed["sequenceState"]["entries"][0].update(update)
        yield label, changed, [sql[0]]
    bad = deepcopy(schema)
    bad["sequenceState"]["entries"][0]["params"]["increment"] = 0
    yield "illegal-counter", bad, [sql[0]]
    collision = deepcopy(schema)
    collision["sequenceState"]["entries"][1]["id"]["name"] = "tenk1"
    collision["sequenceState"]["closedNames"][1] = "tenk1"
    yield "relation-shadow", collision, [sql[0]]
    for label, index, old, new in [
        ("analyze", 3, "verbose", "analyze, verbose"), ("wrong-key", 1, "tenthous", "nosuch"),
        ("predicate", 2, "where ten", "where missing"), ("absent", 0, "testseq", "no_seq"),
        ("qualified", 0, "testseq", "pg_temp.testseq"), ("case", 0, "testseq", "TESTSEQ"),
    ]:
        require(sql[index].count(old) == 1, (label, sql[index]))
        yield label, schema, [sql[index].replace(old, new)]


def unchanged(binary, path, fresh, rows):
    held = []
    for label, schema, sql in controls(fresh, rows):
        results = paired(binary, path, schema, sql)
        for statement, pair in zip(sql, results, strict=True):
            for doc in pair[0]:
                require("sequenceRelation" not in doc and "sequenceSite" not in doc and
                        doc["profile"] != PROFILE and doc.get("explainedProfile") != PROFILE, (label, doc))
            contract = pair[0][0]
            if label == "closed":
                verify(contract, ["42P01", None], statement)
            elif label == "tables":
                require(contract["status"] == "unsupported" and
                        contract["diagnostic"]["code"] == "function_signature", (label, contract))
            held.append([label, statement, pair])
    pin = fingerprint(held)
    require(len(held) == 33 and pin == GUARDS, ("changed controls", len(held), pin))
    return held


def check(i, statement, pair, namespace, native):
    plan = i in (300, 301)
    contract, checked = pair[0]
    verify(contract, native, statement)
    require(contract["profile"] == (EXPLAIN if plan else PROFILE) and
            contract.get("explainedProfile") == (PROFILE if plan else None) and
            contract["catalogUnchanged"] and contract["externalConditions"] and
            contract["procedureOid"] == 1574 and contract["sequenceRelation"] == [namespace, "ts1" if i == 401 else "testseq"]
            and contract["sequenceSite"] == ("predicate" if i == 401 else "target")
            and contract["outputCollations"] == (["default"] if plan else [None]*len(native[1]))
            and all(c["nullable"] == (not plan) for c in contract["outputColumns"])
            and not {"outputSequenceState", "outputCatalog", "sequenceValue"}.intersection(contract)
            and checked == dict(contract, status="checked", assurance="executable",
                                evidence="checker-acceptance", typePrecision="family"),
            (i, statement, contract, checked))


def replay(binary, path, schemas, rows, native, baseline):
    signature = digest(binary)
    results = {}
    statements = [r["sql"] for r in rows]
    for state, schema in schemas.items():
        namespace = schema["sequenceState"]["tempNamespace"]
        pairs = paired(binary, path, schema, statements)
        for i, sql, pair, desc in zip(INDICES, statements, pairs, native["descriptors"], strict=True):
            if baseline:
                contract = pair[0][0]
                require(contract["status"] == "unsupported" and
                        contract["diagnostic"]["code"] == "function_signature", (i, state, contract))
            else:
                check(i, sql, pair, namespace, desc)
        results[state] = pairs
    require(results["fresh"] == results["exhausted"], "counter-dependent static report")
    pin = fingerprint(results)
    require(not baseline or pin == BEFORE, ("changed prior reports", pin))
    held = unchanged(binary, path, schemas["fresh"], rows)
    require(digest(binary) == signature, "parser changed during replay")
    count = len(held) + len(INDICES)*len(schemas)
    return dict(binarySha256=signature, reportsSha256=pin, controlsSha256=fingerprint(held),
                controls=Counter(p[0][0]["status"] for _, _, p in held),
                installed={key: Counter(pair[0][0]["status"] for pair in group) for key, group in results.items()},
                directAssuranceChecks=4*count, typedChecks=2*count)


def run(args, path):
    tables, ddl, rows = inputs(args.vendored_report)
    syntax(args.binary, path, tables, ddl, rows)
    schemas, observations = native(args.local_bin, tables, ddl, rows)
    result = dict(postgresCommit=COMMIT, serverVersion=160015, postgresSha256=digest(args.local_bin / "postgres"),
                  driverSha256=digest(Path(__file__)), schemaSha256=INPUT_SHA, statementsSha256=QUERIES,
                  explainSha256=PLANS, formsSha256=FORMS, syntaxSha256=SYNTAX, nativeSha256=NATIVE,
                  native=observations, declarations=ddl, indices=INDICES, sites=[r["locations"][0][:2] for r in rows],
                  sequenceStates={key: schema["sequenceState"] for key, schema in schemas.items()},
                  nativeDescriptions=32, nativePlans=8, runtimeQueries=14,
                  priorReportsSha256=BEFORE, baselineOnly=args.baseline_only)
    if args.prior_binary:
        syntax(args.prior_binary, path, tables, ddl, rows)
        result["prior"] = replay(args.prior_binary, path, schemas, rows, observations, True)
    result.update(replay(args.binary, path, schemas, rows, observations, args.baseline_only))
    return result


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--vendored-report", type=Path, required=True)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--prior-binary", type=Path)
    mode.add_argument("--baseline-only", action="store_true")
    cli.add_argument("--report-json", type=Path)
    args = cli.parse_args()
    with TemporaryDirectory() as tmp:
        result = run(args, Path(tmp) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Supplied sequence references", result["installed"], "controls", result["controls"])


if __name__ == "__main__":
    main()
