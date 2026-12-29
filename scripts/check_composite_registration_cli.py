#!/usr/bin/env python3
"""Compare table and standalone composite installations with private PostgreSQL 16.15."""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_plpgsql_composite_arithmetic_cli as mixed
import check_plpgsql_composite_transfer_cli as simple
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_language_routines_cli import PROC_ROW
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

INPUTS = "c5cf15bd68871306f5b4428c936f9c15dcf95409a3b9315286b24dc50adc5843"
NATIVE = "789fa25779e817b62181783573c1b94f2524d554af6444949e0420cade115330"
PRIOR = "c4e7f84847f2fea1eba6ff13c46dc8c476707bf35a8f20ef7746c2ea2d35dedb"
GUARDS = "19a354da8d401a8ed9516d6f670d41156c69064a9346e4877419ed11b59cd104"
PRIOR_BINARY = "8a8a5cdbcd380c96498a50305ced61648531d22129bdb8c0488294d0213491ef"


def layouts(op):
    # Keep these two regression populations distinct. They share four
    # declaration pairs but supply different field layouts and values.
    for fields in mixed.layouts(op):
        table = fields[0][0] in ("count", "commentary")
        yield "mixed", table, fields, list(mixed.arguments(op, fields))
    if op == "compare":
        yield "simple", False, [("f1", "integer")], list(simple.calls(op, False))
    else:
        fields = [("total", "bigint"), ("count", "bigint")]
        for reverse in (False, True):
            yield "simple", False, fields[::-1] if reverse else fields, list(simple.calls(op, reverse))


def fixtures(binary):
    for src, line, *forms in simple.programs(binary):
        fn, op = simple.PROGRAMS[Path(src).name, line]
        typ = "check_con_tbl" if op == "compare" else "avg_state"
        for family, table, fields, values in layouts(op):
            ddl = "CREATE TABLE " + typ if table else "CREATE TYPE " + typ + " AS"
            ddl += " (" + ",".join(n + " " + t for n, t in fields) + ")"
            schemas = [mixed.snapshot(typ, fields, value, table) for value in values]
            yield dict(family=family, forms=forms, function=fn, operation=op, target=typ, table=table,
                       setup=ddl, schemas=schemas)


def observe(db, case, text):
    with db.transaction(force_rollback=True):
        db.execute(case["setup"], prepare=True)
        (name, oid, arr, rel, kind), = db.execute("""
            SELECT t.typname,t.oid,a.oid,c.oid,c.relkind FROM pg_type t
            JOIN pg_class c ON c.oid=t.typrelid AND c.reltype=t.oid
            JOIN pg_type a ON t.typarray=a.oid AND a.typelem=t.oid AND a.typname='_'||t.typname
            WHERE t.typtype='c' AND t.typnamespace='public'::regnamespace
              AND c.relnamespace=t.typnamespace AND a.typnamespace=t.typnamespace
        """).fetchall()
        attrs = db.execute("""
            SELECT attname,atttypid,atttypmod,attcollation=typcollation FROM pg_attribute
            JOIN pg_type ON atttypid=pg_type.oid WHERE attrelid=%s AND attnum>0 ORDER BY attnum
        """, (rel,)).fetchall()
        require(name == case["target"] and kind == ("r" if case["table"] else "c")
                and oid != arr and min(oid, arr) >= 16384 and attrs
                and all(mod == -1 and same for _, _, mod, same in attrs), (name, attrs))
        desc = dict(schema="public", name=name, kind="table" if kind == "r" else "composite",
                    typeOid=17000, arrayOid=17001, attributes=[dict(name=n, typeOid=t) for n, t, _, _ in attrs])
        require(db.execute(text, prepare=True).statusmessage == "CREATE FUNCTION", text)
        (proc,), = db.execute(PROC_ROW + " WHERE n.nspname='public'").fetchall()
        require(proc["args"][0] == oid and proc["name"] == case["function"], proc)
        proc["args"][0] = 17000
        if proc["result"] == oid:
            proc["result"] = 17000
        body = proc.pop("source")
        validator, = db.execute("""SELECT lanvalidator::oid FROM pg_language
            WHERE lanname='plpgsql' AND oid=%s""", (proc["language"],)).fetchone()
        registration = dict(descriptor=desc, function=proc, operation=case["operation"], stockSqlstate="42704",
                            compiled=True, replaceRequested=text.upper().startswith("CREATE OR REPLACE"),
                            validator=validator)
        calls = [simple.native(db, case["function"], name, env["routineInvocationArguments"])
                 for env in case["schemas"]]
        return registration, calls, sha(body)


def native(bins, cases):
    import psycopg
    observations = []
    with local_cluster(bins.resolve()) as db:
        require(db.execute("""
            SELECT current_database()='postgres' AND current_user='sqlean_test'
             AND current_setting('server_version_num')='160015'
             AND current_setting('server_encoding')='UTF8' AND current_setting('check_function_bodies')='on'
             AND current_schemas(true)=ARRAY['pg_catalog','public']::name[] AND pg_my_temp_schema()=0
             AND NOT EXISTS(SELECT FROM pg_type WHERE typnamespace='public'::regnamespace)
        """).fetchone() == (True,), "wrong cluster profile")
        for text in dict.fromkeys(s for case in cases for s in case["forms"]):
            try:
                with db.transaction(force_rollback=True):
                    db.execute(text, prepare=True)
            except psycopg.Error as exc:
                require(exc.sqlstate == "42704", (text, exc.sqlstate))
            else:
                raise AssertionError(("missing type unexpectedly resolved", text))
        for case in cases:
            a, b = [observe(db, case, text) for text in case["forms"]]
            require(a[:2] == b[:2], ("different native spellings", case, a[0], b[0]))
            observations.append((a[0], a[1], a[2], b[2]))
    return observations


def replay(binary, path, case, schemas):
    texts = case["forms"] * len(schemas)
    environments = [schema for schema in schemas for _ in range(2)]
    return typed(binary, path, texts, dict(statementContexts=environments))


def controls(binary, path, cases):
    results = []
    for op in ("divide", "accumulate", "narrow", "compare"):
        for table in (False, True):
            case = next(c for c in cases if c["operation"] == op and c["table"] == table)
            env = case["schemas"][0]
            key = "tables" if table else "plpgsqlCompositeTypes"
            row, = env[key]
            cols = row["columns"]
            variants = [
                dict(env, extra=True), dict(env, rawModeVariables=[]),
                dict(env, routineInvocationArguments=[]), dict(env, routineInvocationNulls=[]),
                dict(env, routineInvocationNulls=[False] * len(env["routineInvocationArguments"])),
                dict(env, **{key: [dict(row, schema="private")]}),
                dict(env, **{key: [dict(row, exposeUnqualified=False)]}),
                dict(env, **{key: [dict(row, name="wrong_relation")]}),
                dict(env, **{key: [dict(row, columns=[dict(cols[0], nullable=True), *cols[1:]])]}),
                dict(env, **{key: [row, dict(row, name="extra_relation")]}),
                dict(env, tables=[row], plpgsqlCompositeTypes=[row]),
            ]
            for item in replay(binary, path, case, variants):
                require("compositeRegistration" not in item["static"], ("unjustified registration", item))
                results.append(item["static"])
    return results


def compare(case, env, item, registration, outcome):
    create = item["static"].copy()
    body = create.pop("bodyAssurance")
    simple.registration(create, env, case["operation"], "contract")
    assumptions = " ".join(create["externalConditions"])
    require(all(word in assumptions for word in ("16.15", "pg_catalog, public", "check_function_bodies on",
                                                  "physical order", "symbolic", "No prior function")), assumptions)
    expected = dict(assurance="declarative", profile="sqlean-pg16-language-routines-v0.1", stage="plpgsql-creation",
                    status="valid", evidence="declarative-derivation", typePrecision="exact",
                    outputColumns=[], outputCollations=[], externalConditions=create["externalConditions"],
                    priorDiagnostic=create["priorDiagnostic"], compositeRegistration=registration)
    require(fingerprint(expected) == fingerprint(create), ("wrong catalog projection", expected, create))
    names = [attr["name"] for attr in registration["descriptor"]["attributes"]]
    call = dict(type=case["target"], operation=case["operation"], columns=names, **outcome)
    state = outcome["sqlstate"]
    require(body["stage"] == "plpgsql-body" and fingerprint(body["compositeInvocation"]) == fingerprint(call)
            and body["status"] == ("valid" if state == "00000" else "invalid") and
            body.get("diagnostic", {}).get("code") == (None if state == "00000" else "postgresql." + state),
            (case["function"], env, call, body))
    # Only the old creation deferral may have changed. The prior digest
    # also covers every invocation, its conditions, the AST and source spans.
    old = dict(profile=create["profile"], assurance=create["assurance"], stage=create["stage"],
               status="unsupported", evidence="none", diagnostic=create["priorDiagnostic"], bodyAssurance=body)
    return dict(item, static=old)


def direct(binary, path, form, env, item):
    path.write_text(json.dumps(env))
    command = item["static"].copy()
    body = command.pop("bodyAssurance")
    checked = dict(body, assurance="executable", status="rejected")
    if body["status"] == "valid":
        checked.update(status="checked", evidence="checker-acceptance", typePrecision="family")
    checked["creationAssurance"] = dict(command, assurance="executable", status="checked",
                                        evidence="checker-acceptance", typePrecision="family")
    for tier, expected in (("contract", dict(body, creationAssurance=command)), ("checked", checked)):
        got = assurance(binary, form, tier, path)
        require(fingerprint(got) == fingerprint(expected), ("wrong assurance tier", form, tier, got, expected))


def run(args, path):
    binary = args.binary.resolve()
    before = digest(binary)
    cases = list(fixtures(binary))
    inputs = {(c["forms"][0], fingerprint(env)) for c in cases for env in c["schemas"]}
    require(len(cases) == 66 and len(inputs) == 852 and fingerprint(cases) == INPUTS,
            "changed composite declaration, DDL or caller")
    guards = controls(binary, path, cases)
    require(fingerprint(guards) == GUARDS, "guard reports changed")
    observations = native(args.local_bin, cases)
    require(fingerprint(observations) == NATIVE, "native signatures, bodies or calls changed")
    prior, current, states, kinds, operations = [], [], Counter(), Counter(), Counter()
    for case, (registration, outcomes, _, _) in zip(cases, observations, strict=True):
        docs = replay(binary, path, case, case["schemas"])
        # Sample both tiers and both spellings for each installation. The
        # older two drivers also compare these tiers for every caller.
        selected = next((i for i, o in enumerate(outcomes) if o["sqlstate"] != "00000"), 0)
        for i, (env, obs, a, b) in enumerate(zip(case["schemas"], outcomes, docs[::2], docs[1::2], strict=True)):
            require(a["static"] == b["static"] and a["ast"] == b["ast"] and
                    a["canonical"] == b["canonical"] == case["forms"][1], ("spelling disagreement", case["function"]))
            for form, doc in zip(case["forms"], (a, b), strict=True):
                prior.append(compare(case, env, doc, registration, obs))
                if i == selected:
                    direct(binary, path, form, env, doc)
            states[obs["sqlstate"]] += 1
            kinds[registration["descriptor"]["kind"]] += 1
            operations[case["operation"]] += 1
            current.append(a["static"])
    require(fingerprint(prior) == PRIOR and digest(binary) == before, "prior reports or executable changed")
    return dict(binarySha256=before, driverSha256=digest(Path(__file__)), priorBinarySha256=PRIOR_BINARY,
                postgresSha256=digest(args.local_bin / "postgres"), serverVersion=160015,
                inputsSha256=INPUTS, nativeSha256=NATIVE, priorSha256=PRIOR, guardsSha256=GUARDS,
                decisionsSha256=fingerprint(current), pairs=len(simple.PROGRAMS), layouts=len(cases),
                nativeRegistrations=len(cases)*2, nativeCalls=len(prior), stockRefusals=len(simple.PROGRAMS)*2,
                contexts=len(inputs), registrations=len(current), kinds=kinds, operations=operations,
                invocationStates=states, guardReports=len(guards), assuranceChecks=len(cases)*4)


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as tmp:
        report = run(opts, Path(tmp) / "schema.json")
    if opts.report_json:
        opts.report_json.parent.mkdir(exist_ok=True, parents=True)
        opts.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["registrations"], "composite registrations,", report["invocationStates"],
          report["guardReports"], "unchanged guards,", report["assuranceChecks"], "assurance checks")
