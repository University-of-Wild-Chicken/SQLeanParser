#!/usr/bin/env python3
"""Check PL/pgSQL registration with a supplied table or standalone composite.

Replay the reviewed declaration both with and without its type. Compare
catalog identities after validation, then check first use independently.
"""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_nominal_invocation_cli import BASE, contexts, native, population
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

INDEX = BASE.parent / "2026-12-28-invocation-bindings/supplied-invocations.json"
REVIEWED = "15b1b22d21dcf94e33c642e93469b95bcad4dc9995b3e19fa05e75912620b5a2"
SCHEMAS = "c81c56d42e83b13aa484d225566e15e774078c933fcc3e3159e869039a761ac6"
INPUTS = "979606aa35cf9234abe9ac4575409b91bcec69b82a806f8e44c06341a82157d8"
PRIOR = "7b55cc438eb4b95a582afaaf793af1c1a6635a0b8b5b1c581c47fa383d3c1896"
GUARDS = "2a0f1d7708200b0a1d13b53643ce66207107cac1bf30c2f64dc2bbee8870b456"
NATIVE = "2d151ced8cef3a655f43e5cca2f1b2f8afdff07bccf373e179f0f978836fe1a7"
IDS = (19, 25, 50)


def fixtures():
    rows = population()
    cases = [(i, s, ddl) for i, s, ddl in contexts() if i in IDS]
    require(digest(INDEX) == REVIEWED and fingerprint(cases) == SCHEMAS and
            fingerprint([(i, rows[i]["source"], rows[i]["canonical"]) for i, _, _ in cases]) == INPUTS,
            "unreviewed registration input")
    index = json.loads(INDEX.read_bytes())
    records = [r for r in index["records"] if r["recordIndex"] in IDS]
    for rec, (i, env, _) in zip(records, cases, strict=True):
        require(rec["recordIndex"] == i and rec["schema"] == env and
                rec["statementSha256"] == rows[i]["statementSha256"] and
                rec["current"]["registration"] == dict(status="unsupported", reason="plpgsql.creation_catalog"),
                ("different previous registration", i))
    return index["binarySha256"], records, rows, cases


def registration(db, text, setup):
    import psycopg
    # There must be no successful registration in an empty catalog.
    with db.transaction(force_rollback=True):
        try:
            db.execute(text, prepare=True)
        except psycopg.Error as exc:
            require(exc.sqlstate == "42704", (text, exc.sqlstate, exc.diag.message_primary))
        else:
            raise AssertionError(("unexpected fresh acceptance", text))
    with db.transaction(force_rollback=True):
        db.execute(setup, prepare=True)
        require(db.execute(text, prepare=True).statusmessage == "CREATE FUNCTION", text)
        (target, kind, oid, arr, relation), = db.execute("""
            SELECT t.typname,c.relkind,t.oid,a.oid,c.oid FROM pg_type t
            JOIN pg_class c ON c.oid=t.typrelid AND c.reltype=t.oid
            JOIN pg_type a ON t.typarray=a.oid AND a.typelem=t.oid AND a.typname='_'||t.typname
            WHERE t.typtype='c' AND t.typnamespace='public'::regnamespace
              AND c.relnamespace=t.typnamespace AND a.typnamespace=t.typnamespace
        """).fetchall()
        attrs = db.execute("""
            SELECT attname,atttypid,atttypmod,attcollation=typcollation FROM pg_attribute
            JOIN pg_type ON atttypid=pg_type.oid WHERE attrelid=%s AND attnum>0 ORDER BY attnum
        """, (relation,)).fetchall()
        require(arr != oid and min(arr, oid) >= 16384 and attrs and
                all(mod == -1 and same for _, _, mod, same in attrs), (target, attrs))
        # Allocation order is external. Normalize the two freshly checked
        # identities, leaving built-in scalar and validator OIDs untouched.
        desc = dict(schema="public", name=target, kind={"r": "table", "c": "composite"}[kind],
                    typeOid=17000, arrayOid=17001, attributes=[dict(name=n, typeOid=t) for n, t, _, _ in attrs])
        (name, proc_kind, owner, lang, inputs, names, result, many, strict, volatility, parallel,
         validator, source), = db.execute("""
            SELECT proname,prokind,proowner::regrole::text,prolang,proargtypes::oid[],proargnames,
                   prorettype,proretset,proisstrict,provolatile,proparallel,lanvalidator::oid,prosrc
            FROM pg_proc JOIN pg_language ON prolang=pg_language.oid
            WHERE pronamespace='public'::regnamespace AND lanname='plpgsql'
        """).fetchall()
        expected = text.split("$$")[1] if "$$" in text else text.split(" AS '")[1][:-2].replace("''", "'")
        require(source == expected and (oid in inputs or result == oid), (text, source))
        fn = dict(schema="public", name=name, kind=proc_kind, owner=owner, languageOid=lang,
                  inputs=[17000 if t == oid else t for t in inputs], argumentNames=names,
                  result=17000 if result == oid else result, returnsSet=many, strict=strict,
                  volatility=volatility, parallel=parallel)
        return dict(descriptor=desc, function=fn, stockSqlstate="42704", validator=validator, compiled=True)


def observe(bins, rows, cases):
    result = []
    with local_cluster(bins.resolve()) as db:
        require(db.execute("""
            SELECT current_database()='postgres' AND current_user='sqlean_test'
             AND current_setting('server_version_num')='160015'
             AND current_setting('server_encoding')='UTF8' AND current_setting('check_function_bodies')='on'
             AND current_schemas(true)=ARRAY['pg_catalog','public']::name[] AND pg_my_temp_schema()=0
             AND NOT EXISTS(SELECT FROM pg_type WHERE typnamespace='public'::regnamespace)
        """).fetchone() == (True,), "unexpected PL/pgSQL session")
        for i, env, setup in cases:
            a, b = [(registration(db, text, setup), native(db, text, i, env, setup))
                    for text in (rows[i]["source"], rows[i]["canonical"])]
            require(a == b, ("native spelling disagreement", i, a, b))
            result.append(a)
    return result


def exclusions(binary, path, rows, cases):
    reports = []
    for i in IDS:
        env = next(env for j, env, _ in cases if i == j)
        key = "tables" if i == 19 else "plpgsqlCompositeTypes"
        row, = env[key]
        cols = row["columns"]
        others = [
            None, dict(tables=[]), dict(env, rawModeVariables=[]), dict(env, extra=True),
            {k: v for k, v in env.items() if k != "routineInvocationArguments"},
            dict(env, routineInvocationArguments=[[False, 3]] if i == 25 else [0]),
            dict(env, **{key: [dict(row, name="unrelated")]}),
            dict(env, **{key: [dict(row, schema="hidden")]}),
            dict(env, **{key: [dict(row, exposeUnqualified=False)]}),
            dict(env, **{key: [dict(row, columns=[dict(cols[0], nullable=False), cols[1]])]}),
            dict(env, **{key: [row, dict(row, name="extra_type")]}),
            dict(env, tables=[row], plpgsqlCompositeTypes=[row]),
        ]
        pair = [rows[i]["source"], rows[i]["canonical"]]
        for schema in others:
            a, b = [x["static"] for x in typed(binary, path, pair, schema)]
            require(a == b and "rowRegistration" not in a, ("guard", i, schema, a, b))
            reports.append([i, schema, a])
    return reports


def earlier(create, reg, tier):
    executable = tier == "checked"
    assumptions = " ".join(create["externalConditions"])
    require(all(t in assumptions for t in ("16.15", "pg_catalog, public", "table or standalone composite",
                                           "symbolic", "check_function_bodies on", "does not execute")),
            ("registration premises", assumptions))
    expected = dict(profile="sqlean-pg16-language-routines-v0.1", stage="plpgsql-creation",
                    assurance="executable" if executable else "declarative",
                    status="checked" if executable else "valid",
                    evidence="checker-acceptance" if executable else "declarative-derivation",
                    typePrecision="family" if executable else "exact", outputColumns=[], outputCollations=[],
                    priorDiagnostic=create["priorDiagnostic"], rowRegistration=reg,
                    externalConditions=create["externalConditions"])
    require(fingerprint(expected) == fingerprint(create) and
            create["priorDiagnostic"]["code"] == "plpgsql.creation_catalog",
            ("registration mismatch", tier, expected, create))
    return dict(profile=create["profile"], stage=create["stage"], assurance=create["assurance"],
                diagnostic=create["priorDiagnostic"], status="unsupported", evidence="none")


def check(binary, path, i, text, doc, obs):
    reg, (code, value, _) = obs
    create = doc.copy()
    body = create.pop("bodyAssurance")
    require(body["stage"] == "plpgsql-body" and body["status"] == ("valid" if code == "00000" else "invalid")
            and body.get("diagnostic", {}).get("code") == (None if code == "00000" else "postgresql." + code),
            (text, code, body))
    if i == 25:
        call = body["compositeInvocation"]
        require(call["sqlstate"] == code and call.get("result") == value, (text, call, obs))
    if i == 50:
        require(body["rowInvocation"]["rows"] == value, (text, value, body))
    prior = [i, dict(earlier(create, reg, "contract"), bodyAssurance=body)]
    for tier in ("contract", "checked"):
        direct = assurance(binary, text, tier, path)
        registration_doc = direct.pop("creationAssurance")
        if tier == "contract":
            require(registration_doc == create and direct == body, (text, direct, doc))
        else:
            require(registration_doc["externalConditions"] == create["externalConditions"], registration_doc)
        prior.append(dict(direct, creationAssurance=earlier(registration_doc, reg, tier)))
    return prior


def run(args, path):
    binary = args.binary.resolve()
    before = digest(binary)
    stock, records, rows, cases = fixtures()
    guards = exclusions(binary, path, rows, cases)
    require(fingerprint(guards) == GUARDS, "changed registration guard reports")
    observations = observe(args.local_bin, rows, cases)
    require(fingerprint(observations) == NATIVE, ("changed native evidence", observations))
    prior, results = [], []
    for rec, (i, env, _), obs in zip(records, cases, observations, strict=True):
        pair = [rows[i]["source"], rows[i]["canonical"]]
        a, b = typed(binary, path, pair, env)
        require(a["ast"] == b["ast"] and fingerprint(a["ast"]) == rows[i]["astSha256"] and
                a["canonical"] == b["canonical"] == pair[1] and a["static"] == b["static"],
                ("registration spelling disagreement", i, env))
        old, other = [check(binary, path, i, text, item["static"], obs)
                      for text, item in zip(pair, (a, b), strict=True)]
        require(old == other and fingerprint(old[1]) == rec["current"]["staticSha256"],
                ("changed prior report", i, old))
        prior.append(old)
        results.append([i, a["static"]])
    require(fingerprint(prior) == PRIOR and digest(binary) == before, "prior evidence or executable changed")
    return dict(binarySha256=before, driverSha256=digest(Path(__file__)), priorBinarySha256=stock,
                postgresSha256=digest(args.local_bin / "postgres"), serverVersion=160015,
                suppliedInvocationsSha256=REVIEWED, inputsSha256=INPUTS, contextsSha256=SCHEMAS,
                priorSha256=PRIOR, nativeSha256=NATIVE, decisionsSha256=fingerprint(results),
                guardsSha256=GUARDS, guardPairs=len(guards), pairs=len(IDS), contexts=len(cases),
                assuranceChecks=4 * len(cases), newRegistrations=len(results), changedBodyReports=0)


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as tmp:
        report = run(opts, Path(tmp) / "schema.json")
    if opts.report_json:
        opts.report_json.parent.mkdir(exist_ok=True, parents=True)
        opts.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["newRegistrations"], "supplied row registrations,", report["assuranceChecks"],
          "assurance checks,", report["guardPairs"], "unchanged guard pairs")
