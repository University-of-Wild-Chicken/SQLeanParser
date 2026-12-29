#!/usr/bin/env python3
"""PostgreSQL 16.15 PL/pgSQL calls with explicit named domain or row bindings.

Fresh registration and the supplied invocation are checked independently.
Each reviewed source and canonical declaration runs in its own private
transaction with the same domain, composite, or table installed first.
"""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

BASE = Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37/2026-12-28-routine-entry"
INDEX = "9de5979b3e53a406a0136a423663c5d127bbc8d670e7fce5b79d9fe149848cdb"
PRIOR_BINARY = "05c0bab59f220e2e5fa790526534d72dba8a21650c98e0cee2a0e8ed8512ce5f"
INPUTS = "e1dc1bed977a2704095bcbbfd48f666523906b41b4558e11f93cedfaff5097fc"
IDS = (19, 25, 36, 50, 51, 54, 67, 72, 74)
DOMAINS = {36: ("myint", 23), 51: ("hue", 25), 54: ("metric", 23),
           67: ("weight", 21), 72: ("unknown_local", 21), 74: ("myint", 23)}
TYPES = {21: "smallint", 23: "integer", 25: "text"}
CALLS = {
    19: "SELECT * FROM public.other_conflict()",
    25: "SELECT public.rate(ROW(%s,%s)::measurement)",
    36: "SELECT public.myinteq(%s::myint,%s::myint)",
    50: "SELECT * FROM public.other_pair()",
    51: "SELECT public.paint(%s::hue)",
    54: "SELECT public.target_count(%s::metric)",
    67: "SELECT public.adjust(%s::weight)",
    74: "SELECT public.myinteq(%s::myint,%s::myint)",
}


def population():
    path = BASE / "open-statements.json"
    require(digest(path) == INDEX, "changed invocation inventory")
    index = json.loads(path.read_bytes())
    rows = {i: index["records"][i] for i in IDS}
    pairs = [(i, r["source"], r["canonical"]) for i, r in rows.items()]
    require(index["binarySha256"] == PRIOR_BINARY and fingerprint(pairs) == INPUTS,
            "unreviewed function bodies or prior parser")
    for i, r in rows.items():
        reason = "plpgsql_local_type" if i == 72 else "routine_plpgsql_arguments" if i in (19, 50) else "routine_signature"
        require(sha(r["source"]) == r["statementSha256"] and r["open"] == {"fresh.bodyInvocation": reason},
                ("changed invocation obligation", i))
    return rows


def descriptor(name, columns):
    return dict(name=name, schema="public", exposeUnqualified=True, columns=[dict(name=n, type=t) for n, t in columns])


def contexts():
    # Earlier row invocations stay on their existing rules. The first
    # source is an ordinary table, the other two are standalone composites.
    yield 19, dict(tables=[descriptor("other_result", [("left_key", "bigint"), ("right_key", "bigint")])],
                   routineInvocationArguments=[]), "CREATE TABLE other_result(left_key bigint, right_key bigint)"
    for args in ([12, 3], [12, 0]):
        yield 25, dict(tables=[], routineInvocationArguments=[args], plpgsqlCompositeTypes=[
            descriptor("measurement", [("distance", "integer"), ("duration", "integer")])]), \
            "CREATE TYPE measurement AS (distance integer, duration integer)"
    yield 50, dict(tables=[], routineInvocationArguments=[], plpgsqlCompositeTypes=[
        descriptor("pair_result", [("x", "integer"), ("y", "varchar")])]), "CREATE TYPE pair_result AS (x int,y varchar)"
    # Repeated definitions from independent source inventories are kept
    # separate and exercised at different points of the input space.
    values = {
        36: [[None, None], [1, 2], [None, 8], [8, 8]],
        51: [[None], [""], ["λ"]],
        54: [[11], [None]],
        67: [[None], [10], [-32765], [-32762], [-32761], [32767]],
        72: [None],
        74: [[-2147483648, 2147483647], [7, None], [-2, -2]],
    }
    for i, (name, oid) in DOMAINS.items():
        desc = dict(schema="public", layers=[name], baseOid=oid, typmod=-1, notNull=False, checks=[], default=None)
        ddl = f"CREATE DOMAIN {name} AS {TYPES[oid]}"
        for n, args in enumerate(values[i]):
            env = dict(tables=[], plpgsqlLocalBinding=desc)
            if args is not None:
                env["routineInvocationArguments"] = args
                if n % 2:
                    env["routineInvocationNulls"] = [arg is None for arg in args]
            yield i, env, ddl
        if i == 54:
            yield i, dict(tables=[], plpgsqlLocalBinding=dict(desc, checks=["VALUE > 0"]),
                          routineInvocationArguments=[11]), ddl + " CHECK (VALUE > 0)"


def native(db, text, i, env, setup):
    import psycopg
    with db.transaction(force_rollback=True):
        db.execute(setup, prepare=True)
        if i in DOMAINS:
            name, base_oid = DOMAINS[i]
            actual = db.execute("""SELECT typbasetype,typtypmod,typnotnull,typdefault,
                (SELECT count(*) FROM pg_constraint WHERE contypid=t.oid)
                FROM pg_type t WHERE typnamespace='public'::regnamespace AND typname=%s AND typtype='d'""",
                                (name,)).fetchone()
            expect = (base_oid, -1, False, None, len(env["plpgsqlLocalBinding"]["checks"]))
            require(actual == expect, ("native type", i, actual))
        tag = db.execute(text, prepare=True).statusmessage
        if i == 72:
            require(tag == "DO", tag)
            return "00000", None, None
        require(tag == "CREATE FUNCTION", (i, tag))
        args = env["routineInvocationArguments"]
        if i == 25:
            args, = args
        try:
            rows = db.execute(CALLS[i], args or None, prepare=True).fetchall()
        except psycopg.Error as exc:
            ctx = exc.diag.context or ""
            if "at GET DIAGNOSTICS" in ctx:
                phase = "get-diagnostics"
            elif "at assignment" in ctx:
                phase = "assignment"
            elif "casting return value" in ctx:
                phase = "return"
            else:
                require(i in (19, 25), ("unreviewed runtime error", i, exc.sqlstate, ctx))
                phase = "row-query" if i == 19 else "division"
            return exc.sqlstate, None, phase
        if i == 50:
            return "00000", [list(row) for row in rows], None
        (value,), = rows
        if i == 54:
            require(value == "", ("void result", value))
            value = None
        return "00000", value, None


def observations(bins, rows, cases):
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
            a, b = [native(db, rows[i][form], i, env, setup) for form in ("source", "canonical")]
            require(a == b, ("native spelling disagreement", i, a, b))
            result.append([i, a])
    return result


def controls(cases):
    """Bindings with incompatible types, omitted data or inconsistent masks, plus older decided bindings."""
    for i in DOMAINS:
        env = next(e for j, e, _ in cases if i == j)
        binding = env["plpgsqlLocalBinding"]
        yield i, dict(env, plpgsqlLocalBinding=dict(binding, layers=["another"])), "other-name"
        yield i, dict(env, plpgsqlLocalBinding=dict(binding, typmod=3)), "modifier"
        yield i, dict(env, plpgsqlLocalBinding=dict(binding, schema="other")), "other-schema"
        yield i, dict(env, extra=True), "unknown-field"
        if i == 72:
            yield i, dict(env, routineInvocationArguments=[]), "inline-arguments"
        else:
            yield i, dict(tables=[], plpgsqlLocalBinding=binding), "arguments-omitted"
            yield i, dict(env, routineInvocationArguments=[]), "arity"
            yield i, dict(env, routineInvocationNulls=[]), "null-mask"
            yield i, dict(env, routineInvocationArguments=[False] * len(env["routineInvocationArguments"])), "shape"
        if i in (36, 74):
            prior = dict(tables=[], plpgsqlScalarInput=dict(type="myint", representation="binary-int4"),
                         routineInvocationArguments=[1, 1])
        elif i == 51:
            prior = dict(tables=[], plpgsqlScalarInput=dict(type="hue", representation="enum", labels=["red", "blue"]),
                         routineInvocationArguments=["blue"])
        elif i in (67, 72):
            prior = dict(env, plpgsqlLocalBinding=dict(binding, baseOid=23))
        else:
            continue
        yield i, prior, "earlier"


def guard_reports(binary, path, rows, cases):
    kept = []
    for mode, schema in (("fresh", None), ("explicit", dict(tables=[]))):
        for form in ("source", "canonical"):
            items = typed(binary, path, [r[form] for r in rows.values()], schema)
            for (i, r), item in zip(rows.items(), items, strict=True):
                require(fingerprint(item["ast"]) == r["astSha256"], ("guard AST", i, mode))
                answer = item["static"]
                require("nominalInvocation" not in answer.get("bodyAssurance", answer),
                        ("invented caller binding", i, mode))
                require("domainRegistration" not in answer and "rowRegistration" not in answer,
                        ("call must not certify creation", i, mode, answer))
                kept.append([mode, form, i, answer])
    for i, env, name in controls(cases):
        pair = [rows[i][form] for form in ("source", "canonical")]
        for item in typed(binary, path, pair, env):
            answer = item["static"]
            body = answer.get("bodyAssurance", answer)
            require("nominalInvocation" not in body and (name != "earlier" or body["status"] == "valid"),
                    ("changing another call", i, name, body))
            kept.append([name, i, answer])
    return kept


def require_registration(i, creation):
    key = "domainRegistration" if i in DOMAINS else "rowRegistration"
    require(creation["stage"] == "plpgsql-creation" and creation["status"] == "valid"
            and creation["assurance"] == "declarative" and creation["evidence"] == "declarative-derivation"
            and creation["profile"] == "sqlean-pg16-language-routines-v0.1" and creation["typePrecision"] == "exact"
            and creation["outputColumns"] == creation["outputCollations"] == []
            and {"domainRegistration", "rowRegistration"} & creation.keys() == {key}
            and creation["priorDiagnostic"]["code"] == "plpgsql.creation_catalog"
            and creation[key]["compiled"] is True and creation[key]["stockSqlstate"] == "42704"
            and "diagnostic" not in creation and creation["externalConditions"], ("registration", i, creation))


def previous_creation(creation):
    return dict(profile=creation["profile"], assurance=creation["assurance"], stage=creation["stage"],
                status="unsupported", evidence="none", diagnostic=creation["priorDiagnostic"])


def public_cases(binary, path, rows, cases):
    for i, env, _ in cases:
        row = rows[i]
        pair = [row[k] for k in ("source", "canonical")]
        a, b = typed(binary, path, pair, env)
        require(a["ast"] == b["ast"] and fingerprint(a["ast"]) == row["astSha256"]
                and a["canonical"] == b["canonical"] == row["canonical"], ("invocation AST drift", i))
        for doc in (a, b):
            answer = doc["static"]
            contract = {k: v for k, v in answer.items() if k != "inlineCompilation"}
            body = contract.pop("bodyAssurance", None)
            if i != 72:
                require(body, ("missing invocation", i))
                require_registration(i, contract)
                contract = dict(body, creationAssurance=contract)
            yield i, doc["source"], contract


def previous(i, doc):
    if "creationAssurance" in doc:
        doc = dict(doc, creationAssurance=previous_creation(doc["creationAssurance"]))
    if i not in DOMAINS or "nominalInvocation" not in doc:
        return doc
    kept = {k: doc[k] for k in ("profile", "assurance", "stage", "creationAssurance") if k in doc}
    return dict(kept, status="unsupported", diagnostic=doc["priorDiagnostic"], evidence="none")


CONTEXTS = "4fdc1799e053ecc3d50d5f888b99a55ed0f3a52fa67baae8ca8ce4497935960a"
NATIVE = "83a35ac10af88e91b7f93e54a1754b86dd7c2438403507a464efb7a98f33c3cd"
RETAINED = "0c3e2379a08c1a5206a2d22a8a269c7d9bcfe947217955c8b0e5a7a751cc6401"
PRIOR = "05c0f9d7f22e13ebd5d1096a7e716bd5954c102d88f95a5219d6fc6a66b30fb6"
RULES = {
    36: dict(operation="integer-equality", bothNull=True, fallback=None),
    51: dict(operation="text-suffix", suffix="?!"),
    54: dict(operation="row-count", variable="v", rowCount=0),
    67: dict(operation="smallint-decrement", initial=4, subtract=[5, 2]),
    72: dict(operation="smallint-local", assigned=0),
    74: dict(operation="integer-equality", bothNull=True, fallback=None),
}


def compare(i, answer, observation):
    state, value, failure = observation
    require(answer["assurance"] == "declarative", answer)
    if state == "00000":
        require(answer["status"] == "valid" and answer["typePrecision"] == "exact"
                and answer["evidence"] == "declarative-derivation" and "diagnostic" not in answer
                and answer["outputColumns"] == answer["outputCollations"] == [], answer)
    else:
        require(answer["status"] == "invalid" and answer["evidence"] == "none"
                and answer["diagnostic"]["code"] == "postgresql." + state
                and not any(k.startswith("output") for k in answer), (i, observation, answer))
    if i not in DOMAINS:
        require("nominalInvocation" not in answer, ("previous call overridden", answer))
        if i == 50:
            require(answer["rowInvocation"]["rows"] == value, answer)
        if i == 25:
            effect = answer["compositeInvocation"]
            require(effect["sqlstate"] == state and effect.get("result") == value, (i, observation, effect))
        return
    name, oid = DOMAINS[i]
    result = dict(RULES[i], type=name, baseOid=oid, sqlstate=state)
    if failure:
        result["failureStage"] = failure
    else:
        result["result"] = value
    assumptions = " ".join(answer["externalConditions"])
    require(fingerprint(answer["nominalInvocation"]) == fingerprint(result)
            and all(t in assumptions for t in ("16.15", "supplied public domain", "evaluated arguments",
                                               "ROW_COUNT starts at zero"))
            and "bodyContext" not in answer, ("nominal invocation", i, result, answer))
    if i == 72:
        require(answer["catalogUnchanged"] and answer["priorDiagnostic"]["code"] == "plpgsql_local_type", answer)
    else:
        require(answer["stage"] == "plpgsql-body" and answer["priorDiagnostic"]["code"] == "routine_signature", answer)


def tiers(binary, path, sql, answer):
    checked = dict(answer, assurance="executable", status="rejected")
    if "creationAssurance" in checked:
        checked["creationAssurance"] = dict(checked["creationAssurance"], assurance="executable",
                                            status="checked", evidence="checker-acceptance", typePrecision="family")
    if answer["status"] == "valid":
        checked.update(status="checked", evidence="checker-acceptance", typePrecision="family")
    for tier, expected in (("contract", answer), ("checked", checked)):
        got = assurance(binary, sql, tier, path)
        require(fingerprint(got) == fingerprint(expected), ("assurance disagreement", tier, sql, got, expected))


def run(args, path):
    binary = args.binary.resolve()
    before = digest(binary)
    rows, cases = population(), list(contexts())
    require(len(cases) == 24 and fingerprint(cases) == CONTEXTS, "changed invocation fixtures")
    observed = observations(args.local_bin, rows, cases)
    require(fingerprint(observed) == NATIVE, ("changed PostgreSQL observations", observed))
    kept = guard_reports(binary, path, rows, cases)
    require(len(kept) == 136 and fingerprint(kept) == RETAINED, "earlier binding or fresh decision changed")
    prior, current = [], []
    expected = [item for item in observed for _ in range(2)]
    # public_cases leaves this particular call's schema at path for direct replay.
    for (key, obs), (i, sql, doc) in zip(expected, public_cases(binary, path, rows, cases), strict=True):
        require(i == key, ("invocation order", i, key))
        compare(i, doc, obs)
        tiers(binary, path, sql, doc)
        current.append([i, sql, doc])
        prior.append([i, sql, previous(i, doc)])
    require(fingerprint(prior) == PRIOR and digest(binary) == before, "prior evidence or binary changed")
    changed = Counter(obs[0] for i, obs in observed if i in DOMAINS)
    require(sum(changed.values()) == 20, changed)
    return dict(binarySha256=before, driverSha256=digest(Path(__file__)), priorBinarySha256=PRIOR_BINARY,
                postgresSha256=digest(args.local_bin / "postgres"), serverVersion=160015,
                inputsSha256=INPUTS, openStatementsSha256=INDEX, contextsSha256=CONTEXTS, nativeSha256=NATIVE,
                priorSha256=PRIOR, guardsSha256=RETAINED, decisionsSha256=fingerprint(current),
                pairs=len(rows), distinctSources=len({r["source"] for r in rows.values()}),
                contexts=len(cases), retainedContexts=4, newContexts=sum(changed.values()), newStates=changed,
                newRecords=len(DOMAINS), changedFreshOrEmpty=0, guardReports=len(kept), assuranceChecks=len(current)*2)


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as tmp:
        report = run(opts, Path(tmp) / "schema.json")
    if opts.report_json:
        opts.report_json.parent.mkdir(exist_ok=True, parents=True)
        opts.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["contexts"], "supplied invocations,", report["newContexts"], "new,", report["assuranceChecks"],
          "assurance checks,", report["guardReports"], "unchanged guard reports")
