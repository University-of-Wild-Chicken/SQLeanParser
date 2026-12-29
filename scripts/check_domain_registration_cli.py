#!/usr/bin/env python3
"""Check registration, independent of invocation, for a supplied public domain."""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_nominal_invocation_cli as calls
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

PRIOR_BINARY = "973744e61ffb383b1c96f7544c5bb7d7be189d328f29e1981b6bf8f959e6e82e"
PRIOR = "0863cf2021e74a310bc79011649df2c3a1c61ce2ad8de11a08873df3464ffb57"
FORMS = ("source", "canonical")


def inputs():
    rows, cases = calls.population(), list(calls.contexts())
    require(fingerprint(cases) == calls.CONTEXTS, "changed setup or invocation")
    pairs = [(i, e, s) for i, e, s in cases if i in calls.DOMAINS and i != 72]
    require(len(pairs) == 19, "changed domain coverage")
    return rows, pairs


def boundaries(binary, path, rows, cases):
    out = []
    for i in sorted({i for i, _, _ in cases}):
        env = next(e for j, e, _ in cases if j == i)
        binding = env["plpgsqlLocalBinding"]
        args = env["routineInvocationArguments"]
        variants = {
            "no-tables": {k: v for k, v in env.items() if k != "tables"},
            "other-relation": dict(env, tables=[calls.descriptor("extra_t", [("c", "integer")])]),
            "parameters": dict(env, rawModeVariables=["x"]),
            "extra-field": dict(env, plpgsqlLocalBinding=dict(binding, extra=1)),
            "default": dict(env, plpgsqlLocalBinding=dict(binding, default="1")),
            "layers": dict(env, plpgsqlLocalBinding=dict(binding, layers=[*binding["layers"], "inner_type"])),
            "mask": dict(env, routineInvocationNulls=[v is not None for v in args]),
            "argument": dict(env, routineInvocationArguments=[False] * len(args)),
        }
        if i == 54:
            extra = dict(env, plpgsqlLocalBinding=dict(binding, checks=["VALUE > 0"]))
            variants["disallowed-input"] = dict(extra, routineInvocationArguments=[0])
        texts = [rows[i][k] for k in FORMS]
        for label, ctx in variants.items():
            for stmt in typed(binary, path, texts, ctx):
                require("domainRegistration" not in stmt["static"], ("unjustified domain", i, label))
                out.append([i, label, ctx, stmt])
    return out


def observe(db, text, env, ddl):
    binding = env["plpgsqlLocalBinding"]
    name, = binding["layers"]
    with db.transaction(force_rollback=True):
        db.execute(ddl, prepare=True)
        domain = db.execute("""
            SELECT t.oid,t.typbasetype,t.typtypmod,t.typnotnull,t.typdefault,a.typname,
                   (SELECT array_agg(pg_get_constraintdef(oid)) FROM pg_constraint WHERE contypid=t.oid)
            FROM pg_type t JOIN pg_type a ON a.oid=t.typarray AND a.typelem=t.oid
            WHERE t.typnamespace='public'::regnamespace AND t.typname=%s
              AND t.typtype='d' AND a.typnamespace=t.typnamespace
            """, (name,)).fetchone()
        checks = ["CHECK ((VALUE > 0))"] if binding["checks"] else None
        require(domain and domain[1:] == (binding["baseOid"], -1, False, None, "_" + name, checks), domain)
        tag = db.execute(text, prepare=True).statusmessage
        require(tag == "CREATE FUNCTION", tag)
        record, = db.execute("""
            SELECT p.proname,p.proargtypes::oid[],p.prorettype,p.proretset,p.proisstrict,
                   p.provolatile,l.lanname,p.prosrc
            FROM pg_proc p JOIN pg_language l ON l.oid=p.prolang
            WHERE p.pronamespace='public'::regnamespace AND p.prokind='f'
            """).fetchall()
        fn, args, ret, returns_set, strict, volatility, lang, body = record
        require(args == [domain[0]] * len(env["routineInvocationArguments"]) and lang == "plpgsql", record)
        qualified = "public." + name
        result = qualified if ret == domain[0] else ret
        return dict(schema="public", name=fn, arguments=[qualified] * len(args), result=result,
                    returnsSet=returns_set, strict=strict, volatility=volatility, language=lang,
                    domain=binding, arrayName=domain[5], compiled=True, stockSqlstate="42704"), sha(body)


def native(bins, rows, cases):
    import psycopg
    observations = []
    with local_cluster(bins) as db:
        require(db.execute("""SELECT current_setting('check_function_bodies')='on'
                    AND current_schemas(true)=ARRAY['pg_catalog','public']::name[]
                    AND current_setting('server_encoding')='UTF8'""").fetchone() == (True,), "wrong catalog")
        for i in sorted({i for i, _, _ in cases}):
            for form in FORMS:
                try:
                    with db.transaction(force_rollback=True):
                        db.execute(rows[i][form], prepare=True)
                except psycopg.Error as exc:
                    require(exc.sqlstate == "42704", ("stock registration", i, form, exc))
                else:
                    raise AssertionError(("stock registration succeeded", i, form))
        for i, env, ddl in cases:
            for form in FORMS:
                observations.append([i, form, *observe(db, rows[i][form], env, ddl)])
    return observations


NATIVE = "14c7a363e4fcb445369076053508d60eede535c62fe319b7b0956ca499114435"
BOUNDARIES = "a1d75ef0b11922832c404fcfb8264fa6042ebf72471e767624841b35f99ef453"


def run(opts, path):
    binary = opts.binary.resolve()
    before = digest(binary)
    rows, cases = inputs()
    expected = native(opts.local_bin, rows, cases)
    require(fingerprint(expected) == NATIVE, "changed native catalog, code or signature")
    controls = boundaries(binary, path, rows, cases)
    require(len(controls) == 82 and fingerprint(controls) == BOUNDARIES, "other supplied profile changed")
    prior, current = [], []
    states = Counter()
    for i, env, ddl in cases:
        texts = [rows[i][k] for k in FORMS]
        for form, item in zip(FORMS, typed(binary, path, texts, env), strict=True):
            key, spelling, registration, _ = expected[len(current)]
            require((i, form) == (key, spelling), (key, spelling))
            creation = dict(item["static"])
            body = creation.pop("bodyAssurance")
            calls.require_registration(i, creation)
            require(fingerprint(creation["domainRegistration"]) == fingerprint(registration),
                    ("pg_proc disagreement", i, form, creation, registration))
            require(all(t in " ".join(creation["externalConditions"]) for t in
                        ("16.15", "check_function_bodies on", "pg_catalog, public", "already exists", "symbolic")),
                    ("missing installation conditions", i, creation))
            calls.tiers(binary, path, item["source"], dict(body, creationAssurance=creation))
            states[body["nominalInvocation"]["sqlstate"]] += 1
            current.append([i, form, item])
            old = dict(calls.previous_creation(creation), bodyAssurance=body)
            prior.append([i, form, dict(item, static=old)])
    require(fingerprint(prior) == PRIOR, "changed invocation, prior registration, AST or canonical")
    require(states == {"00000": 32, "22003": 4, "23514": 2}, states)
    # Alternate two independent installations for each declaration in a
    # single request. A relation in the second context must prevent reuse.
    snapshots, texts = [], []
    for i, env, _ in cases:
        rich = dict(env, tables=[calls.descriptor("extra_t", [("c", "integer")])])
        for form in FORMS:
            texts.extend([rows[i][form]] * 2)
            snapshots.extend([env, rich])
    scoped = typed(binary, path, texts, dict(statementContexts=snapshots))
    for (_, _, item), exact, rich in zip(current, scoped[::2], scoped[1::2], strict=True):
        require(fingerprint(item["static"]) == fingerprint(exact["static"])
                and rich["static"]["status"] == "unsupported"
                and rich["static"]["diagnostic"]["code"] == "plpgsql.creation_catalog"
                and "domainRegistration" not in rich["static"], ("cross-statement snapshot leak", rich))
    require(digest(binary) == before, "binary changed during replay")
    return dict(binarySha256=before, driverSha256=digest(Path(__file__)), priorBinarySha256=PRIOR_BINARY,
                postgresSha256=digest(opts.local_bin / "postgres"), serverVersion=160015,
                inputsSha256=calls.INPUTS, contextsSha256=calls.CONTEXTS, nativeSha256=NATIVE,
                priorSha256=PRIOR, boundariesSha256=BOUNDARIES, decisionsSha256=fingerprint(current),
                contexts=len(cases), registrations=len(current), stockRefusals=2*len({i for i, _, _ in cases}),
                scopedReports=len(scoped), boundaryReports=len(controls), assuranceChecks=2*len(current),
                retainedInvocationStates=states)


if __name__ == "__main__":
    args = arguments()
    with TemporaryDirectory() as tmp:
        report = run(args, Path(tmp) / "schema.json")
    if args.report_json:
        args.report_json.parent.mkdir(exist_ok=True, parents=True)
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["registrations"], "domain registrations,", report["stockRefusals"], "stock refusals,",
          report["boundaryReports"], "unchanged controls,", report["assuranceChecks"], "assurance checks")
