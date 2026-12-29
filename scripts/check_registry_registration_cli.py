#!/usr/bin/env python3
"""Check PL/pgSQL installation and independent caller failures against PostgreSQL 16.15."""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_concrete_invocation_cli as calls
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_language_routines_cli import PROC_ROW
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

BASE = calls.BASE.parent / "2026-12-28-invocation-bindings"
INDEX = "15b1b22d21dcf94e33c642e93469b95bcad4dc9995b3e19fa05e75912620b5a2"
PRIOR_BINARY = "973744e61ffb383b1c96f7544c5bb7d7be189d328f29e1981b6bf8f959e6e82e"
INPUTS = "15ab5f116c55d1b8a9d450e8bc78741d38553d2f2b1e9d82fff8f8cac86b6b3b"
NATIVE = "f05282e995429057689a2842e7ab2f4d162145e6941833e16605f3e7b434ad5f"
PRIOR = "3cf13d6ebef7a8f5d38db01102eab5cd5a31c99eded5398c4ae8592c7870419e"
BOUNDARY = "261151ce36e0f0377b916f7a1e496c1bb96e050787bb5da44099ca91c8c2ded0"


def archived(binary, path):
    src = BASE / "supplied-invocations.json"
    require(digest(src) == INDEX, "changed caller inventory")
    inventory = json.loads(src.read_bytes())
    require(inventory["binarySha256"] == PRIOR_BINARY and inventory["sourceIndexSha256"] == calls.INDEX, inventory.keys())
    row, = [r for r in inventory["records"] if r["driverFamily"] == "polymorphic"
            and r["current"]["registration"] is not None]
    decl = json.loads((calls.BASE / "open-statements.json").read_bytes())["records"][row["recordIndex"]]
    records = calls.reviewed(binary, path)
    require(fingerprint(records) == calls.CALLS and decl["statementSha256"] == row["statementSha256"], row)
    pair, = [p for p in records if p["source"] == decl["source"]]
    require(row["schema"] == dict(tables=[], routineNamedCall=pair["query"], routineRegistry=pair["registry"])
            and row["current"]["registration"]["reason"] == "plpgsql.creation_catalog", row)
    return pair, row["current"]["staticSha256"]


def cases(binary, path, pair):
    # The callers are explicit. Include strict bypass, failed binding,
    # and a call that reaches an unavailable overloaded body operator.
    def declaration(name, expression):
        return (f"CREATE FUNCTION {name}(x anyelement) RETURNS anyelement LANGUAGE plpgsql "
                f"AS $$BEGIN RETURN {expression}; END$$")

    subjects = [
        (pair["source"], pair["schema"], pair["name"], pair["registry"], [
            ("3", "00000"), ("NULL::int", "00000"), ("NULL", "42804"), ("3,4", "42883")]),
        (declaration("public.echoing", "x"), "public", "echoing", None, [
            ("false", "00000"), ("x=>3", "00000"), ("", "42883")]),
        (declaration("app.add_one", "x + 1"), "app", "add_one", None, [
            ("3", "00000"), ("false", "42883"), ("'hi'::text", "42883")]),
    ]
    fixtures = []
    for source, ns, name, registry, variants in subjects:
        item, = typed(binary, path, [source], None)
        canonical = item["canonical"]
        other, = typed(binary, path, [canonical], None)
        require(item["ast"] == other["ast"] and canonical == other["canonical"], name)
        registry = registry or dict(searchPath=[ns], definitions=[canonical])
        for arg, state in variants:
            query = f"SELECT {name}({arg})"
            call, = typed(binary, path, [query], None)
            fixtures.append(dict(name=name, schema=ns, forms=[source, canonical], ast=fingerprint(item["ast"]),
                                 calls=[query, call["canonical"]], registry=registry, sqlstate=state))
    require(fixtures[0]["calls"][0] == pair["query"], "wrong archived caller")
    return fixtures


def observe(db, case, definition, query):
    import psycopg
    from psycopg import sql
    ns = case["schema"]
    with db.transaction(force_rollback=True):
        if ns != "public":
            db.execute(sql.SQL("CREATE SCHEMA {}").format(sql.Identifier(ns)))
        creation_path, = db.execute("SELECT current_schemas(true)").fetchone()
        require(creation_path == ["pg_catalog", "public"], creation_path)
        require(db.execute(definition, prepare=True).statusmessage == "CREATE FUNCTION", definition)
        (row,), = db.execute(PROC_ROW + " WHERE n.nspname=%s AND p.proname=%s", (ns, case["name"])).fetchall()
        validator, enabled = db.execute(
            "SELECT lanvalidator,current_setting('check_function_bodies')::bool FROM pg_language WHERE oid=%s",
            (row["language"],)).fetchone()
        require(enabled and validator != 0, (row, validator, enabled))
        names = sql.SQL(",").join(map(sql.Identifier, case["registry"]["searchPath"]))
        db.execute(sql.SQL("SET LOCAL search_path TO {}").format(names))
        require(db.execute("SELECT current_schemas(true)").fetchone() == (["pg_catalog", ns],), ns)
        registration = dict(site="public" if ns == "public" else "supplied-schema", schema=ns, name=row["name"],
                            compiled=True, registryCompiled=True, validatorOid=validator, creationPath=creation_path,
                            callerPath=case["registry"]["searchPath"], candidateCount=1)
        try:
            result = db.execute(query, prepare=True)
            answer = dict(sqlstate="00000", columns=[(c.name, c.type_code) for c in result.description],
                          rows=result.fetchall())
        except psycopg.Error as exc:
            answer = dict(sqlstate=exc.sqlstate)
        require(answer["sqlstate"] == case["sqlstate"], (case, answer))
        return dict(outputRoutine=row, registryRegistration=registration, caller=answer)


def native(bins, fixtures):
    observations = []
    with local_cluster(bins) as db:
        for case in fixtures:
            source, canonical = case["forms"]
            stored, = case["registry"]["definitions"]
            query, rendered = case["calls"]
            results = [observe(db, case, ddl, call) for ddl, call in
                       ((source, query), (canonical, rendered), (stored, query))]
            # prosrc, unlike the typed block, is spelling-sensitive.
            original, normalized, registered = results
            require(normalized == registered and
                    dict(original, outputRoutine=dict(original["outputRoutine"],
                         source=registered["outputRoutine"]["source"])) == registered, results)
            observations.append(results[:2])
    return observations


def supplied(case, query):
    return dict(tables=[], routineNamedCall=query, routineRegistry=case["registry"])


def outside(binary, path, pair):
    reg, caller = pair["registry"], pair["query"]
    ddl, = reg["definitions"]
    context = dict(tables=[], routineRegistry=reg, routineNamedCall=caller)
    variants = [dict(tables=[]), pair["vector"], dict(tables=[], routineNamedCall=pair["qualified"]),
                dict(tables=[], routineRegistry=reg), dict(context, rawModeVariables=["v"]),
                dict(context, routineInvocationTypes=["text"]), dict(context, routineNamedCall=caller + "; " + caller)]
    variants += [dict(context, routineRegistry=dict(reg, definitions=d)) for d in
                 ([], [ddl, ddl], [ddl.replace("RETURN FALSE", "RETURN TRUE")],
                  [ddl.replace(" STRICT ", " ")], [ddl.replace("public.", "other.")])]
    variants += [dict(context, routineRegistry=dict(reg, searchPath=p)) for p in
                 (["other", "public"], ["public", "pg_catalog"], [])]
    controls = []
    for ctx in variants:
        decisions = calls.both(binary, path, pair, ctx)
        require(all("registryRegistration" not in answer for answer in decisions), (ctx, decisions))
        controls.append((ctx, decisions))
    return controls


def compare(binary, path, text, query, doc, observed):
    body = doc["bodyAssurance"]
    creation = {key: value for key, value in doc.items() if key != "bodyAssurance"}
    require(creation["status"] == "valid" and creation["stage"] == "plpgsql-creation"
            and creation["evidence"] == "declarative-derivation" and creation["typePrecision"] == "exact"
            and creation["outputColumns"] == creation["outputCollations"] == [] and "diagnostic" not in creation
            and creation["outputRoutine"] == observed["outputRoutine"]
            and creation["registryRegistration"] == observed["registryRegistration"], (creation, observed))
    conditions = " ".join(creation["externalConditions"])
    require(all(t in conditions for t in ("16.15", "sqlean_test", "check_function_bodies on", "after installation",
                                          "initially empty", "caller is checked separately")), conditions)
    state = observed["caller"]["sqlstate"]
    binding = body["concreteInvocation"]
    require(body["stage"] == "plpgsql-body" and binding["caller"] == query and binding["candidateCount"] == 1
            and binding["suppliedPath"] == creation["registryRegistration"]["callerPath"], body)
    require(body["status"] == ("valid" if state == "00000" else "invalid") and
            body.get("diagnostic", {}).get("code") == (None if state == "00000" else "postgresql." + state), body)
    if body.get("routineBodySkipped"):
        require(body["plpgsqlTarget"]["stage"] == "strict-bypass" and
                observed["caller"]["rows"] == [(None,)], (body, observed))
    for tier in ("contract", "checked"):
        got = assurance(binary, text, tier, path)
        command = got.pop("creationAssurance")
        if tier == "contract":
            require(creation == command and got == body, ("CLI framing", command, got))
        else:
            expected = dict(body, assurance="executable", status="rejected")
            if state == "00000":
                expected.update(status="checked", evidence="checker-acceptance", typePrecision="family")
            require(command == dict(creation, assurance="executable", status="checked", typePrecision="family",
                                    evidence="checker-acceptance") and got == expected, (command, got))


def run(args, path):
    binary = args.binary.resolve()
    before = digest(binary)
    pair, archived_sha = archived(binary, path)
    fixtures = cases(binary, path, pair)
    require(len(fixtures) == 10 and fingerprint(fixtures) == INPUTS, "unreviewed caller or declaration")
    observed = native(args.local_bin.resolve(), fixtures)
    require(fingerprint(observed) == NATIVE, "changed native registration or call")
    controls = outside(binary, path, pair)
    require(fingerprint(controls) == BOUNDARY, "changed unbound, typed-vector or adversarial controls")
    # A type vector still lacks registration facts. Combine that unchanged
    # refusal with the new bodies and check the complete earlier hashes.
    old = {k: v for k, v in controls[1][1][0].items() if k != "bodyAssurance"}
    require(old["status"] == "unsupported" and old["diagnostic"]["code"] == "plpgsql.creation_catalog", old)
    decisions, restored = [], []
    for case, outcomes in zip(fixtures, observed, strict=True):
        for query in case["calls"]:
            docs = typed(binary, path, case["forms"], supplied(case, query))
            for doc, text, outcome in zip(docs, case["forms"], outcomes, strict=True):
                require(fingerprint(doc["ast"]) == case["ast"] and doc["canonical"] == case["forms"][1], case)
                require(doc["static"].get("priorDiagnostic") == old["diagnostic"], doc["static"])
                compare(binary, path, text, query, doc["static"], outcome)
                decisions.append(doc["static"])
            require(docs[0]["static"]["bodyAssurance"] == docs[1]["static"]["bodyAssurance"], case)
            restored.append(dict(old, bodyAssurance=docs[0]["static"]["bodyAssurance"]))
    require(fingerprint(restored[0]) == archived_sha and fingerprint(restored) == PRIOR, "invocation changed")
    require(digest(binary) == before and len(decisions) == 40, "registration replay incomplete")
    return dict(binarySha256=before, priorBinarySha256=PRIOR_BINARY, serverVersion=160015,
                postgresSha256=digest(args.local_bin / "postgres"), driverSha256=digest(Path(__file__)),
                nativeSha256=NATIVE, inputsSha256=INPUTS, boundarySha256=BOUNDARY,
                priorSha256=PRIOR, suppliedInvocationsSha256=INDEX, decisionsSha256=fingerprint(decisions),
                archivedContexts=1, callerContexts=len(fixtures), installed=3 * len(fixtures),
                invocationStates=Counter(o[0]["caller"]["sqlstate"] for o in observed),
                assuranceChecks=2 * len(decisions), boundaryControls=len(controls))


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as tmp:
        report = run(opts, Path(tmp) / "schema.json")
    if opts.report_json:
        opts.report_json.parent.mkdir(exist_ok=True, parents=True)
        opts.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["installed"], "registrations,", report["assuranceChecks"], "checks,", report["invocationStates"])
