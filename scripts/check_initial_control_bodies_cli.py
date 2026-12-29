#!/usr/bin/env python3
"""Verify CREATE FUNCTION separately from first use for reviewed PostgreSQL 16.15 controls."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_additional_statement_inputs import candidates
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

# Only these source texts and their reviewed canonical spellings may be run.
PINS = {
    "277d63e60ac03d5af0c073db9f5ab8684bfc6b19b39a655825a36b581b4063ec": "reset",
    "21a48b3490aab4a218b618119539abddca7247bc7bb6fa1a785c42ee799786dc": "names",
    "d5206ea4d50772b3ce689a276661fbfd4100b9ab514cda93c4e7d9c773717ada": "concat",
    "594d69c19ef9e55baca90793aeb23b4e64c2aee252c704a14fb39a596546b921": "dimension",
    "b09e3cb05e2642b9f2bbf72409ae507b01b37bb56251b4498984140f4da9a350": "quote",
    "0edcf8ff57e8f54308fb3e5055ef026f20138872850f1af1672869082dcc7da4": "subscript",
    "8fbd134222f9b375fbfdc8236eefb5f3322fcb00da70df6720898b1062ce2683": "missingfn",
    "7d57e03d02d4e49644e10a16c91e3c5eaccf84b870348cdbaf0b1aa6dcdb10f5": "operator",
    "a8852d5b41290c99e215412afe25c6b99b3e1d454c3bbfa303c275ff39ef0111": "pick",
    "32296f61d2d602309531b3a65f53b2234036b7000436097ede5a8ac499e932d4": "variadic",
    "b2b1f0aac92eceb274fcdf2d5f2ea92d8dd1b45de5c18290bbfb51e24a003ac4": "identity",
    "3deade8087d91ad552da8b8af535e208fc7dfcac1207c99ddc8928333f72f03f": "position",
    "0bb539093b590f1fb40223aaa4e6ad47c07f751cb11af08c6655dd01e8254175": "boolean",
    "a630c378449c290c27dac828ea84d446e57de961aee71dc3f8fa62e998af0c8b": "field",
}
REVIEWED = "2f302206d658ece31f6781294f1928be4aee1f9508d0e7856e8d924f83c95166"
AST = "f67a660a23cd11f23a275ba2943579eda9b8405404c9ba434a9c18dc4e055888"
RICH = "979c4a864e3c36d644e17238423d617cca145d9ca56056191ef6c4e8cabdbafe"
EXPLICIT = "4257f9c209a1d6c3de84be9b079b2f981efe4e5a8587076dde21ecfe6c5006a9"
PRIOR = "7ec7a8aed270ed0688bd19d6b00153de14f5447efb7fb6db25bcc24c00a54f81"
NATIVE = "8ba3f2b70c190af61585974e3945ba471bb9dc3beee94a052c00d90950778543"

TYPES = ["integer", "bigint", "numeric", "boolean", "text", "json", "date"]
UTILITIES = {"reset": "RESET", "names": "SET"}
UNIFORM = dict(concat="42P02", dimension="42P02", quote="42P02", subscript="42703",
               missingfn="42883", operator="42883")
PICK = {1: 17, 2: 17, 4: 33, 9: None, None: None}


def review(binary, path):
    texts = sorted(q for q in candidates() if sha(q) in PINS)
    require(len(texts) == len(PINS) == 14, "missing reviewed body")
    original = typed(binary, path, texts, None)
    canonical = [r["canonical"] for r in original]
    pairs = list(zip(texts, canonical, strict=True))
    require(fingerprint(pairs) == REVIEWED, ("review function pairs", fingerprint(pairs)))
    for docs in (original, typed(binary, path, canonical, None)):
        require(fingerprint([r["ast"] for r in docs]) == AST and
                [r["canonical"] for r in docs] == canonical, "function AST or canonical drift")
    return [PINS[sha(q)] for q in texts], pairs


def bindings(tag):
    """Use identical positional inputs for explicit CLI and native checks."""
    if tag in UTILITIES:
        yield dict(routineInvocationArguments=[]), None
    elif tag == "pick":
        for arg, value in PICK.items():
            yield dict(routineInvocationArguments=[arg]), "2F005" if value is None else None
    else:
        for t in TYPES:
            types, error = [t], UNIFORM.get(tag)
            if tag == "concat":
                types = ["text", t]
            elif tag == "operator":
                types = [t, "text"]
            elif tag in ("dimension", "subscript", "variadic"):
                types = [t + "[]"]
                if tag == "variadic" and t in ("boolean", "json"):
                    error = "42883"
            elif tag == "position":
                error = "42P02"
            elif tag == "field":
                error = "42703"
            elif tag == "boolean" and t not in ("boolean", "text"):
                error = "42P13"
            yield dict(routineInvocationTypes=types), error


def registered(db):
    row, = db.execute("""
      SELECT json_build_object(
        'schema', nspname, 'name', proname, 'owner', pg_get_userbyid(proowner),
        'language', prolang::int, 'args', proargtypes::oid[]::int[], 'result', prorettype::int,
        'source', prosrc, 'binary', probin, 'kind', prokind, 'volatility', provolatile,
        'securityDefiner', prosecdef, 'strict', proisstrict, 'setResult', proretset,
        'cost', procost, 'rows', prorows, 'leakproof', proleakproof, 'parallelSafety', proparallel),
        proargnames, proconfig, proallargtypes::int[], proargmodes::text[], provariadic::int
      FROM pg_proc JOIN pg_namespace ON pronamespace = pg_namespace.oid
      WHERE nspname='public'""").fetchall()
    result, names, config, types, modes, variadic = row
    if names:
        result["argumentNames"] = names
    if config:
        result["configuration"] = config
    if types:
        result["parameterLayout"] = dict(allTypes=types, modes=modes, variadic=variadic)
    return result


def invoke(db, name, tag, ctx, error):
    import psycopg
    from psycopg.sql import SQL, Identifier, Literal
    if "routineInvocationArguments" in ctx:
        args = SQL(",").join(map(Literal, ctx["routineInvocationArguments"]))
    else:
        args = SQL(",").join(SQL("NULL::" + t) for t in ctx["routineInvocationTypes"])
        if tag == "variadic":
            args = SQL("VARIADIC ") + args
    call = SQL("SELECT {}({})").format(Identifier("public", name), args)
    try:
        with db.transaction(force_rollback=True):
            cur = db.execute(call, prepare=True)
            (value,), = cur.fetchall()
            if tag in UTILITIES:
                require(cur.description[0].type_code == 2278, ("expected void", tag))
            if tag == "pick":
                require(value == PICK[ctx["routineInvocationArguments"][0]], (ctx, value))
            result = dict(sqlstate=None, value=value)
    except psycopg.Error as exc:
        require(exc.sqlstate is not None, (tag, ctx, str(exc)))
        result = dict(sqlstate=exc.sqlstate)
    require(result["sqlstate"] == error, (tag, ctx, error, result))
    return result


def native(bins, tags, pairs):
    records = []
    with local_cluster(bins.resolve()) as db:
        db.execute("RESET ALL")
        require(db.execute("""
            SELECT current_setting('check_function_bodies')='on'
               AND current_setting('client_encoding')='UTF8'
               AND current_setting('server_encoding')='UTF8'
               AND to_regnamespace('hidden') IS NULL""").fetchone() == (True,), "body premises")
        for tag, forms in zip(tags, pairs, strict=True):
            observations = []
            for sql in forms:
                with db.transaction(force_rollback=True):
                    require(db.execute(sql, prepare=True).statusmessage == "CREATE FUNCTION", tag)
                    row = registered(db)
                    calls = [invoke(db, row["name"], tag, ctx, error) for ctx, error in bindings(tag)]
                    observations.append(dict(row=row, calls=calls))
            a, b = observations
            require(a["calls"] == b["calls"] and
                    dict(a["row"], source=b["row"]["source"]) == b["row"], ("round trip", tag))
            records.append(observations)
        require(db.execute("SELECT count(*) FROM pg_proc WHERE pronamespace='public'::regnamespace")
                .fetchone() == (0,), "function escaped rollback")
    return records


def flow(arg, observation):
    result = dict(arguments=[arg], entryFlowCompared=False, rule="case")
    if observation["sqlstate"]:
        return dict(result, outcome="fallthrough", sqlstate=observation["sqlstate"])
    return dict(result, outcome="returned", value=observation["value"])


def expected(tag, calls):
    """Rebuild each proof payload from the observations at its stated scope."""
    states = [call["sqlstate"] for call in calls]
    if tag in UTILITIES:
        return "session-utility", dict(commandTag=UTILITIES[tag], result="void"), None
    if tag == "pick":
        witness = flow(None, dict(zip(PICK, calls, strict=True))[None])
        return "case-fallthrough", dict(controlStage="function-invocation", invocationFlow=witness), "2F005"
    if tag in UNIFORM:
        require(set(states) == {UNIFORM[tag]}, (tag, states))
        return "invocation-error", dict(elements=TYPES, sqlstate=states[0]), states[0]
    if tag == "variadic":
        vectors = [dict(expectedRecord=None, types=[t + "[]"]) for t in TYPES]
        accepted = [v for v, s in zip(vectors, states, strict=True) if not s]
        failures = [dict(call=v, cause="max", sqlstate=s) for v, s in zip(vectors, states, strict=True) if s]
        partition = dict(count=len(vectors), validCount=len(accepted), accepted=accepted, refutations=failures)
        return "variadic-bindings", dict(broadVectors=vectors, broadDecisions=partition), None
    rows = [dict(element=t, sqlstate=s) for t, s in zip(TYPES, states, strict=True)]
    return "scalar-bindings", dict(bindings=rows), states[0] if len(set(states)) == 1 else None


def proof(report, stage, profile, error=None):
    require(report["stage"] == stage and report["profile"] == profile and
            report["assurance"] == "declarative" and report["externalConditions"], report)
    if error:
        require(report["status"] == "invalid" and report["evidence"] == "none" and
                report["diagnostic"]["code"] == "postgresql." + error, report)
    else:
        require(report["status"] == "valid" and report["evidence"] == "declarative-derivation" and
                report["typePrecision"] == "exact" and report["outputColumns"] == report["outputCollations"] == []
                and "diagnostic" not in report, report)


def executable(report):
    answer = dict(report, assurance="executable")
    if report["status"] == "valid":
        answer.update(status="checked", typePrecision="family", evidence="checker-acceptance")
    elif report["status"] == "invalid":
        answer.update(status="rejected")
    return answer


def tiers(binary, path, sql, result):
    creation = {k: v for k, v in result.items() if k != "bodyAssurance"}
    body = result["bodyAssurance"]
    contract = dict(body, creationAssurance=creation)
    checked = dict(executable(body), creationAssurance=executable(creation))
    for tier, target in (("contract", contract), ("checked", checked)):
        actual = assurance(binary, sql, tier, path)
        require(actual == target, (sha(sql), tier, actual, target))


def stock(binary, path, texts, tags, observations, compact):
    docs = typed(binary, path, texts, {"tables": []} if compact else None)
    require(fingerprint([r["ast"] for r in docs]) == AST, "context changed typed body")
    prior = []
    for tag, sql, doc, obs in zip(tags, texts, docs, observations, strict=True):
        result = doc["static"]
        body = result["bodyAssurance"]
        lang = "plpgsql" if tag == "pick" else "sql"
        rule, analysis, error = expected(tag, obs["calls"])
        proof(result, lang + "-creation", "sqlean-pg16-language-routines-v0.1")
        require(result["outputRoutine"] == obs["row"], (tag, result["outputRoutine"], obs["row"]))
        proof(body, lang + "-body", "sqlean-pg16-routine-body-v0.1", error)
        require(body["controlBody"] == dict(rule=rule, analysis=analysis), (tag, body, analysis))
        if tag == "variadic" and not compact:
            require(all(body["polymorphicFamily"][k] == v for k, v in analysis.items()), body)
        reason = ("routine_plpgsql_fallthrough" if tag == "pick" else
                  "routine_utility_execution" if tag in UTILITIES else "routine_polymorphic_invocation")
        require(body["priorDiagnostic"]["code"] == reason, (tag, body))
        prior.append([result.get("priorDiagnostic"), body["priorDiagnostic"]])
        tiers(binary, path if compact else None, sql, result)
    return prior


def retained(binary, path, texts, tags, observations):
    rich = dict(tables=[dict(name="u", columns=[dict(name="x", type="int")])])
    existing = [r["static"] for r in typed(binary, path, texts, rich)]
    require(fingerprint(existing) == RICH and all(r["status"] == "unsupported" for r in existing),
            ("changed supplied catalog", fingerprint(existing)))
    items = [(tag, sql, dict(tables=[], **ctx), call)
             for tag, sql, obs in zip(tags, texts, observations, strict=True)
             for (ctx, _), call in zip(bindings(tag), obs["calls"], strict=True)]
    contexts = dict(statementContexts=[ctx for _, _, ctx, _ in items])
    docs = typed(binary, path, [sql for _, sql, _, _ in items], contexts)
    supplied = [doc["static"] for doc in docs]
    require(fingerprint(supplied) == EXPLICIT, ("changed explicit invocation", fingerprint(supplied)))
    for (tag, sql, ctx, call), result in zip(items, supplied, strict=True):
        require("controlBody" not in result.get("bodyAssurance", result), tag)
        if tag == "pick":
            arg, = ctx["routineInvocationArguments"]
            body = result["bodyAssurance"]
            require(body["invocationFlow"] == flow(arg, call), (arg, body))
            proof(body, "plpgsql-body", "sqlean-pg16-routine-body-v0.1", call["sqlstate"])
            path.write_text(json.dumps(ctx))
            tiers(binary, path, sql, result)


def run(binary, bins, path):
    before = digest(binary)
    tags, pairs = review(binary, path)
    records = native(bins, tags, pairs)
    require(fingerprint(records) == NATIVE, ("changed registration or call", fingerprint(records)))
    for form in (0, 1):
        texts = [p[form] for p in pairs]
        observations = [r[form] for r in records]
        prior = [row for compact in (False, True)
                 for row in stock(binary, path, texts, tags, observations, compact)]
        require(fingerprint(prior) == PRIOR, ("changed original obligations", fingerprint(prior)))
        retained(binary, path, texts, tags, observations)
    require(before == digest(binary), "parser changed during replay")
    details, counts, rules = [], Counter(), Counter()
    for tag, pair, record in zip(tags, pairs, records, strict=True):
        rule, analysis, error = expected(tag, record[0]["calls"])
        rules[rule] += 1
        states = [c["sqlstate"] or "00000" for obs in record for c in obs["calls"]]
        counts.update(states)
        details.append(dict(sourceSha256=sha(pair[0]), canonicalSha256=sha(pair[1]),
                            rule=rule, bodySqlstate=error, analysisSha256=fingerprint(analysis),
                            nativeSha256=fingerprint(record), callStates=Counter(states)))
    require(sum(counts.values()) == 168, counts)
    return dict(driverSha256=digest(Path(__file__)), binarySha256=before, postgresSha256=digest(bins / "postgres"),
                serverVersion=160015, reviewedSha256=REVIEWED, astSha256=AST, nativeSha256=NATIVE,
                priorSha256=PRIOR, richSha256=RICH, explicitSha256=EXPLICIT, pairs=len(pairs),
                registrations=2 * len(pairs), invocations=sum(counts.values()), counts=counts,
                assuranceChecks=8 * len(pairs) + 4 * len(PICK), richChecks=2 * len(pairs),
                explicitChecks=sum(counts.values()), rules=rules, details=details)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(args.binary, args.local_bin, Path(tmp) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("Stock function body checks passed", json.dumps({k: v for k, v in report.items() if k != "details"},
                                                         sort_keys=True))


if __name__ == "__main__":
    main()
