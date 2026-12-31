#!/usr/bin/env python3
"""Compare conditional PL/pgSQL insertions with the compiler and PostgreSQL 16.15."""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_fresh_registration_cli import (
    ENV, LIST_PIN, NAMES, NATIVE, PIN, REGISTRY, ROWS, direct, indices, native,
)
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import corpus
from check_stock_call_inputs_cli import ids

EMPTY = {"tables": []}
PROFILE = "sqlean-pg16-language-routines-v0.1"
TREES = "5238ed1a9602aa06d35ecc3495307ad7d91db4eda99c07474ea6bb98d0a2892b"
# The parser preserves the four comma joins in definitions 3360, 3604 and 26519.
LIST_TREES = "b3590db77151d3eb99cc511212db2150c663eaab1ee5a35b365835eb31f5d9fc"
PRIOR = "c6a5c4191e8da69d8e729200be8b7a324ed7ec7a01e3764869de5483e02e42d9"
PREDECESSOR = "8ddc54704e278345ebf40581a67bf82507cafea6c783632e052c82def5fa5130"
CURRENT_VARS = "4beb6c47ed1bffa221ce298b4d6d50806ead5562d4cdc5711076dc7d91b517dd"
PRIOR_VARS = "2685035f5aa1e64da7ccd72c6e37f91012513c74e1e8811bfd216e05b647c89f"
BODIES = "030f80222f9d3fbd972795b522bc99b2a19f6209e069933d7fe6c59a6b1121a3"
BOUND = "fc91c3c41803da2a5dcbd18ee8f144be909f84cb5e9c007e8472c2e985c58ee5"
HELD = set(ids("""
3321-3322 3384 3407 3472 3484 3517 3579 3588 3725 4194 4210 4213 4215-4216 4231
26303-26305 26320 26326 26356-26357 26384 26390 26396 26440 26459 26462 26467-26470
26526-26527 26568 26573 26580-26582 26601 26626 26634-26635 26897-26899 26902 26906-26912
26914-26915 26918-26919 26925 26927-26928 26936 26946 26952 26969-26970 26995 26997
"""))
RESOLVED = [i for i in indices() if i not in HELD]


def changed():
    texts = corpus()
    return {texts[i]: ("valid", None) for i in RESOLVED}


def inspect_creation(row):
    """Check the new creation layer without conflating it with invocation."""
    plan = row["staticContract"]
    require(row["stage"] == "plpgsql-creation" and row["profile"] == PROFILE
            and row["status"] in {"valid", "checked"} and row["outputColumns"] == row["outputCollations"] == []
            and not {"routineCompilation", "diagnostic", "outputRoutineRegistry"} & row.keys()
            and plan["status"] == "valid" and plan["kind"] == "plpgsql-creation-prerequisites"
            and plan["resolution"] == "conditional-installation"
            and plan["conditions"] == row["externalConditions"] and len(plan["conditions"]) == 3
            and plan["obligations"] == [dict(field="tableNamespace", type="TableNamespace.State"),
                                         dict(field="routineRegistry", type="CallContract.Registry")], row)
    action = plan["effect"]
    reg = action["registration"]
    required = ["public", "pg_temp"] if reg["schema"] == "pg_temp" else ["public"]
    require(set(reg) == {"name", "args", "schema", "result", "set", "kind"} and reg["schema"] in required
            and type(action["replaceRequested"]) is bool
            and action == dict(kind="insertRoutine", owner="current-user", registration=reg,
                               language="plpgsql", sourceFrom="AS", checkFunctionBodies=True,
                               createSchemas=required, replaceRequested=action["replaceRequested"]), row)
    return reg


def previous(row):
    """Restore the prior ordering for the pre-existing compact report digest."""
    legacy = dict(assurance=row["assurance"])
    if "bodyAssurance" in row:
        legacy["bodyAssurance"] = row["bodyAssurance"]
    legacy.update(diagnostic=dict(code="plpgsql.creation_catalog",
                  message="PL/pgSQL creation requires languageRoutineState with the namespace, signature and validator snapshot"),
                  evidence="none", profile=PROFILE, stage="plpgsql-creation", status="unsupported")
    return legacy


@lru_cache(maxsize=512)
def _concrete(binary, sql):
    """Run the separate closed-schema path once per spelling in control gates."""
    with TemporaryDirectory() as tmp:
        doc, = typed(binary, Path(tmp) / "complete.json", [sql], ENV)
    entry = doc["static"]
    require(entry["stage"] == "plpgsql-creation", (sql, entry))
    if entry["status"] == "valid":
        return entry["routineCompilation"], doc["ast"]["routine"]["definition"]["replace"]
    require(entry["status"] in {"invalid", "unsupported"}, (sql, entry))
    return code(entry) if entry["status"] == "invalid" else None


def check_registration(binary, env, sql, creation):
    """Check a previously deferred registration accompanying an independent body control."""
    if not isinstance(env, dict):
        env = json.loads(Path(env).read_text())
    require(creation["stage"] == "plpgsql-creation", (sql, creation))
    if env in (EMPTY, dict(EMPTY, rawModeVariables=[])):
        expected = _concrete(binary, sql)
        if isinstance(expected, tuple):
            registration, replace = expected
            require(inspect_creation(creation) == registration and
                    creation["staticContract"]["effect"]["replaceRequested"] == replace and
                    creation["status"] == {"declarative": "valid", "executable": "checked"}[creation["assurance"]],
                    (sql, creation, expected))
            return
        if "plpgsqlSignatureAction" in creation:
            from check_plpgsql_signature_actions_cli import inspect_action
            inspect_action(creation)
            require(creation["plpgsqlSignatureAction"]["stockDiagnostic"] == expected, (sql, creation))
            return
        require(code(creation) == "plpgsql.creation_catalog", (sql, creation))
    require(creation["status"] == "unsupported", (sql, creation))


def replay(args, path, db):
    from check_plpgsql_signature_actions_cli import verify_changed
    texts = corpus()
    reviewed = list(indices())
    require(len(set(reviewed)) == len(reviewed) == 494 and len(HELD) == 69 and len(changed()) == 425, reviewed)
    source = [texts[i] for i in reviewed]
    docs = typed(args.binary, path, source, EMPTY)
    if not args.baseline:
        verify_changed([(i, doc["static"]) for i, doc in zip(reviewed, docs, strict=True) if i in HELD])
    forms = [item["canonical"] for item in docs]
    triples = list(zip(reviewed, source, forms, strict=True))
    expected = (PIN, TREES) if args.baseline else (LIST_PIN, LIST_TREES)
    require((digest(triples), digest([item["ast"] for item in docs])) == expected,
            "Review all statements before executing the pinned definitions")
    rendered = typed(args.binary, path, forms, EMPTY)
    bound = typed(args.binary, path, source, ENV)
    registrations = [{k: v for k, v in r["static"].items() if k != "bodyAssurance"} for r in bound]
    require(digest(registrations) == BOUND, "closed registry changed")
    raw = dict(EMPTY, rawModeVariables=[])
    with_vars = typed(args.binary, path, source, raw)
    if args.prior_binary:
        from plpgsql_body_context import symbolic_body
        require(sha256(args.prior_binary.read_bytes()).hexdigest() == PREDECESSOR, "wrong predecessor")
        old = typed(args.prior_binary, path, source, raw)
        require([r["canonical"] for r in old] == forms and
                [r["ast"] for r in old] == [r["ast"] for r in docs], "predecessor syntax changed")
        restored = []
        resolved = Counter()
        for i, prior, now, ordinary in zip(reviewed, old, with_vars, docs, strict=True):
            before, after = prior["static"], now["static"]
            if before["bodyAssurance"]["status"] == "unsupported":
                require(dict(before, bodyAssurance=after["bodyAssurance"]) == after, (i, "creation changed"))
                resolved[after["bodyAssurance"]["status"]] += 1
            else:
                require(before == after, (i, "previous decision changed"))
            if i == 26601:
                # tg_hslot_biu acquired a separate stock compilation proof
                # after the original registration inventory was recorded.
                require(before["bodyAssurance"]["routineAnalysis"]["sqlstate"] == "42601", before)
                before = dict(before, bodyAssurance=symbolic_body(ordinary["static"]["bodyAssurance"]))
            restored.append(previous(before))
        require(digest(restored) == PRIOR_VARS and resolved == {"valid": 124, "invalid": 71},
                ("changed prior raw-variable inventory", resolved))
    path.write_text(json.dumps(EMPTY))
    records, legacy, legacy_vars, observations = [], [], [], []
    body_counts = Counter()
    for pair, doc, right, variable, complete in zip(triples, docs, rendered, with_vars, registrations, strict=True):
        i, sql, form = pair
        row = doc["static"]
        from plpgsql_body_context import symbolic_body
        body = symbolic_body(row["bodyAssurance"])
        require(row["stage"] == "plpgsql-creation" and body["stage"] == "plpgsql-body" and
                right["canonical"] == form and right["ast"] == doc["ast"] and
                right["static"] == row, (i, "round trip"))
        # An empty variable list preserves registration. The one prior
        # compilation proof has a different stage but the same SQLSTATE.
        var_body = variable["static"]["bodyAssurance"]
        require(dict(row, bodyAssurance=var_body) == variable["static"], (i, "variable list changed registration"))
        if not args.baseline:
            if i == 26601:
                require(var_body["stage"] == "plpgsql-compilation" and
                        code(var_body) == code(row["bodyAssurance"]) == "postgresql.42601", (i, var_body))
            else:
                require(variable["static"] == row, (i, "empty variable list changed first use"))
        legacy_vars.append(previous(variable["static"]))
        actual = native(db, sql)
        require(actual == native(db, form), (i, actual))
        observations.append(actual)
        if i in HELD:
            require(isinstance(actual, str) and complete["status"] == "invalid" and code(complete) == actual, (i, actual))
        else:
            require(isinstance(actual, dict) and actual == complete["routineCompilation"], (i, actual))
            body_counts[body["status"]] += 1
        if args.baseline:
            require(row == previous(row), (i, row))
            legacy.append(row)
        elif i in HELD:
            legacy.append(previous(row))
        else:
            definition = doc["ast"]["routine"]["definition"]
            require(inspect_creation(row) == actual and row["status"] == "valid" and
                    row["evidence"] == "declarative-derivation" and actual["name"] == definition["name"]
                    and row["staticContract"]["effect"]["replaceRequested"] == definition["replace"], (i, row))
            legacy.append(previous(row))
        if i in {3320, 3322, 4215, 26492, 26634, 26967}:
            for text in (sql, form):
                direct(args, path, text, row)
        records.append(dict(index=i, sql=sql, canonical=form, native=actual,
                            bodySha256=digest(body), static={k: v for k, v in row.items() if k != "bodyAssurance"}))
    require(digest(observations) == NATIVE and not db.execute(ROWS).fetchall(), "native registrations or rollback")
    legacy = [dict(r, bodyAssurance=symbolic_body(r["bodyAssurance"])) for r in legacy]
    require(digest(legacy) == PRIOR and digest(legacy_vars) == (PRIOR_VARS if args.baseline else CURRENT_VARS) and
            digest([r["bodyAssurance"] for r in legacy]) == BODIES,
            ("prior compact registration or invocation changed", digest(legacy)))
    require(body_counts == {"valid": 179, "invalid": 115, "unsupported": 131}, body_counts)
    return records


def controls(args, path, db):
    # A witness with a comment in prosrc and a separate failing invocation.
    # DDL only in a rollback-only private cluster. No routine is called.
    source = "BEGIN /*stored*/ PERFORM 1 FROM absent_rowset; RETURN 7; END"
    sql = f"CREATE OR REPLACE FUNCTION public.probe_insert() RETURNS int LANGUAGE plpgsql AS $b${source}$b$"
    expected = dict(name="probe_insert", args=[], schema="public", result=23, set=False, kind="f")
    other = "CREATE FUNCTION public.untouched() RETURNS int LANGUAGE sql AS 'SELECT 1'"
    collision = "CREATE FUNCTION public.probe_insert(i int) RETURNS int LANGUAGE sql AS 'SELECT 1'"
    plain = dict(NAMES, namespaces=["public"], createSchemas=["public"])
    bound = dict(ENV, tableNamespace=plain)

    def parse(env, text=sql):
        row, = typed(args.binary, path, [text], env)
        return row["static"]

    def held(env, text=sql):
        report = parse(env, text)
        require(report == previous(report), (env, report))

    compact = parse(EMPTY)
    require(compact["bodyAssurance"]["status"] == "invalid", compact)
    if args.baseline:
        require(compact == previous(compact), compact)
    else:
        require(inspect_creation(compact) == expected and compact["staticContract"]["effect"]["replaceRequested"],
                compact)
    require(parse(bound)["routineCompilation"] == expected, sql)
    unconnected = dict(bound, routineRegistry=dict(REGISTRY, definitions=[other]))
    require(parse(unconnected)["routineCompilation"] == expected, other)
    for env in (dict(EMPTY, rawModeVariables=["x"]), dict(tables=[dict(name="some_table", columns=[])]),
                dict(EMPTY, tableNamespace=plain), dict(EMPTY, routineRegistry=REGISTRY),
                dict(bound, routineRegistry=dict(REGISTRY, definitions=[collision]))):
        held(env)
    with db.transaction(force_rollback=True):
        db.execute(other)
        db.execute(sql)
        records = db.execute(ROWS).fetchall()
        require(len(records) == 2 and {r[0] for r in records} == {"untouched", "probe_insert"}, records)
        require(db.execute("""SELECT prosrc, proowner=current_user::regrole, prorettype
                              FROM pg_proc WHERE oid='public.probe_insert()'::regprocedure""").fetchone() ==
                (source, True, 23), "stored AS text, owner or result differs")
    with db.transaction(force_rollback=True):
        db.execute("RESET ROLE")
        db.execute("REVOKE CREATE ON SCHEMA public FROM sqlean_author")
        db.execute("SET ROLE sqlean_author")
        denied = parse(dict(bound, tableNamespace=dict(plain, createSchemas=[])))
        require(code(denied) == native(db, sql) == "postgresql.42501", denied)
    # The validator setting can turn a failed compilation into registration.
    # The compact refusal explicitly requires the validator to run.
    broken = "CREATE FUNCTION bad_return() RETURNS void LANGUAGE plpgsql AS 'BEGIN RETURN 7; END'"
    from check_plpgsql_signature_actions_cli import inspect_action
    require(inspect_action(parse(EMPTY, broken)) == "postgresql.42804", broken)
    require(native(db, broken) == "postgresql.42804", broken)
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL check_function_bodies=off")
        require(isinstance(native(db, broken), dict), broken)
    require(not db.execute(ROWS).fetchall(), "routine controls escaped rollback")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    binary = sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        db.execute("CREATE ROLE sqlean_author")
        db.execute("GRANT CREATE ON SCHEMA public TO sqlean_author")
        db.execute("SET ROLE sqlean_author")
        require(db.execute("SELECT current_user,current_setting('is_superuser'),"
                           "current_setting('check_function_bodies')").fetchone() ==
                ("sqlean_author", "off", "on"), "ordinary role with validator required")
        path = Path(tmp) / "schema.json"
        records = replay(args, path, db)
        controls(args, path, db)
    require(binary == sha256(args.binary.read_bytes()).hexdigest(), "parser changed")
    counts = Counter(r["static"]["status"] for r in records)
    if args.report_json:
        report = dict(parserSha256=binary, baseline=args.baseline, postgres=160015, counts=counts,
                      pairSha256=PIN if args.baseline else LIST_PIN,
                      treeSha256=TREES if args.baseline else LIST_TREES,
                      nativeSha256=NATIVE, bodySha256=BODIES, records=records)
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("494 PL/pgSQL declarations with ordinary-role compiler and native replay", dict(counts))


if __name__ == "__main__":
    main()
