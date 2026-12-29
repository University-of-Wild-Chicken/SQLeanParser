#!/usr/bin/env python3
"""Compare SQL creation, invocation and inline PL/pgSQL first-use checks with PostgreSQL 16.15."""
from check_domain_production_pairs_cli import typed
from check_inline_catalog_cli import both_tiers, normalized
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY
from transition_replay import changed_inputs, replay

INDICES = [3373, 3392, 3399, 3400, 3402, 3403, 3425, 3454, 3455, 3456, 3525, 3572, 3573, 3577, 3599, 3625, 3708, 3719, 4212, 4214, 4249, 8645, 8646, 8666, 26414, 26550, 26551, 26562, 29133]
GENERATED = [4139]
PINS = (
    "215580d513da92e578264628ecf2d13edf797ae9a8a9501f5906a3103e23e595",
    "76bfb6fadeaf44e144606f7d96afb4c826fdbff039926839581fc56bb531cf24",
    "ff14996aa307fc8a424d0d7599d71ebd6dc16a514210f810b04693986b695dda",
    "7f3badd4195858b989865197eb0f78a7b2714ecfed1a2672b2bb66895246d4ef",
)
ERRORS = {'42704': [3373, 3425, 3572, 3573, 3577, 3708, 4249, 8645, 8646], '0A000': [3392], '42883': [3399, 3400, 3402, 3403, 3454, 3525, 3719, 4214, 8666, 26562, 29133], '42P01': [3455, 3456], '3F000': [3599], '42P13': [3625], '22023': [26414, 26550, 26551]}

def changed():
    return changed_inputs(INDICES, ERRORS)


def standalone_registration(row):
    """Two creation refusals now precede the first-use lookup pass."""
    claim = row["staticContract"]
    name, state, detail, obligations = {
        "two-as-strings": ("test1", "42P13", None, ["one-sql-body"]),
        "transform": ("sql_func_with_transform", "42704", ["INTEGER"], ["type-oids", "language-transforms"]),
    }[claim["rule"]]
    code = "postgresql." + state
    require(row["standaloneRoutine"] == dict(languages=["sql"], routine=name, rule="registration")
            and row["priorDiagnostic"]["code"] == "language_routine.catalog" and row["externalConditions"]
            and row["status"] == ("invalid" if row["assurance"] == "declarative" else "rejected")
            and row["stage"] == "sql-creation" and row["diagnostic"]["code"] == code
            and row["evidence"] == "none" and "bodyLookup" not in row and "outputRoutine" not in row, row)
    require(claim["kind"] == "sql-installation" and claim["stage"] == "conditional-sql-creation"
            and claim["routine"] == name and claim["detail"] == detail and claim["conditions"]
            and claim["obligations"] == ["languageRoutineState", *obligations]
            and claim["freshRegistration"] == dict(status="invalid", diagnostic=code), claim)
    return claim["freshRegistration"]


def previous(row):
    if "standaloneRoutine" in row:
        standalone_registration(row)
        diagnostic = row["priorDiagnostic"]
    elif "bodyLookup" in row:
        diagnostic = row["bodyLookup"]["priorDiagnostic"]
    else:
        return row
    keep = {k: row[k] for k in ("assurance", "profile", "staticContract", "inlineCompilation") if k in row}
    old = dict(keep, status="unsupported", evidence="none", diagnostic=diagnostic)
    return dict(sorted(old.items()))


def spellings(binary, path, pairs, docs, baseline):
    for env in [EMPTY, dict(EMPTY, rawModeVariables=[])]:
        for n in [1, 2]:
            rows = typed(binary, path, [p[n] for p in pairs], env)
            for old, new in zip(docs, rows, strict=True):
                expected = normalized(old["static"])
                if env != EMPTY and "doBlock" in old["ast"]:
                    del expected["staticContract"]
                require(old["ast"] == new["ast"] and old["canonical"] == new["canonical"]
                        and expected == normalized(new["static"]), (env, old["source"], expected, new["static"]))
                if "doBlock" in old["ast"]:
                    comp = new["static"]["inlineCompilation"]
                    require(comp["status"] == "valid" and comp["stage"] == "plpgsql-inline-compilation"
                            and comp["source"] and (comp["source"] in new["source"] or
                            comp["source"].replace("'", "''") in new["source"]), comp)


def observe(db, ast, query):
    import psycopg
    from psycopg import sql
    # Only the pinned zero-argument utilities can run. Their first lookup
    # fails locally before any catalog mutation or remote access.
    require(db.execute("""SELECT NOT EXISTS (SELECT FROM pg_subscription)
        AND NOT EXISTS (SELECT FROM pg_roles WHERE rolname LIKE 'regress_%')
        AND NOT EXISTS (SELECT FROM pg_proc WHERE proname IN ('connection_parameters','dblink'))""").fetchone()
        == (True,), "expected the bootstrap database")
    definition = (ast.get("routine") or ast.get("routineDeclaration") or {}).get("definition")
    result = dict(stage="sql-creation" if definition else
                  "inline-handler" if "doOptions" in ast else "plpgsql-first-use", registration=None)
    try:
        with db.transaction(force_rollback=True):
            db.execute(query)
            if definition:
                name = definition["name"]
                fact, = db.execute("""SELECT prokind, prolang::int, prorettype::int, proargtypes::oid[]::int[],
                                            prosecdef FROM pg_proc
                    WHERE pronamespace='public'::regnamespace AND proname=%s""", (name,)).fetchall()
                kind, language, output, args, security = fact
                result.update(registration=dict(status="valid", languageOid=language, resultOid=output,
                                                argumentOids=args), kind=kind, securityDefiner=security)
                if kind != "w":
                    require(name in {"dogrant_ok", "unwanted_grant", "func", "proc_with_utility_stmt"}
                            and not args and kind in ("f", "p"), fact)
                    result["stage"] = "sql-invocation"
                    call = "CALL public.{}()" if kind == "p" else "SELECT public.{}()"
                    db.execute(sql.SQL(call).format(sql.Identifier(name)))
            result["state"] = "00000"
    except psycopg.Error as error:
        result["state"] = error.sqlstate
        if result["stage"] == "sql-creation":
            result["registration"] = dict(status="invalid", diagnostic="postgresql." + error.sqlstate)
    return result


def inspect(row, native):
    if row["staticContract"].get("rule") in {"two-as-strings", "transform"}:
        require(standalone_registration(row) == native["registration"]
                and native["stage"] == "sql-creation", (row, native))
        return
    lookup = row["bodyLookup"]
    require(row["stage"] == lookup["stage"] == native["stage"], (row, native))
    if row["staticContract"]["kind"] == "sql-installation":
        require(lookup["registration"] == native["registration"] == row["staticContract"]["freshRegistration"],
                (row, native))
    elif native["stage"] == "sql-creation":
        require(native["registration"]["diagnostic"] == row["diagnostic"]["code"], (row, native))
    elif native["stage"] == "plpgsql-first-use":
        require(row["inlineCompilation"]["status"] == "valid", row)


def controls(args, db, path):
    name = "catalog_absent_fn"
    q = f"CREATE FUNCTION public.lookup_check(int) RETURNS int LANGUAGE SQL AS 'SELECT {name}($1)'"
    definition = f"CREATE FUNCTION public.{name}(int) RETURNS int LANGUAGE SQL AS 'SELECT $1'"
    for installed in [False, True]:
        registry = dict(searchPath=["public"], definitions=[definition] if installed else [])
        row, = typed(args.binary, path, [q], dict(EMPTY, routineRegistry=registry))
        require("bodyLookup" not in row["static"] and
                row["static"]["status"] == ("valid" if installed else "invalid"), row["static"])
        with db.transaction(force_rollback=True):
            if installed:
                db.execute(definition)
            from transition_replay import execute
            require(execute(db, q) == ("00000" if installed else "42883"), q)


if __name__ == "__main__":
    replay(__doc__, INDICES, GENERATED, PINS, previous, changed(), observe, inspect, controls,
           direct_check=both_tiers, spelling_check=spellings)
