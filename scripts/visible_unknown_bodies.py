"""Competing signatures and bare NULL in SELECT, SQL and PL/pgSQL bodies."""
from collections import Counter

from array_json_overloads import typed_report, verify_visible
from check_array_dimensions_cli import programs
from check_domain_production_pairs_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_range_literal_bodies_cli import native as native_body
from check_session_parameters_cli import direct
from check_visible_scalar_catalog_cli import PATHS
from check_visible_variadic_cli import observe


def definitions():
    return [f"CREATE FUNCTION public.{header} RETURNS integer LANGUAGE SQL AS $$SELECT 42$$"
            for header in ("abs(text)", "abs(VARIADIC text[])", "gcd(VARIADIC text[])",
                           "to_hex(text, integer DEFAULT 42)", "mod(integer, boolean)",
                           "length(integer)", "length(text)")]


def expressions():
    # TEXT can outrank numeric inputs even from a later namespace. For
    # mod the unknown slot has conflicting categories and the one known
    # integer supplies the final inference. For length both paths return
    # integer, so checking only the descriptor would miss a wrong winner.
    yield "abs", "NULL", "public"
    yield "gcd", "NULL, NULL", "public"
    yield "to_hex", "NULL", "public"
    yield "mod", "1, NULL", "pg_catalog"
    yield "length", "NULL", None


def cases():
    for name, args, winner in expressions():
        for kind, sql in programs("integer", f"{name}({args})"):
            yield name, len(args.split(", ")), winner, kind, sql


def native(db, path, inputs):
    evidence, bindings = [], {}
    for name, arity, winner, kind, sql in inputs:
        if kind == "select":
            state, binding, collation = observe(db, path, (name, arity, False, sql))
            require(state == "00000" and binding["schema"] == (winner or path[0])
                    and binding["result"] == "integer" and collation is None, (sql, path, binding))
            bindings[name] = binding
            evidence.append(binding)
        else:
            answer = native_body(db, kind, sql)
            require(answer == ("00000", None if kind == "do" else "00000"), (sql, path, answer))
            evidence.append(answer)
    return evidence, bindings


SOURCES = "a7313b815b41b246476474bf5b803a3e4d3868c743ebce116c0b0c294531a0cc"
SYNTAX = "dc76444b0738562db28a080b44bdf5d7faf94735d0be83fa9adecf647b0ae1e8"
DEFERRED = "276659ac86e1183e830580205b9088769ea67703b7d036930c85b1fe375a1479"
NATIVE = {
    "implicit": "91c80d018ef98058965a8e901446e53662fb487fae9bcbf628b9b8b64baf3c6e",
    "publicFirst": "178d328c88b277c35e68416a94e59954a61bee260f62493bc3ac8cf729435918",
}


def prior_report(kind, sql):
    diagnostic = dict(code="function_signature",
                      message="A scalar function has a competing signature on the supplied search path")
    prior = dict(status="unsupported", evidence="none", assurance="declarative",
                 profile="sqlean-basic-select-v0.37", diagnostic=diagnostic)
    if kind == "do":
        prior["inlineCompilation"] = dict(source=sql.split("$$")[1], stage="plpgsql-inline-compilation",
                                          status="valid")
    return prior


def check(db, binary, snapshot):
    inputs = list(cases())
    require(fingerprint([definitions(), inputs]) == SOURCES, "changed NULL body cases")
    require(fingerprint([prior_report(kind, sql) for *_, kind, sql in inputs]) == DEFERRED,
            "changed earlier NULL body obligations")
    profiles, stages, reports = {}, Counter(), []
    with db.transaction(force_rollback=True):
        for ddl in definitions():
            db.execute(ddl)
        for mode, path in PATHS.items():
            db.execute("SET LOCAL search_path = " + ", ".join(path))
            effective = ["pg_catalog", "public"] if mode == "implicit" else path
            schema = dict(tables=[], routineRegistry=dict(searchPath=path, definitions=definitions()))
            rows = typed(binary, snapshot, [sql for *_, sql in inputs], schema)
            require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX, "NULL syntax drift")
            rendered = typed(binary, snapshot, [r["canonical"] for r in rows], schema)
            canonical = [(*case[:-1], r["canonical"]) for case, r in zip(inputs, rows, strict=True)]
            observations, bindings = native(db, effective, inputs)
            require(native(db, effective, canonical) == (observations, bindings)
                    and fingerprint(observations) == NATIVE[mode], (mode, observations))
            profiles[mode] = dict(nativeSha256=NATIVE[mode], bindings=bindings)
            for (name, _, _, kind, sql), first, second in zip(inputs, rows, rendered, strict=True):
                require(first["source"] == sql and first["ast"] == second["ast"]
                        and first["canonical"] == second["canonical"],
                        (mode, kind, sql))
                stages[kind] += 1
                pair = []
                for row in (first, second):
                    text = row["source"]
                    contract = direct(binary, snapshot, text, "contract")
                    checked = direct(binary, snapshot, text, "checked")
                    verify_visible(kind, 23, bindings[name], text, contract, checked)
                    typed_report(kind, "resolved", row, contract)
                    reports.append((row["static"], contract, checked))
                    pair.append((contract, checked))
                require(pair[0] == pair[1], ("body round trip", mode, sql, pair))
    total = sum(stages.values())
    require(total == 80 and len(stages) == 8 and set(stages.values()) == {10}, stages)
    return dict(contexts=total, resolvedValid=total, stages=stages, profiles=profiles,
                nativeChecks=2*total, typedChecks=2*total, assuranceChecks=4*total,
                priorReportsPerPathSha256=DEFERRED, sourcesSha256=SOURCES,
                syntaxSha256=SYNTAX, reportsSha256=fingerprint(reports))
