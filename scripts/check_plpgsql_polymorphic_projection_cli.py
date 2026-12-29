#!/usr/bin/env python3
"""Compare PL/pgSQL subscript constructors, vector casts and NOTICE with PostgreSQL 16.15."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_polymorphic_entry_cli import EXPECTED, INPUTS, PINS
from check_plpgsql_polymorphic_return_cli import ARRAYS, SCALARS, EMPTY, definition, original
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance

REVIEWED = "93f1618e43cf222f65539066c034dce6b2c76299556b1860eaaad91c74eda764"
OBSERVED = "4f4a6835406af2c9bf3860ec585aefafefb9ec81d79bbc90899834585f4c3922"
SETUP = [
    "CREATE TYPE pair AS (n integer, s text)",
    "CREATE TYPE color AS ENUM ('red','blue')",
    "CREATE DOMAIN nn AS integer NOT NULL",
    "CREATE DOMAIN short_array AS integer[] CHECK (cardinality(VALUE) < 4)",
]
ORDINARY = [s for s in ARRAYS if not s.endswith("vector")] + [
    "ARRAY[ROW(NULL,NULL)::pair]", "ARRAY['{a,b}',NULL::text]", "'[0:1]={-10,20}'::int[]",
    "'[0:1][-1:-1]={{8},{6}}'::integer[]", "ARRAY[4]::short_array", "ARRAY[]::text[]",
    "ARRAY['2004-02-29'::date]", "ARRAY[NULL::numeric]", "NULL::text[]"]
NOTICES = SCALARS + [
    "NULL::text", "TRUE", "FALSE", "''::text", "'% %'::text", "'<NULL>'::text", "'é漢'::text",
    "'[0:1]={4,7}'::integer[]", "ARRAY[[1,2],[3,4]]", "ROW(1,'abc'::text)", "'7 0'::int2vector"]
VECTORS = ["int2vector", "oidvector"]
READ = ["index", 1, 1]


def plans():
    for n, name in [(1256, "rwagg_sfunc"), (1263, "rwagg_finalfunc"), (1192, "snoop")]:
        path, _, (op,) = EXPECTED[n]
        yield original(n), n, name, INPUTS[n], path, op, n == 1263
    yield (definition("a anyarray", "anyarray", "ARRAY[a[0],a[1],a[3]]"), 0, "project",
           ["anyarray"], "return", ["array", ["index", 1, 0], READ, ["index", 1, 3]], False)
    yield (definition("anyarray", "anyarray", "pg_catalog.array_fill($1[0], ARRAY[2])", True),
           0, "project", ["anyarray"], "array-fill", ["array", ["index", 1, 0], ["index", 1, 0]], True)
    notice = ("CREATE FUNCTION emit(x anyelement) RETURNS boolean STRICT LANGUAGE plpgsql AS $$ "
              "BEGIN RAISE NOTICE 'got % done', x; RETURN false; END $$")
    yield notice, 0, "emit", ["anyelement"], "boolean", ["notice", "got ", 1, " done", False], True


def reports(binary, path, forms, schema, baseline=False):
    from check_plpgsql_creation_actions_cli import check_registration
    left, right = typed(binary, path, forms, schema)
    require(left["ast"] == right["ast"] and left["static"] == right["static"] and
            left["canonical"] == right["canonical"] == forms[1], (forms, schema))
    for form in forms:
        for tier in ("contract", "checked"):
            result = assurance(binary, form, tier, path)
            creation = result.pop("creationAssurance")
            if baseline:
                require(creation["stage"] == "plpgsql-creation" and creation["status"] == "unsupported", creation)
            else:
                check_registration(binary, schema, form, creation)
            require(result["stage"] == "plpgsql-body", result)
            if tier == "contract":
                require(left["static"] == dict(creation, bodyAssurance=result), result)
            yield tier, result


def check_body(args, path, forms, types, plan, op, strict):
    notice = op[0] == "notice"
    output = "boolean" if notice else "anyarray"
    scope = "all-resolved-calls" if notice else "ordinary-array-bindings"
    fact = dict(inputs=types, operation=op, result=output, scope=scope, stage="function-invocation", strict=strict)
    ordinary = list(reports(args.binary, path, forms, EMPTY, args.baseline))
    no_vars = list(reports(args.binary, path, forms, dict(EMPTY, rawModeVariables=[]), args.baseline))
    if args.baseline:
        for _, doc in no_vars:
            require(doc["status"] == "unsupported" and "staticContract" not in doc and
                    doc["diagnostic"]["code"] == "routine_polymorphic_invocation", doc)
    else:
        require(no_vars == ordinary, ("raw variables changed result", forms))
    for tier, body in ordinary:
        if args.baseline:
            require("polymorphicReturn" not in body and "invocationAssurance" not in body, body)
            pending = body
        else:
            require(body["status"] == ("valid" if tier == "contract" else "checked") and
                    body["evidence"] == ("declarative-derivation" if tier == "contract" else "checker-acceptance")
                    and "staticContract" not in body and "diagnostic" not in body and body["externalConditions"]
                    and body["polymorphicReturn"] == fact, (body, fact))
            pending = body["invocationAssurance"]
        proof = pending["staticContract"]
        require(pending["status"] == "unsupported" and pending["evidence"] == "none" and
                pending["diagnostic"]["code"] == "routine_polymorphic_invocation" and
                proof["kind"] == "plpgsql-polymorphic" and proof["path"] == plan and
                proof["inputs"] == types and proof["outputs"] == [output] and proof["tokens"] == [op] and
                proof["strict"] == strict and proof["obligations"] and proof["conditions"], (forms, pending))


def check_vector(args, path, forms, n, strict, plan):
    for typ in VECTORS:
        for flags in (None, [True] * n, [False] * n):
            spelling = "pg_catalog." + typ if flags and flags[0] else typ
            context = dict(EMPTY, routineInvocationTypes=[spelling] * n)
            if flags:
                context["routineInvocationNulls"] = flags
            observed = list(reports(args.binary, path, forms, context))
            if flags is None:
                no_vars = list(reports(args.binary, path, forms, dict(context, rawModeVariables=[])))
                require(no_vars == observed, ("raw variables changed vector result", forms, context))
            for tier, doc in observed:
                if args.baseline or (strict and not flags):
                    require(doc["status"] == "unsupported" and "vectorConversion" not in doc and
                            doc["diagnostic"]["code"] == "routine_polymorphic_binding", (context, doc))
                    continue
                skip = strict and flags[0]
                if skip:
                    require(doc["status"] == ("valid" if tier == "contract" else "checked")
                            and doc["routineBodySkipped"] is True and "diagnostic" not in doc, doc)
                else:
                    require(doc["status"] == ("invalid" if tier == "contract" else "rejected") and
                            doc["diagnostic"]["code"] == "postgresql.22P02" and
                            "routineBodySkipped" not in doc, doc)
                site = "strict-bypass" if skip else "assignment" if plan == "local-type" else "return"
                require(doc["vectorConversion"] == dict(site=site, type=typ, skipped=skip, strict=strict)
                        and doc["externalConditions"], (context, doc))


def outside(binary, path, forms, n):
    types = ["oidvector"] * n
    contexts = [
        dict(routineInvocationTypes=types, routineInvocationNulls=[False] * n, other=True),
        dict(routineInvocationTypes=types, routineInvocationNulls=[]),
        dict(routineInvocationTypes=types, routineInvocationNulls=[True] * (n + 1)),
        dict(routineInvocationTypes=types + ["oidvector"]),
    ]
    if n == 2:
        contexts.append(dict(routineInvocationTypes=["int2vector", "oidvector"]))
    for schema in contexts:
        for _, doc in reports(binary, path, forms, dict(EMPTY, **schema)):
            require(doc["status"] == "unsupported" and "vectorConversion" not in doc and
                    "polymorphicReturn" not in doc, (schema, doc))


def observed_vector(db, call, typ, skip, local):
    try:
        with db.transaction(force_rollback=True):
            value = db.execute(f"SELECT pg_typeof(a)::text, a::text FROM (SELECT {call} AS a) s").fetchone()
            require(skip and value == (typ, None), (call, value))
            return value
    except psycopg.Error as exc:
        site = "at assignment" if local else "while casting return value"
        require(not skip and exc.sqlstate == "22P02" and site in (exc.diag.context or ""), (call, exc))
        return (exc.sqlstate, site)


def arrays(db, name, n, plan, op, strict):
    def value(expr):
        return db.execute(f"SELECT pg_typeof(v)::text, array_dims(v), v::text FROM (SELECT {expr} AS v) s").fetchone()

    def call(expr):
        return name + "(" + ",".join([expr] * n) + ")"

    for a in ORDINARY:
        actual = value(call(a))
        fields = [f"({a})[{i}]" for _, _, i in op[1:]]
        # Compare a fill with a direct constructor. For a constructor,
        # concatenate one-element fills at the individual subscripts.
        direct = (" || ".join(f"array_fill({cell},ARRAY[1])" for cell in fields)
                  if plan == "return" else "ARRAY[" + ",".join(fields) + "]")
        if strict and a.startswith("NULL::"):
            direct = a
        expected = value(direct)
        require(actual == expected, (call(a), actual, expected))
        yield actual
    for typ in VECTORS:
        for expr in (f"NULL::{typ}", f"'4 8'::{typ}", f"''::{typ}"):
            yield observed_vector(db, call(expr), typ, strict and expr.startswith("NULL::"), plan == "local-type")
    for expr in ("ARRAY[ROW(1)]", "1"):
        try:
            with db.transaction(force_rollback=True):
                db.execute(f"SELECT {call(expr)}")
        except psycopg.Error as exc:
            if expr == "1":
                require(exc.sqlstate == "42883", (expr, exc))
            else:
                require(exc.sqlstate == "0A000" and "compilation" in (exc.diag.context or ""), (expr, exc))
            yield exc.sqlstate
        else:
            raise AssertionError(call(expr))


def notices(db, name, op, strict):
    _, lead, _, tail, result = op
    messages = []

    def receive(diag):
        messages.append((diag.sqlstate, diag.message_primary))

    db.add_notice_handler(receive)
    try:
        for expr in NOTICES:
            # %s, like RAISE, uses the type output function. A Boolean
            # cast to text would spell t and f as true and false.
            text, = db.execute(f"SELECT CASE WHEN pg_column_size({expr}) IS NULL THEN NULL "
                               f"ELSE format('%s', {expr}) END").fetchone()
            messages.clear()
            actual, = db.execute(f"SELECT {name}({expr})").fetchone()
            if strict and text is None:
                require(actual is None and not messages, (expr, actual, messages))
            else:
                want = lead + ("<NULL>" if text is None else text) + tail
                require(actual == result and messages == [("00000", want)], (expr, actual, messages))
            yield actual, messages.copy()
    finally:
        db.remove_notice_handler(receive)


def native(db, form, name, n, plan, op, strict):
    with db.transaction(force_rollback=True):
        db.execute(form)
        if op[0] == "notice":
            return list(notices(db, name, op, strict))
        return list(arrays(db, name, n, plan, op, strict))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    inputs = []
    outcomes = []
    with TemporaryDirectory() as directory, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        path = Path(directory) / "schema.json"
        for command in SETUP:
            db.execute(command)
        for sql, line, name, types, plan, op, strict in plans():
            row, = typed(args.binary, path, [sql], EMPTY)
            forms = [sql, row["canonical"]]
            if line:
                require(digest(forms[1].removesuffix(";").encode()) == PINS[line][2], forms)
            check_body(args, path, forms, types, plan, op, strict)
            if op[0] != "notice":
                check_vector(args, path, forms, len(types), strict, plan)
                outside(args.binary, path, forms, len(types))
            inputs.append((forms, line, name, types, plan, op, strict))
        checksum = digest(encoded((inputs, SETUP, ORDINARY, NOTICES, VECTORS)))
        require(checksum == REVIEWED, ("changed regression material", checksum))
        for forms, _, name, types, plan, op, strict in inputs:
            left, right = [native(db, form, name, len(types), plan, op, strict) for form in forms]
            require(left == right, (name, left, right))
            outcomes.extend((left, right))
    checksum = digest(encoded(outcomes))
    print("PostgreSQL 16.15 PL/pgSQL constructors and notices", len(inputs), "definitions",
          sum(map(len, outcomes)), "native calls", checksum)
    require(checksum == OBSERVED, ("unexpected native results", checksum))


if __name__ == "__main__":
    main()
