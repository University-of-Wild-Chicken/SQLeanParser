#!/usr/bin/env python3
"""Check PL/pgSQL FOREACH failures independent of array values and types."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_body_corpus import SOURCE, statements
from check_plpgsql_foreach_entry_cli import PINS
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance


EMPTY = {"tables": []}
INTS = dict(EMPTY, routineInvocationTypes=["integer[]"])
TEXTS = dict(EMPTY, routineInvocationTypes=["text[]"])
DECL = {"integer": "a int", "integer[]": "a int[]", "record": "a record", "integer,integer": "a int; b int"}
# Three different sets of possible first errors. The empty array has rank
# zero. An empty array cannot bypass the target test at SLICE 0.
FULL = ["22004", "2202E", "42804"]
RANK = ["22004", "2202E"]
ARRAY = ["22004", "42804"]
PIN = "ac971f5f9208b036c14365bc7b9c7366d8e62549a28a00b598335f2574e92817"
OBSERVED = "1a188d0042ee032402245e6f54a5214d12fe5632d1d573c286135b488dddd5f1"


def cases():
    sql, = [s for _, line, s in statements(SOURCE.read_text()) if line == 3979]
    yield "upstream", sql, "integer", 1, FULL
    for target, n, codes in [
        ("integer", 2, FULL), ("integer", 6, FULL), ("integer[]", 0, ARRAY),
        ("record", 1, FULL), ("integer,integer", 1, FULL),
        ("integer", 7, RANK), ("integer[]", 7, RANK), ("integer[]", 2147483647, RANK),
    ]:
        dest = "a,b" if target == "integer,integer" else "a"
        yield "boundary", definition(DECL[target], dest, n), target, n, codes
    # At least one successful call for every guard. A handler can absorb
    # the otherwise inevitable exception. STRICT can suppress entry.
    for sql in (
        definition("a int", "a", 0),
        definition("a int[]", "a", 1),
        definition("a int[]", "a", 6),
        definition("a int", "a", 1, handler="EXCEPTION WHEN OTHERS THEN RETURN;"),
        definition("a int", "a", 1) + " STRICT",
        definition("a int", "a", 1, prefix="RETURN;"),
    ):
        yield "guard", sql, None, None, []


def definition(decl, target, n, handler="", prefix=""):
    return ("CREATE FUNCTION foreach_test(anyarray) RETURNS void LANGUAGE plpgsql AS $$ "
            f"DECLARE {decl}; BEGIN {prefix} FOREACH {target} SLICE {n} IN ARRAY $1 "
            f"LOOP NULL; END LOOP; {handler} END; $$")


def arguments():
    yield "NULL::integer[]", None
    yield "NULL::text[]", None
    yield "ARRAY[]::integer[]", 0
    yield "ARRAY[NULL::text]", 1
    yield "'[-2:-1]={1,2}'::integer[]", 1
    yield "ARRAY[ROW(1,2)::pair]", 1
    for rank in range(1, 7):
        yield "array_fill(42, ARRAY[" + ",".join(["1"] * rank) + "])", rank


def observe(db, text, width, codes):
    result = []
    with db.transaction(force_rollback=True):
        db.execute(text)
        for arg, rank in arguments():
            try:
                with db.transaction(force_rollback=True):
                    db.execute(f"SELECT foreach_test({arg})")
                actual = "00000"
            except psycopg.Error as exc:
                actual = exc.sqlstate
            if codes:
                expected = "22004" if rank is None else "2202E" if rank < width else "42804"
                require(actual == expected, (text, arg, expected, actual))
            result.append((arg, actual))
    found = {code for _, code in result}
    require(found == set(codes) if codes else "00000" in found, (text, result))
    return result


def check(args, path, forms, env, target, width, codes):
    from check_plpgsql_creation_actions_cli import check_registration
    left, right = typed(args.binary, path, forms, env)
    require(left["ast"] == right["ast"] and left["static"] == right["static"]
            and left["canonical"] == right["canonical"] == forms[1], forms)
    for text in forms:
        for tier, bad in (("contract", "invalid"), ("checked", "rejected")):
            body = assurance(args.binary, text, tier, path)
            creation = body.pop("creationAssurance")
            check_registration(args.binary, env, text, creation)
            require(body["stage"] == "plpgsql-body", (text, creation, body))
            if tier == "contract":
                require(dict(creation, bodyAssurance=body) == left["static"], (text, env, body))
            if not codes or args.baseline:
                require("foreachRejection" not in body, (text, env, body))
                if env == EMPTY:
                    require(body["status"] == "unsupported"
                            and body["diagnostic"]["code"] == "routine_plpgsql_arguments", (text, env, body))
                elif target == "integer[]" and width > 6 and env == INTS:
                    require(body["status"] == ("valid" if tier == "contract" else "checked"), (text, body))
                else:
                    require(body["status"] == "unsupported", (text, body))
            else:
                require(body["status"] == bad and body["diagnostic"]["code"] == "plpgsql_foreach_rejection"
                        and body["externalConditions"] and "staticContract" not in body
                        and "foreachInvocation" not in body, (text, env, body))
                require(body["foreachRejection"] == dict(
                    target=target, slice=width, scope="every-array", stage="function-invocation",
                    possibleSqlstates=codes, iterations=0, notices=[]), (text, env, body))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    inputs, results, notices = [], [], []
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        db.execute("CREATE TYPE pair AS (a int, b int)")
        db.add_notice_handler(lambda n: notices.append(n.message_primary))
        path = Path(tmp) / "schema.json"
        for mode, sql, target, width, codes in cases():
            row, = typed(args.binary, path, [sql], EMPTY)
            forms = [sql, row["canonical"]]
            if mode == "upstream":
                require((digest(sql.encode()), digest(forms[1].removesuffix(";").encode())) == PINS[3979], forms)
            envs = [EMPTY, INTS, TEXTS] if codes else [EMPTY]
            for env in envs:
                check(args, path, forms, env, target, width, codes)
            inputs.append((mode, forms, envs, target, width, codes))
        given = digest(encoded(inputs))
        require(given == PIN, ("changed FOREACH population", given))
        for _, forms, _, _, width, codes in inputs:
            left, right = (observe(db, form, width, codes) for form in forms)
            require(left == right and not notices, (forms, left, right, notices))
            results.extend((left, right))
    observed = digest(encoded(results))
    print("PL/pgSQL FOREACH", dict(Counter(i[0] for i in inputs)), "calls", sum(map(len, results)), given, observed)
    require(observed == OBSERVED, "changed FOREACH outcomes")


if __name__ == "__main__":
    main()
