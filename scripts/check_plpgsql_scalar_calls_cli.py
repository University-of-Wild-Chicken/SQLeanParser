#!/usr/bin/env python3
"""Exercise six PL/pgSQL scalar programs over named types with PostgreSQL 16.15."""
import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES, invoke
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import fingerprint, typed
from check_plpgsql_catalog_bodies_cli import SETUP, EXP, CUSTOM, ENUM
from check_plpgsql_source_bodies import complete_definitions
from check_postgresql_grammar_cli import require

TARGETS = {
    (CUSTOM, 26): ("func_int_custom", "int_custom", "identity"),
    (ENUM, 238): ("echo_me", "rainbow", "enum"),
    (EXP, 165): ("myintne", "myint", "negate"),
    **{(EXP, line): ("myinteq", "myint", "integer-equality") for line in (155, 228, 265)},
}
PIN = "c4daca2ddab1ddefc8225261fffa150366004a7c6e786f6e1406ae9fb78d8313"
VALUES = [None, -2147483648, -1, 0, 1, 2147483647]


def sources(binary):
    pairs = {}
    for (source, _, line, sql), *_ in complete_definitions([])[2]:
        key = source, line
        if key not in TARGETS:
            continue
        a = typed(binary, sql)
        b = typed(binary, a["canonical"])
        require(key not in pairs and a["ast"] == b["ast"] and a["canonical"] == b["canonical"], key)
        pairs[key] = sql, a["canonical"]
    require(pairs.keys() == TARGETS.keys() and fingerprint(list(pairs.items())) == PIN,
            ("unreviewed scalar pairs", fingerprint(list(pairs.items()))))
    return pairs


def check(text, file, env, mode, expected):
    file.write_text(json.dumps(env))
    flags = ["--schema", str(file)]
    for level in ("contract", "checked"):
        p = invoke(["--assurance", level, *flags], stdin=text)
        doc = json.loads(p.stdout)
        creation = doc.pop("creationAssurance")
        from check_plpgsql_creation_actions_cli import check_registration
        check_registration(EXE, env, text, creation)
        require(EXIT_CODES[doc["status"]] == p.returncode and
                doc["stage"] == "plpgsql-body", (text, doc))
        actual = doc
        if mode == "open":
            from plpgsql_body_context import symbolic_body
            doc = symbolic_body(doc)
        if mode == "call":
            require(doc["scalarInvocation"] == expected and doc["externalConditions"], (text, env, expected, doc))
            require(doc["status"] == ("valid" if level == "contract" else "checked"), doc)
        else:
            require(doc["status"] == "unsupported" and "scalarInvocation" not in doc, (doc, env))
            if mode == "open":
                fact = doc["staticContract"]
                require(all(fact[k] == v for k, v in expected.items()) and fact["kind"] == "scalar-input"
                        and "registration" not in fact and fact["invocation"] == "unresolved", fact)
            else:
                require(doc["diagnostic"]["code"] == "plpgsql_scalar_input", (text, env, doc))
        if level == "contract":
            result = {**creation, "bodyAssurance": actual}
    proc = invoke(["--postgres-typed", *flags], stdin=text)
    item, = json.loads(proc.stdout)["statements"]
    require(not proc.returncode and item["static"] == result, (text, env, result, item))
    return result


def observations(db, fn, rule):
    if rule == "enum":
        labels = [r[0] for r in db.execute("""
            SELECT enumlabel FROM pg_enum WHERE enumtypid='rainbow'::regtype ORDER BY enumsortorder
        """)]
        meta = dict(type="rainbow", representation="enum", labels=labels)
        for v in [None, *labels]:
            yield meta, [v], db.execute("SELECT echo_me(%s::rainbow)", [v]).fetchone()[0]
    elif rule == "identity":
        for v in VALUES:
            raw = db.execute("SELECT func_int_custom(%s::text::int_custom)::text", [v]).fetchone()[0]
            yield dict(type="int_custom", representation="binary-int4"), [v], int(raw) if raw is not None else None
    else:
        meta = dict(type="myint", representation="binary-int4")
        for x, y in product(VALUES, repeat=2):
            args = [x, y]
            q = f"SELECT {fn}(a,b),myinteq(a,b) FROM (VALUES (%s::int::myint,%s::int::myint)) AS s(a,b)"
            answer, inner = db.execute(q, args).fetchone()
            binding = meta if rule == "integer-equality" else dict(meta, function="myinteq", arguments=args, result=inner)
            yield binding, args, answer


def exercise(db, file, pairs, verify=check):
    counts = Counter()
    with db.transaction(force_rollback=True):
        db.execute(SETUP)
        for key, (fn, name, rule) in TARGETS.items():
            header = dict(type=name, rule=rule)
            both = []
            for i, text in enumerate(pairs[key]):
                results = [verify(text, file, dict(tables=[]), "open", header)]
                # Check the wrapper against each version of its callee at the same inputs.
                for line in ([155, 228, 265] if rule == "negate" else [None]):
                    with db.transaction(force_rollback=True):
                        if line:
                            db.execute(pairs[(EXP, line)][i])
                        db.execute(text)
                        for meta, args, value in observations(db, fn, rule):
                            env = dict(tables=[], plpgsqlScalarInput=meta, routineInvocationArguments=args,
                                       routineInvocationNulls=[x is None for x in args])
                            results.append((value, verify(text, file, env, "call", dict(header, value=value))))
                            counts[rule] += 1
                invalid = [dict(env, plpgsqlScalarInput=dict(meta, type="other")),
                           dict(env, plpgsqlScalarInput=dict(meta, extra=True)),
                           dict(env, routineInvocationNulls=[True] * len(args)),
                           dict(env, routineInvocationArguments=[]),
                           dict(env, routineInvocationArguments=(["absent"] if rule == "enum"
                                                                 else [2147483648, *args[1:]]))]
                if rule == "enum":
                    invalid.extend(dict(env, plpgsqlScalarInput=dict(meta, labels=v))
                                   for v in (["a", "a"], ["𐌀" * 16]))
                if rule == "negate":
                    invalid.extend(dict(env, plpgsqlScalarInput=dict(meta, **bad))
                                   for bad in (dict(result=1), dict(function="different"), dict(arguments=[1, 2])))
                for env in invalid:
                    results.append(verify(text, file, env, "guard", header))
                    counts["guard"] += 1
                both.append(results)
            require(both[0] == both[1], key)
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    pairs = sources(EXE)
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        counts = exercise(db, Path(tmp) / "schema.json", pairs)
    require(counts == {"identity": 12, "enum": 14, "integer-equality": 216, "negate": 216, "guard": 70}, counts)
    print("Named PL/pgSQL scalar calls", dict(counts))


if __name__ == "__main__":
    main()
