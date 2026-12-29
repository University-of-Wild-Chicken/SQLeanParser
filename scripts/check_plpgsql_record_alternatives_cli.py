#!/usr/bin/env python3
"""Compare complete PL/pgSQL record alternatives with PostgreSQL 16.15 calls."""
import argparse
from pathlib import Path
import struct
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_concrete_entry_cli import programs
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance

REVIEWED = "04b7678e51cd7ef9e5c9bf0961b725373a7833e1d4238db8d2467a7e954c4ca3"
TABLES = [dict(schema="public", name="samples", exposeUnqualified=True,
               columns=[dict(name="val", type="int", nullable=True)])]
LOW, HIGH = -2147483648, 2147483647
FALLBACK = ["int", "numeric", "text"]
TRIPLE = ["int"]*3
WRONG = ["int", "numeric(8,0)", "text"]


def fact(op, oids, context="anonymous", scope="all-int4", many=False):
    return dict(stage="function-invocation", selector=op, context=context,
                scope=scope, set=many, reachableOids=oids)


def cases():
    sources = programs()
    for line, name in [(1545, "test_ret_rec_dyn"), (1526, "test_ret_set_rec_dyn")]:
        many = line == 1526
        both = [[23, 1700, 25], [23, 23, 23]]
        fixed = fact("greater-than", both, "columns", many=many)
        # (metadata, former diagnostic, result, expected proof, descriptor, bindings)
        rows = [
            ({}, "plpgsql_record_assignment", "outside" if many else "valid",
             None if many else dict(fixed, context="anonymous"), None, [] if many else [None, LOW, 10, 11, HIGH]),
            (dict(routineResultContext="target-list"), "plpgsql_record_assignment", "0A000" if many else "valid",
             dict(fixed, context="target-list"), None, [None, LOW, 10, 11, HIGH]),
            (dict(tables=TABLES, routineResultContext="target-list", routineInvocationArguments=[11]),
             "plpgsql_record_assignment", "0A000" if many else "valid",
             dict(fixed, context="target-list", scope="argument", reachableOids=both[1:]), None, [11]),
            ({}, "plpgsql_record_assignment", "42804", fixed, ["int"], [None, 10, 11]),
            (dict(tables=TABLES), "plpgsql_record_assignment", "42804", fixed, WRONG, [None, 10, 11]),
            (dict(routineInvocationNulls=[True]), "plpgsql_record_assignment", "valid",
             dict(fixed, scope="null", reachableOids=both[:1]), FALLBACK, [None]),
            (dict(routineInvocationNulls=[False]), "plpgsql_record_assignment", "42804",
             dict(fixed, scope="nonnull-int4"), ["text"], [LOW, 10, 11, HIGH]),
            # Only the selected arm needs to satisfy a positional descriptor.
            ({}, "plpgsql_record_result", "mixed", fixed, TRIPLE, [None, 10, 11]),
            (dict(routineInvocationArguments=[11]), "plpgsql_record_result", "valid",
             dict(fixed, scope="argument", reachableOids=both[1:]), TRIPLE, [11]),
            (dict(routineInvocationArguments=[None]), "plpgsql_record_result", "42804",
             dict(fixed, scope="null", reachableOids=both[:1]), TRIPLE, [None]),
            ({}, "plpgsql_record_assignment", "outside", None, FALLBACK, [None, 10, 11]),
        ]
        yield sources[line], name, rows
    choices = [[23]*k for k in (5, 1, 2, 3, 4)]
    probes = [None, LOW, 0, 1, 2, 3, 4, 5, HIGH]
    first = fact("first-equal", choices)
    old = "plpgsql_return_record"
    yield sources[353], "make_record", [
        ({}, old, "valid", first, None, probes),
        (dict(tables=TABLES, routineResultContext="target-list"), old, "valid",
         dict(first, context="target-list"), None, probes),
        ({}, old, "42804", dict(first, context="columns"), ["bigint"], probes),
        (dict(routineInvocationNulls=[True]), old, "valid",
         dict(first, context="columns", scope="null", reachableOids=choices[:1]), ["int"]*5, [None]),
        (dict(tables=TABLES, routineInvocationArguments=[3]), old, "valid",
         dict(first, context="columns", scope="argument", reachableOids=[[23]*3]), TRIPLE, [3]),
        (dict(tables=TABLES, routineInvocationArguments=[2]), old, "42804",
         dict(first, context="columns", scope="argument", reachableOids=[[23]*2]), TRIPLE, [2]),
        (dict(tables=TABLES, routineInvocationArguments=[3], routineInvocationNulls=[True]),
         old, "outside", None, TRIPLE, []),
        (dict(tables=TABLES, routineInvocationArguments=[HIGH+1]), old, "outside", None, TRIPLE, []),
        (dict(tables=TABLES, routineInvocationArguments=[3], routineResultContext="target-list"),
         old, "outside", None, TRIPLE, []),
        ({}, old, "outside", None, ["int"], probes),
        (dict(routineInvocationNulls=[]), old, "outside", None, None, []),
        (dict(routineInvocationArguments=[1]), old, "outside", None, None, []),
        (dict(routineResultContext="unknown"), old, "outside", None, None, []),
    ]
    duplicate = ("CREATE FUNCTION lookup(n int) RETURNS record LANGUAGE plpgsql AS $$ BEGIN "
                 "RETURN CASE n WHEN 1 THEN ROW(1,2) WHEN 1 THEN ROW(7) ELSE ROW(8,9) END; END $$")
    yield duplicate, "lookup", [
        ({}, old, "valid", fact("first-equal", [[23, 23]], "columns"), ["int"]*2, [None, LOW, 1, HIGH]),
        ({}, old, "42804", fact("first-equal", [[23, 23]], "columns"), ["int"], [None, LOW, 1, HIGH]),
    ]
    bound = ("CREATE FUNCTION lookup(n int) RETURNS record LANGUAGE plpgsql AS $$ DECLARE r record; "
             "BEGIN IF n > 2147483647 THEN SELECT 1 INTO r; RETURN r; "
             "ELSE SELECT INTO r 7 AS x, 'ok'::text AS x; RETURN r; END IF; END $$")
    yield bound, "lookup", [
        (dict(tables=TABLES), "plpgsql_record_assignment", "valid",
         fact("greater-than", [[23, 25]]), None, [None, LOW, HIGH]),
    ]


def schema(meta, types):
    doc = dict({"tables": []}, **meta)
    if types:
        doc["plpgsqlExpectedRecord"] = [dict(name=f"col{k}", type=t) for k, t in enumerate(types)]
    return doc


def check(args, path, forms, row):
    from check_plpgsql_creation_actions_cli import check_registration
    meta, old, result, proof, types, _ = row
    doc = schema(meta, types)
    left, right = typed(args.binary, path, forms, doc)
    require(left["ast"] == right["ast"] and left["static"] == right["static"] and
            left["canonical"] == right["canonical"] == forms[1], (forms, doc))
    for text in forms:
        for tier, good, bad, evidence in (("contract", "valid", "invalid", "declarative-derivation"),
                                          ("checked", "checked", "rejected", "checker-acceptance")):
            answer = assurance(args.binary, text, tier, path)
            creation = answer.pop("creationAssurance")
            if args.baseline:
                require(creation["stage"] == "plpgsql-creation" and creation["status"] == "unsupported", creation)
            else:
                check_registration(args.binary, doc, text, creation)
            require(answer["stage"] == "plpgsql-body", (text, doc, answer, creation))
            if tier == "contract":
                require(dict(creation, bodyAssurance=answer) == left["static"], (text, doc, answer))
            if args.baseline or result == "outside":
                expected = (bad if old == "plpgsql_record_result" else "unsupported", old, None)
            elif result == "mixed":
                expected = ("unsupported", "plpgsql_record_assignment", proof)
            else:
                expected = ((good, None, proof) if result == "valid" else (bad, "postgresql." + result, proof))
                require(answer["externalConditions"] and "staticContract" not in answer, (text, doc, answer))
            if "bodyContext" in answer:
                from plpgsql_body_context import symbolic_body
                require(doc == {"tables": []} and answer["bodyContext"]["kind"] == "record-return", answer)
                answer = symbolic_body(answer)
            actual = (answer["status"], answer.get("diagnostic", {}).get("code"), answer.get("recordAlternatives"))
            require(encoded(actual) == encoded(expected) and
                    answer["evidence"] == (evidence if expected[0] == good else "none"), (text, doc, expected, answer))


def descriptor(wire):
    # PostgreSQL's record_send prefixes each field with its actual OID
    # and payload length. Parse the whole row, including zero-byte fields.
    count, = struct.unpack_from("!i", wire)
    offset = 4
    oids = []
    for _ in range(count):
        oid, length = struct.unpack_from("!Ii", wire, offset)
        require(length >= -1, wire)
        offset += 8 + max(0, length)
        oids.append(oid)
    require(offset == len(wire), wire)
    return oids


def compare(db, text, name, rows):
    with db.transaction(force_rollback=True):
        db.execute(text)
        total = 0
        for meta, _, decision, proof, types, values in rows:
            seen, outcomes = [], set()
            for value in values:
                call = f"{name}(({'NULL' if value is None else value})::int)"
                if types:
                    attrs = ",".join(f"col{k} {t}" for k, t in enumerate(types))
                    query = f"SELECT record_send(rec) FROM {call} AS rec({attrs})"
                else:
                    query = f"SELECT record_send({call})"
                try:
                    with db.transaction(force_rollback=True):
                        data = db.execute(query).fetchall()
                    outcomes.add("valid")
                    require(len(data) == (2 if name == "test_ret_set_rec_dyn" else 1), (query, data))
                    for wire, in data:
                        oids = descriptor(wire)
                        if oids not in seen:
                            seen.append(oids)
                except psycopg.Error as exc:
                    outcomes.add(exc.sqlstate)
                total += 1
            if values:
                want = {"valid", "42804"} if decision in ("mixed", "outside") else {decision}
                require(outcomes == want, (name, meta, types, values, outcomes, want))
            if decision == "valid":
                require(seen == proof["reachableOids"], (name, meta, types, values, seen, proof))
        return total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/"schema.json"
        reviewed = []
        for text, name, rows in cases():
            single, = typed(args.binary, path, [text], {"tables": []})
            reviewed.append(([text, single["canonical"]], name, rows))
        require(digest(encoded(reviewed)) == REVIEWED, ("changed calls or programs", digest(encoded(reviewed))))
        for forms, name, rows in reviewed:
            for row in rows:
                check(args, path, forms, row)
        with local_cluster(args.local_bin) as db:
            db.execute("CREATE TABLE public.samples(val int)")
            total = sum(compare(db, form, name, rows) for forms, name, rows in reviewed for form in forms)
        print("PostgreSQL 16.15 PL/pgSQL record alternatives,", "baseline" if args.baseline else "candidate",
              sum(len(rows) for _, _, rows in reviewed), "contexts, both forms and tiers,", total, "native calls")


if __name__ == "__main__":
    main()
