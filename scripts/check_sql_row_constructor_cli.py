#!/usr/bin/env python3
"""Compare SQL-function ROW result coercions against PostgreSQL 16.15 CREATE FUNCTION."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_address_production_pairs_cli import checked_report
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_sql_signature_obligations_cli import pinned


TYPES = ("smallint", "integer", "bigint", "numeric", "real", "double precision",
         "boolean", "text", "date")
MODE = ("assignment", "explicit")


def field(target, i):
    if target == "int4_tbl":
        return "f" + str(i)
    if target == "int8_tbl":
        return "q" + str(i)
    return "a" + str(i)


def nullable(target, standalone):
    return standalone or target in {"int4_tbl", "int8_tbl"}


def schema(target, types, standalone):
    row = dict(name=target, schema="public", exposeUnqualified=True, columns=[
        dict(name=field(target, i), type=t, nullable=nullable(target, standalone)) for i, t in enumerate(types, 1)])
    return dict(tables=[], plpgsqlCompositeTypes=[row]) if standalone else dict(tables=[row])


def install(db, target, types, standalone):
    attrs = ", ".join(field(target, i) + " " + t + ("" if nullable(target, standalone) else " NOT NULL")
                      for i, t in enumerate(types, 1))
    db.execute(("CREATE TYPE public."+target+" AS " if standalone else
                "CREATE TABLE public."+target) + "("+attrs+")")


def native(db, sql, target):
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            registered = db.execute("""
                SELECT prorettype=%s::regtype FROM pg_proc
                WHERE pronamespace='public'::regnamespace
            """, (target,)).fetchall()
            require(registered == [(True,)], (sql, registered))
            return None
    except psycopg.Error as error:
        require(error.sqlstate == "42846" and error.diag.message_detail,
                (sql, error.sqlstate, str(error)))
        return error.diag.message_detail


def statement(arg, mode, body="$1", result="test_row"):
    cast = "::" + result if mode == "explicit" else ""
    return (f"CREATE FUNCTION row_wrapper({arg}) RETURNS SETOF {result} LANGUAGE SQL "
            f"AS 'SELECT ROW({body}){cast}'")


def cases():
    keys, statements = pinned()
    for key, target, args, mode in (
        (159, "dcomptype", ["double precision"] * 2, "assignment"),
        (171, "int8_tbl", ["bigint"] * 2, "explicit"),
        (172, "int4_tbl", ["integer"], "explicit"),
    ):
        sql = statements[keys.index(key)]
        for standalone in (False, True):
            for dest in (args, ["text"] * len(args), args + ["integer"], ["date"] * len(args)):
                yield "upstream", target, dest, standalone, [(sql, mode, args)]
    for dst in TYPES:
        yield "matrix", "test_row", [dst], False, [
            (statement(src, mode), mode, [src]) for mode in MODE for src in TYPES]
    for dest in (["integer"], ["integer", "date"], ["integer", "date", "text"]):
        yield "ordered", "test_row", dest, True, [
            (statement("x text,y integer", mode, operands, "public.test_row"), mode, inputs)
            for mode in MODE for operands, inputs in (
                ("y,x", ["integer", "text"]), ("$1,$2", ["text", "integer"]),
                ("1,true", ["integer", "boolean"]),
            )]


def verify(db, args, path, target, dest, standalone, inputs):
    with db.transaction(force_rollback=True):
        install(db, target, dest, standalone)
        context = schema(target, dest, standalone)
        source = typed(args.binary, path, [sql for sql, _, _ in inputs], context)
        printed = typed(args.binary, path, [s["canonical"] for s in source], context)
        for (sql, mode, fields), a, b in zip(inputs, source, printed, strict=True):
            doc = a["static"]
            require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"] and
                    doc == b["static"], (sql, doc, b["static"]))
            detail = native(db, sql, target)
            require(native(db, a["canonical"], target) == detail, (sql, detail))
            for text in (sql, a["canonical"]):
                checked_report(args.binary, path, text, doc)
            if args.baseline:
                require(doc["status"] == "unsupported" and "rowConstructor" not in doc, (sql, doc))
            else:
                require(doc["stage"] == "sql-body" and doc["externalConditions"], doc)
                failed = None
                if detail is None:
                    columns = doc["routineOutputColumns"]
                    labels = {"integer": "int32", "boolean": "bool"}
                    expected = [dict(name=field(target, i), nullable=True, type=labels.get(t, t))
                                for i, t in enumerate(dest, 1)]
                    require(doc["status"] == "valid" and columns == expected, (sql, dest, doc))
                else:
                    require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql.42846"
                            and "routineOutputColumns" not in doc, (sql, detail, doc))
                    if detail in ("Input has too few columns.", "Input has too many columns."):
                        failed = min(len(fields), len(dest)) + 1
                        word = "few" if len(fields) < len(dest) else "many"
                        require("too "+word in doc["diagnostic"]["message"], (sql, detail, doc))
                    else:
                        require(detail.startswith("Cannot cast type ") and " in column " in detail, detail)
                        failed = int(detail.split()[-1].rstrip("."))
                        require("row field" in doc["diagnostic"]["message"], (sql, detail, doc))
                expected = dict(schema="public", name=target, inputs=fields, destinations=dest,
                                fields=[field(target, i) for i in range(1, len(dest)+1)],
                                coercion=mode, failurePosition=failed)
                require(doc["rowConstructor"] == expected, (sql, expected, doc))
            yield doc["status"]


def controls(db, binary, path, baseline):
    from check_sql_signature_actions_cli import native as register

    form = statement("integer", "explicit")
    sample = schema("test_row", ["integer"], False)
    contexts = [dict(tables=[]), schema("different_row", ["integer"], True),
                {**sample, "plpgsqlExpectedRecord": [dict(name="f", type="int")]},
                schema("test_row", ["uuid"], False)]
    for context in contexts:
        a, = typed(binary, path, [form], context)
        doc = a["static"]
        require("rowConstructor" not in doc, a)
        if context != {"tables": []} or baseline:
            require(doc["status"] == "unsupported", a)
            continue
        # A table list alone permits an explicit nominal type assumption.
        # Check registration both with and without the displayed descriptor.
        action = doc["sqlSignatureAction"]
        claim = doc["signatureAssurance"]["staticContract"]
        require(doc["status"] == "valid" and doc["externalConditions"] and
                action["types"] == [dict(schema="public", name="test_row",
                    layout=dict(kind="composite", fields=[dict(name="f1", oid=23)]))], doc)
        with db.transaction(force_rollback=True):
            db.execute("CREATE ROLE row_author")
            db.execute("GRANT CREATE ON SCHEMA public TO row_author")
            db.execute("SET LOCAL ROLE row_author")
            for text in (form, a["canonical"]):
                require(register(db, text) == claim["freshRegistration"]["sqlstate"] == "42704", doc)
                require(register(db, text, action, claim) ==
                        dict(name="row_wrapper", schema="public", kind="f", set=True), doc)
    statements = [form.replace("::test_row", "::other_type"),
                  form.replace("$1", "NULL"), form.replace("$1", "$1+1"),
                  form.replace("::test_row", "::test_row FROM test_row")]
    for doc in typed(binary, path, statements, sample):
        require("rowConstructor" not in doc["static"], doc)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    counts = Counter()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        path = Path(tmp) / "schema.json"
        for kind, *data in cases():
            for result in verify(db, args, path, *data):
                counts[kind, result] += 1
        controls(db, args.binary, path, args.baseline)
    expected = ({("matrix", "unsupported"): 162, ("upstream", "unsupported"): 24,
                 ("ordered", "unsupported"): 18} if args.baseline else
                {("matrix", "valid"): 104, ("upstream", "valid"): 12, ("ordered", "valid"): 1,
                 ("matrix", "invalid"): 58, ("upstream", "invalid"): 12, ("ordered", "invalid"): 17})
    require(counts == expected, counts)
    print(f"Checked 204 SQL row constructor cases on both spellings and eight controls. {counts}")


if __name__ == "__main__":
    main()
