#!/usr/bin/env python3
"""Check CREATE OPERATOR and CREATE AGGREGATE lookup order in isolated extension DDL."""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_postgresql_extension_statements import inventory
from check_domain_production_pairs_cli import typed
from check_initial_callable_cli import SPEC, stock
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_initial_routine_options_cli import assurance
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

TARGETS = {"btree_gist--1.2.sql": range(19, 36, 2), "citext--1.4.sql": (36, 37),
           "intarray--1.2.sql": (30, 31, 32, 33, 34, 50, 55, 58), "pg_trgm--1.3.sql": (6, 13)}
PAIRS = "fca77edd5cdaf4e9718bbe80450db032d0d22bc356d370af8aa5adb2510d4bdf"
MISSING_PROC = ("42883", "LookupFuncName")
MISSING_ARG = ("42704", "interpret_function_parameter_list")
CONTROLS = [
    ("CREATE OPERATOR <-> (LEFTARG = time, RIGHTARG = interval, FUNCTION = unknown_op, COMMUTATOR = '<->')",
     MISSING_PROC),
    ("CREATE OPERATOR <-> (LEFTARG = date, RIGHTARG = missing_day, PROCEDURE = unknown_op, COMMUTATOR = '<->')",
     ("42704", "typenameType")),
    ("CREATE OPERATOR <-> (LEFTARG = date, RIGHTARG = date, PROCEDURE = date_mi, COMMUTATOR = '<->')",
     ("00000", "CREATE OPERATOR")),
    ("CREATE AGGREGATE min(other_type) (SFUNC = smaller, STYPE = other_type, SORTOP = <, PARALLEL = SAFE, "
     "COMBINEFUNC = smaller)", MISSING_ARG),
    ("CREATE AGGREGATE min(text) (SFUNC = text_smaller, STYPE = text, SORTOP = <, PARALLEL = SAFE, "
     "COMBINEFUNC = text_smaller)", ("00000", "CREATE AGGREGATE")),
]


def verify_inventory(db):
    names = ["date", "time", "interval"]
    rows = db.execute("""
        SELECT oid, typname, typarray, typlen, typbyval, typalign
          FROM pg_type WHERE typnamespace='pg_catalog'::regnamespace AND typisdefined
            AND typname=ANY(%s) AND typtype='b' AND typcollation=0 AND typelem=0
          ORDER BY oid
    """, (names,)).fetchall()
    require([row[1] for row in rows] == names, ("wrong operand inventory", rows))
    rendered = ",\n    ".join(
        f'⟨{oid},"pg_catalog","{name}","b",true,true,true,true,some {array},false,{width},'
        f'{str(by_value).lower()},"{align}"⟩' for oid, name, array, width, by_value, align in rows)
    spec = SPEC.read_text()
    require(stock(db) in spec and f"private def distanceOperands : List Ty := [\n    {rendered}]" in spec,
            "changed operator inventory")


def native(db, sql):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            return "00000", db.execute(sql).statusmessage
    except psycopg.Error as exc:
        return exc.sqlstate, exc.diag.source_function


def verify(doc, code, tier):
    if code == "00000":
        require(doc["status"] == ("valid" if tier == "contract" else "checked") and
                doc["standaloneCallable"]["rule"] in {"text-sort", "date-difference"} and
                doc["priorDiagnostic"]["code"] == "callable_definition.coverage", doc)
    else:
        require(doc["status"] == ("invalid" if tier == "contract" else "rejected") and
                doc["diagnostic"]["code"] == "postgresql." + code and doc["evidence"] == "none", doc)


def replay(args, empty):
    rows = [r for r in inventory(args.local_bin)[1] if r["ordinal"] in TARGETS.get(r["source"], ())]
    require(len(rows) == 21, "unexpected coverage slice")
    rows.extend(dict(source="control", ordinal=i, line=i, sql=q) for i, (q, _) in enumerate(CONTROLS, 1))
    source = [r["sql"] for r in rows]
    docs = typed(args.binary, empty, source, None)
    printed = [doc["canonical"] for doc in docs]
    actual = fingerprint([(row["source"], row["ordinal"], row["sql"], out)
                          for row, out in zip(rows, printed, strict=True)])
    require(actual == PAIRS, ("unexpected source or rendered SQL", actual))
    compact = {"tables": []}
    views = [docs, typed(args.binary, empty, printed, None),
             typed(args.binary, empty, source, compact), typed(args.binary, empty, printed, compact)]
    records = []
    with local_cluster(args.local_bin) as db:
        verify_inventory(db)
        for i, (row, out) in enumerate(zip(rows, printed, strict=True)):
            pair = (row["sql"], out)
            expected = MISSING_ARG if row["source"].startswith("citext") else MISSING_PROC
            if row["source"] == "control":
                expected = CONTROLS[row["ordinal"] - 1][1]
            for sql in pair:
                observed = native(db, sql)
                require(observed == expected, (row, observed, expected))
            code, stage = expected
            for batch in views:
                require(batch[i]["ast"] == docs[i]["ast"] and batch[i]["canonical"] == out, row)
                verify(batch[i]["static"], code, "contract")
            for sql in pair:
                for schema in (None, empty):
                    for tier in ("contract", "checked"):
                        verify(assurance(args.binary, sql, tier, schema), code, tier)
            records.append(dict(source=row["source"], ordinal=row["ordinal"], line=row["line"],
                                sqlSha256=sha(pair[0]), canonicalSha256=sha(out), sqlstate=code, stage=stage,
                                default=docs[i]["static"]["status"], compact=views[2][i]["static"]["status"]))
    rich = typed(args.binary, empty, source[:21], {"tables": [], "callableDefinitionState": {}})
    for doc in rich:
        require(doc["static"]["diagnostic"]["code"] == "callable_definition.catalog", doc["static"])
    return records


def main():
    args = arguments()
    with TemporaryDirectory() as tmp:
        records = replay(args, Path(tmp) / "schema.json")
    counts = Counter(r["sqlstate"] for r in records[:21])
    require(counts == {"42883": 19, "42704": 2}, counts)
    summary = dict(inputs=21, controls=len(CONTROLS), serverVersion=160015, sqlstates=dict(counts),
                   binarySha256=digest(args.binary), postgresSha256=digest(args.local_bin / "postgres"),
                   driverSha256=digest(Path(__file__)))
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(dict(summary, records=records), sort_keys=True, indent=2) + "\n")
    print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
