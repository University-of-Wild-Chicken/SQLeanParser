#!/usr/bin/env python3
"""Compare schema child registration and generated table storage under forced rollback."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_definitions_cli import OUTSIDE, probe, typed
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require


OVERLAP, RANGE, FOREIGN_KEY, SEQUENCE = OUTSIDE[:4]
TYPED = "CREATE SCHEMA s CREATE TABLE t OF pg_class"
GENERATED = ("CREATE TABLE tab(x int, s text, gen int GENERATED ALWAYS AS (x+1) STORED, "
             "CONSTRAINT ck CHECK (x>0)) WITH (parallel_workers=1);")
CASES = [
    (OVERLAP, "42P17"),
    (RANGE, "00000"),
    (FOREIGN_KEY, "42804"),
    (SEQUENCE, "22023"),
    (TYPED, "42809"),
    (GENERATED, "00000"),
    (OVERLAP.replace("IN (1) CREATE TABLE", "IN (3,5,1) CREATE TABLE").replace("IN (1)", "IN (7,5)"), "42P17"),
    (OVERLAP.replace("IN (1) CREATE TABLE", "IN (3,1) CREATE TABLE").replace("IN (1)", "IN (7,5)"), "00000"),
    (RANGE.replace("FROM (1) TO (pg_catalog.abs(3))", "FROM (pg_catalog.abs(-2)) TO (pg_catalog.abs(-6))"), "00000"),
    (FOREIGN_KEY.replace("a int", "a text").replace("b text REFERENCES t", "b int REFERENCES t(a)"), "42804"),
    (FOREIGN_KEY.replace("b text REFERENCES t", "b int REFERENCES t(a)"), "00000"),
    (SEQUENCE.replace("-10", "0"), "22023"),
    (SEQUENCE.replace("-10", "2"), "42P16"),
    (SEQUENCE.replace(" START -10", ""), "42P16"),
    (TYPED.replace("pg_class", "pg_catalog.pg_type"), "42809"),
    (TYPED.replace("pg_class", "pg_proc"), "42809"),
    *( (GENERATED.replace("workers=1", f"workers={n}"), "00000" if 0 <= n <= 1024 else "22023")
       for n in [0, 1024, 1025, -1] ),
]
PAIRS = "d0b3e0b3bb25be5908533fed0c21c0bd76e25b7139a7cc2f2fec749e8ceecde9"


def reviewed(pairs):
    require(len(set(pairs)) == len(CASES) == 20 and
            hashlib.sha256(json.dumps(pairs).encode()).hexdigest() == PAIRS, "unreviewed DDL pair")
    return {form: "CreateSchemaStmt" if sql.startswith("CREATE SCHEMA") else "CreateStmt"
            for sql, render in pairs for form in (sql, render)}


def heap(conn, model):
    # Inspect the newly registered table, without inserting any rows.
    result = model["outputCatalog"]
    table, = result["tables"]
    stored, = result["tableStorage"]["stored"]
    require(stored["id"] == [table["schema"], table["name"]] == ["public", "tab"], stored)
    props = stored["properties"]
    options, = conn.execute("SELECT reloptions FROM pg_class WHERE oid='public.tab'::regclass").fetchone()
    require(options == props["options"] and len(options)==1, (options, props))
    attr = conn.execute("""
        SELECT a.attname,format_type(a.atttypid,a.atttypmod),NOT a.attnotnull,
               a.attgenerated,pg_get_expr(d.adbin,d.adrelid)
        FROM pg_attribute a LEFT JOIN pg_attrdef d ON (d.adrelid,d.adnum)=(a.attrelid,a.attnum)
        WHERE a.attrelid='public.tab'::regclass AND a.attnum>0 ORDER BY a.attnum
    """).fetchall()
    require([r[:3] for r in attr] == [(c["name"], c["type"].lower(), c["nullable"]) for c in table["columns"]],
            (table, attr))
    generated, = props["attributes"]
    require([r[3:] for r in attr] == [("", None), ("", None), ("s", "(x + 1)")] and
            generated["column"] == "gen" and generated["generated"] == ["int4", "+", "var", "1", "int", "1"],
            (attr, generated))
    constraint, = props["constraints"]
    check, = conn.execute("""
        SELECT conname,contype,pg_get_expr(conbin,conrelid),convalidated
        FROM pg_constraint WHERE conrelid='public.tab'::regclass
    """).fetchall()
    require(check == (constraint["name"], constraint["kind"], "(x > 0)", True) and
            constraint["definition"] == ["int4-compare", "521", "var", "1", "int", "0"], (check, constraint))
    return options, attr, check


def compare(model, kind, state, tier):
    profile = "schema-elements" if kind == "CreateSchemaStmt" else "table-storage"
    require(model["profile"] == f"sqlean-pg16-{profile}-v0.1" and model["externalConditions"], model)
    if state == "00000":
        require(model["status"] == ("checked" if tier=="checked" else "valid") and
                model["evidence"] == ("checker-acceptance" if tier=="checked" else "declarative-derivation"), model)
    else:
        require(model["status"] == ("rejected" if tier=="checked" else "invalid") and
                model["diagnostic"]["code"] == "postgresql."+state and model["evidence"] == "none", model)


def observe(conn, approved, text, model, state):
    import psycopg
    require(conn.autocommit and conn.info.server_version == 160015 and text in approved, "wrong database or DDL")
    if approved[text] == "CreateSchemaStmt":
        return probe(conn, approved, text, model, state)
    require(conn.execute("SELECT to_regclass('public.tab') IS NULL").fetchone() == (True,), "unexpected table")
    try:
        with conn.transaction(force_rollback=True):
            conn.execute(text, prepare=False)
            require(state == "00000", (text, state))
            return heap(conn, model)
    except psycopg.Error as exc:
        require(state != "00000" and exc.sqlstate == state, (text, state, exc.sqlstate))
        return exc.sqlstate
    finally:
        require(conn.execute("SELECT to_regclass('public.tab') IS NULL").fetchone() == (True,), "table escaped rollback")


def controls(conn, binary, empty):
    pairs = [(sql, typed(binary, sql)[1]) for sql, _ in CASES]
    approved = reviewed(pairs)
    empty.write_text('{"tables":[]}')
    for (sql, canonical), (_, state) in zip(pairs, CASES, strict=True):
        observations = []
        for text in (sql, canonical):
            model, rendered = typed(binary, text)
            compact = typed(binary, text, empty)[0]
            require(rendered == canonical, text)
            if sql.startswith("CREATE TABLE tab("):
                require(compact["status"] == ("valid" if state == "00000" else "invalid") and
                        compact["tableDeclarationAction"] and compact["externalConditions"], compact)
                if state != "00000":
                    require(compact["diagnostic"]["code"] == "postgresql." + state, compact)
            else:
                from check_schema_materialization_cli import check_decision
                check_decision(compact, state)
                if state == "00000":
                    require(compact["schemaChildren"]["registration"] == model.get("schemaRegistration", []), text)
            compare(model, approved[text], state, "typed")
            for tier in ("contract", "checked"):
                p = subprocess.run([binary, "--assurance", tier], input=text, text=True, capture_output=True, timeout=30)
                require(p.returncode == int(state!="00000") and not p.stderr, (text, p.stdout, p.stderr))
                answer = json.loads(p.stdout)
                compare(answer, approved[text], state, tier)
                for key in ("outputCatalog", "schemaRegistration", "schemaTables", "outputNamespaces"):
                    require(model.get(key) == answer.get(key), (text, tier, key))
            observations.append((model, observe(conn, approved, text, model, state)))
        require(observations[0] == observations[1], ("changed schema registration", sql))


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory(prefix="sqlean-schema-details-") as tmp:
        with psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1],
                             dbname="postgres", autocommit=True) as conn:
            controls(conn, args.binary, Path(tmp) / "empty.json")
    print(f"PASS {len(CASES)} stock DDL pairs, schema children and generated table storage")


if __name__ == "__main__":
    main()
