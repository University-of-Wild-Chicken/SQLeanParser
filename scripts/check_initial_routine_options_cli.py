#!/usr/bin/env python3
"""PostgreSQL 16.15 option-order, anonymous dispatch and PREPARE OID comparisons."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require


# The first 24 negative and six positive cases come from the default-mode
# grammar witnesses. Pin both spellings before sending anything to a backend.
PAIRS = "e8f8509b11ff53123afbc4b4e193b6f6295b5b65e89130dc4f3e320094f1074f"
MISSING = ("42P13", "language-selection")
LANGUAGE = ("42704", "language-lookup")
SIMPLE = ("STRICT", "WINDOW STRICT", "CALLED ON NULL INPUT", "RETURNS NULL ON NULL INPUT",
          "IMMUTABLE", "STABLE", "VOLATILE", "EXTERNAL SECURITY DEFINER", "EXTERNAL SECURITY INVOKER",
          "SECURITY DEFINER", "SECURITY INVOKER", "LEAKPROOF", "NOT LEAKPROOF", "COST 1.25", "ROWS 1.25", "SET NAMES")
CASES = [
    ("DO 'value_1'", "42601", "inline-handler"),
    ("CREATE FUNCTION witness_1 ( ) RETURNS TABLE ( witness_1 INT ) BEGIN ATOMIC END", "42P13", "sql-body"),
    *(("CREATE FUNCTION witness_1 ( ) " + prop, *MISSING) for prop in SIMPLE),
    *(("CREATE FUNCTION witness_1 ( ) " + prop, *LANGUAGE)
      for prop in ("LANGUAGE witness_1", "WINDOW LANGUAGE witness_1", "LANGUAGE 'value_1'")),
    ("CREATE FUNCTION witness_1 ( ) SUPPORT witness_1", "42883", "routine-options"),
    ("CREATE FUNCTION witness_1 ( ) PARALLEL witness_1", "42601", "routine-options"),
    ("DO 'value_1' LANGUAGE witness_1", *LANGUAGE),
    # Extra controls force each side of the ordering and body decisions.
    ("CREATE FUNCTION alt() STRICT COST 1.125", *MISSING),
    ("CREATE FUNCTION alt() PARALLEL UNSAFE", *MISSING),
    ("CREATE FUNCTION alt() LANGUAGE absent_lang COST 0", "22023", "routine-options"),
    ("CREATE FUNCTION alt() ROWS 0", "22023", "routine-options"),
    ("CREATE FUNCTION alt() PARALLEL misspelled LANGUAGE absent_lang", "42601", "routine-options"),
    ("CREATE FUNCTION alt() SUPPORT absent_support LANGUAGE absent_lang", "42883", "routine-options"),
    ("CREATE FUNCTION alt() RETURNS TABLE (i int, v text) BEGIN ATOMIC END", "42P13", "sql-body"),
    ("DO LANGUAGE plpgsql 'not_a_block'", "42601", "inline-handler"),
    ("DO LANGUAGE sql 'SELECT 1'", "0A000", "inline-handler"),
    ("DO LANGUAGE c 'x'", "0A000", "inline-handler"),
    ("DO LANGUAGE absent_lang 'BEGIN END'", *LANGUAGE),
    ("PREPARE bad_typmod (SETOF varchar(0)) AS SELECT $1", "22023", "prepare"),
]
PREPARES = [
    *(("PREPARE witness_1 ( " + before + "SETOF INT " + array + ") AS SELECT",
       ([23] if before else []) + [1007 if array else 23], [])
      for before in ("", "INT , ") for array in ("", "ARRAY [ 1 ] ", "ARRAY ")),
    ("PREPARE typmods (SETOF varchar(2), SETOF numeric(5,2)) AS SELECT $1, $2", [1043, 1700], [1043, 1700]),
    ("PREPARE scalar (SETOF INT) AS SELECT $1", [23], [23]),
]
INPUT = {23: "INTEGER", 1007: "INTEGER[]", 1043: "VARCHAR", 1700: "NUMERIC"}
OUTPUT = {23: "int32", 1043: "varchar", 1700: "numeric"}


def typed(binary, sql):
    result = subprocess.run([binary, "--postgres-typed"], input=sql, text=True, capture_output=True, timeout=30)
    require(result.returncode == 0 and not result.stderr, (sql, result.stdout, result.stderr))
    item, = json.loads(result.stdout)["statements"]
    require(item["ast"], ("missing AST", sql))
    return item


def spellings(binary):
    pairs = []
    for sql, _, _ in CASES + PREPARES:
        item = typed(binary, sql)
        rendered = item["canonical"]
        printed = typed(binary, rendered)
        require(printed["ast"] == item["ast"] and printed["canonical"] == rendered,
                ("changed source or canonical AST", sql, rendered))
        pairs.append((sql, rendered))
    return pairs


def fingerprint(pairs):
    return hashlib.sha256(json.dumps(pairs, separators=(",", ":")).encode()).hexdigest()


def assurance(binary, sql, tier, path=None):
    args = [binary, "--assurance", tier]
    if path:
        args.extend(["--schema", path])
    p = subprocess.run(args, input=sql, text=True, capture_output=True, timeout=30)
    doc = json.loads(p.stdout)
    require(p.returncode == EXIT_CODES[doc["status"]] and not p.stderr, (args, sql, p.stderr))
    return doc


def cli(binary, sql, case, empty):
    _, state, target = case
    creates = isinstance(state, list)
    contract = assurance(binary, sql, "contract")
    checked = assurance(binary, sql, "checked")
    script = typed(binary, sql)["static"]
    for doc, mode in ((contract, "contract"), (script, "contract"), (checked, "checked")):
        if creates:
            require(doc["status"] == ("valid" if mode == "contract" else "checked"), (sql, mode, doc))
            plan, = doc["outputPreparedState"]["statements"]
            require(doc["catalogUnchanged"] and plan["parameterTypes"] == [INPUT[oid] for oid in state]
                    and [col["type"] for col in plan["outputColumns"]] == [OUTPUT[oid] for oid in target]
                    and plan["sql"].strip().removesuffix(";").strip() == sql.strip().removesuffix(";").strip(),
                    ("wrong prepared signature", sql, mode, plan))
        else:
            require(doc["status"] == ("invalid" if mode == "contract" else "rejected")
                    and doc["diagnostic"]["code"] == "postgresql." + state, (sql, mode, doc))
            if target != "prepare":
                require(doc["refutation"] == "initial-routine-options" and doc["stage"] == target,
                        ("incorrect rejection stage", sql, mode, doc))
    if not creates and target != "prepare":
        other = assurance(binary, sql, "contract", empty)
        if target == "sql-body":
            width = 1 if case == CASES[1] else 2
            projection(binary, sql, empty, "no-final-statement", width, None)
        elif case[0].startswith("CREATE FUNCTION") or (target == "inline-handler" and state == "42601"):
            # The lack of a body and the missing built-in block have no
            # successful certificates. The first stock SQLSTATE still varies.
            declaration = case[0].startswith("CREATE FUNCTION")
            reason = "language_routine.body" if declaration else "language_routine.block"
            scope = "all-language-registrations" if declaration else "builtin-plpgsql-inline"
            executable = assurance(binary, sql, "checked", empty)
            for report, status in ((other, "invalid"), (executable, "rejected")):
                require(report["status"] == status and report["diagnostic"]["code"] == reason
                        and report["staticContract"]["obstruction"] == reason and report["refutation"] == scope
                        and "outputRoutine" not in report, (sql, report))
        elif sql.lstrip().upper().startswith("DO "):
            require(other["status"] == "invalid" and other["diagnostic"]["code"] == "postgresql." + state
                    and other["stage"] == "inline-handler" and other["externalConditions"], (sql, other))
        else:
            require(other["status"] == "unsupported" and other["diagnostic"]["code"] == "language_routine.catalog",
                    ("explicit snapshot inherited stock facts", sql, other))


PROJECTIONS = [
    ("CREATE FUNCTION f(x int) RETURNS TABLE(i int,v text) BEGIN ATOMIC END", "no-final-statement", 2, None),
    ("CREATE FUNCTION f(OUT i int) BEGIN ATOMIC END", "no-final-statement", 1, None),
    ("CREATE FUNCTION f(in i int,out v int) BEGIN ATOMIC END", "no-final-statement", 1, None),
    ("CREATE FUNCTION f(OUT i int,OUT v text) BEGIN ATOMIC END", "no-final-statement", 2, None),
    ("CREATE FUNCTION f() RETURNS TABLE(i int,v text) LANGUAGE sql AS $$$$", "no-final-statement", 2, None),
    ("CREATE FUNCTION f() RETURNS TABLE(i int,v text) BEGIN ATOMIC SELECT; END", "projection-width", 2, 0),
    ("CREATE FUNCTION f() RETURNS TABLE(i int,v text) BEGIN ATOMIC SELECT 1; END", "projection-width", 2, 1),
    ("CREATE FUNCTION f() RETURNS TABLE(i int,v text) BEGIN ATOMIC SELECT 1,2,3; END", "projection-width", 2, 3),
    ("CREATE FUNCTION f() RETURNS TABLE(i int,v text) BEGIN ATOMIC SELECT 1,2; SELECT 3; END", "projection-width", 2, 1),
    ("CREATE FUNCTION f() RETURNS TABLE(i int,v text) BEGIN ATOMIC SELECT true,'ok'; END", "column-assignment", 2, 2),
    ("CREATE FUNCTION f() RETURNS TABLE(i int,v text) BEGIN ATOMIC SELECT 1,2 WHERE FALSE; END", None, 2, 2),
    ("CREATE FUNCTION f() RETURNS TABLE(i int,v text) BEGIN ATOMIC SELECT 1; SELECT 1,'ok'; END", None, 2, 2),
    ("CREATE FUNCTION f() RETURNS void BEGIN ATOMIC END", None, 0, None),
    ("CREATE PROCEDURE f() BEGIN ATOMIC END", None, 0, None),
    ("CREATE FUNCTION f() RETURNS TABLE(i int,v text) BEGIN ATOMIC SELECT missing; END", "column_binding", 2, None),
]


def projection(binary, sql, path, issue, required, projected):
    for tier in ("contract","checked"):
        doc=assurance(binary, sql, tier, path)
        if issue is None:
            require(doc["status"] == ("valid" if tier=="contract" else "checked") and
                    "projectionFailure" not in doc, (sql,tier,doc))
            continue
        require(doc["status"] == ("invalid" if tier=="contract" else "rejected"), (sql,tier,doc))
        if issue == "column_binding":
            require(doc["diagnostic"]["code"] == issue and "projectionFailure" not in doc, (sql,tier,doc))
            continue
        require(doc["diagnostic"]["code"] == "postgresql.42P13" and doc["stage"] == "sql-body" and
                doc["projectionFailure"] == issue and doc["requiredColumns"] == required and
                doc["projectedColumns"] == projected, (sql,tier,doc))


def projection_pairs(binary):
    pairs=[]
    for source,*_ in PROJECTIONS:
        item=typed(binary,source)
        rendered=item["canonical"]
        again=typed(binary,rendered)
        require(again["ast"]==item["ast"] and again["canonical"]==rendered,(source,rendered))
        pairs.append((source,rendered))
    require(fingerprint(pairs)=="0687eb8e307866f1bb937d5770f7c5f6e414a0aea8019f3f9b8ef3321acdd5bf","changed final projection controls")
    return pairs


def native(pg, sql, case):
    import psycopg
    _, state, target = case
    # PREPARE is session-scoped and survives ROLLBACK. Isolate each spelling.
    with psycopg.connect(host=pg[pg.index("-h") + 1], user=pg[pg.index("-U") + 1], dbname="postgres",
                         autocommit=True, options="-c statement_timeout=5000") as conn:
        require(conn.info.server_version == 160015, "requires PostgreSQL 16.15")
        with conn.transaction(force_rollback=True):
            try:
                conn.execute(sql, prepare=False)
            except psycopg.Error as exc:
                require(exc.sqlstate == state, ("wrong initial SQLSTATE", sql, state, exc.sqlstate, str(exc)))
                return
            require(isinstance(state, list), ("unexpected routine success", sql))
            row, = conn.execute("SELECT parameter_types::oid[],result_types::oid[] "
                                "FROM pg_prepared_statements WHERE from_sql").fetchall()
            require(row == (state, target), ("wrong PG parameter or output OIDs", sql, row))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    pairs = spellings(args.binary)
    require(fingerprint(pairs) == PAIRS, "changed routine grammar or canonical controls")
    with TemporaryDirectory() as tmp, connection(args) as pg:
        empty = Path(tmp) / "explicit.json"
        empty.write_text('{"tables":[]}')
        raw = Path(tmp) / "empty-variables.json"
        raw.write_text('{"tables":[],"rawModeVariables":[]}')
        for pair, case in zip(pairs, CASES + PREPARES, strict=True):
            for sql in pair:
                cli(args.binary, sql, case, empty)
                native(pg, sql, case)
        from check_procedure_call_cli import native as execute
        for pair,(_,issue,width,count) in zip(projection_pairs(args.binary),PROJECTIONS,strict=True):
            for sql in pair:
                projection(args.binary,sql,empty,issue,width,count)
                projection(args.binary,sql,raw,issue,width,count)
                state="42703" if issue=="column_binding" else ("42P13" if issue else None)
                execute(pg,"BEGIN;"+sql.rstrip().rstrip(";")+";ROLLBACK",state)
    print(f"Passed {len(CASES)} early rejections and {len(PREPARES)} prepared signatures plus {len(PROJECTIONS)} SQL projection controls in both spellings")


if __name__ == "__main__":
    main()
