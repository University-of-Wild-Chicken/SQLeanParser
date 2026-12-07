#!/usr/bin/env python3
"""Compare bounded mutation contracts to PostgreSQL 16 analysis and execution."""
import argparse
from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path
import tempfile

from check_advanced_cli import question_parameters
from check_assurance_cli import EXIT_CODES, invoke
from check_postgresql_cli import ROOT, connection, run, sql_literal, table_setup
from check_postgresql_grammar_cli import require, strict_json


PROFILE = "sqlean-pg16-mutation-v0.1"
FIXTURES = ROOT / "fixtures"
PG_TYPES = {"int32": "integer", "text": "text", "bool": "boolean",
            "varchar(3)": "character varying(3)", "numeric(5,2)": "numeric(5,2)"}


@dataclass(frozen=True)
class Case:
    sql: str
    status: str = "valid"
    prepare: str = "00000"
    # Expected (type, nullable) by position. Column labels and types are also
    # compared directly with PostgreSQL's independent prepared result description.
    columns: tuple = ()
    params: str = ""
    values: str = ""
    execute: str = ""
    returned: tuple = ()
    state: tuple | None = None
    depth: int = 1024


I = ("int32", False)
S = ("varchar(3)", True)
N = ("numeric(5,2)", True)
EDGE_SCHEMA = {"tables": [
    {"schema": "sqlean_mutation", "name": "edge", "exposeUnqualified": True, "primaryKey": ["id"], "namedKeys": {"edge_pkey": ["id"]},
     "columns": [{"name": "id", "type": "int"}, {"name": "code", "type": "varchar(3)", "nullable": True},
                 {"name": "price", "type": "numeric(5,2)", "nullable": True}]},
    {"schema": "sqlean_mutation", "name": "src", "exposeUnqualified": True,
     "columns": [{"name": "id", "type": "int"}, {"name": "v", "type": "int"}]},
]}
EDGE_SETUP = [
    "CREATE TABLE edge(id int PRIMARY KEY, code varchar(3), price numeric(5,2));",
    "CREATE TABLE src(id int NOT NULL, v int NOT NULL);",
    "INSERT INTO src VALUES (3,9);", "INSERT INTO edge VALUES (3,'old',1.20);",
]


def edge_cases():
    return [
        Case("INSERT INTO edge OVERRIDING SYSTEM VALUE VALUES (30,DEFAULT) RETURNING id,code",
             columns=(I,S), returned=("30|",)),
        Case("INSERT INTO edge(id) OVERRIDING USER VALUE SELECT 32 RETURNING id", columns=(I,), returned=("32",)),
        Case("INSERT INTO edge (VALUES (33,DEFAULT)) RETURNING id,code", columns=(I,S), returned=("33|",)),
        Case("INSERT INTO edge(id) (VALUES (34)) RETURNING id", columns=(I,), returned=("34",)),
        Case("INSERT INTO edge(id) VALUES (35),(36) ORDER BY 1 DESC LIMIT 1 RETURNING id", columns=(I,), returned=("36",)),
        Case("INSERT INTO edge(id) VALUES (DEFAULT) LIMIT 1", "invalid", "42601"),
        Case("INSERT INTO edge(id) VALUES (DEFAULT) UNION ALL VALUES (5)", "invalid", "42601"),
        Case("INSERT INTO edge VALUES (27) RETURNING *", columns=(I, S, N), returned=("27||",)),
        Case("INSERT INTO edge VALUES (NULL) RETURNING id", columns=(I,), execute="23502"),
        Case("INSERT INTO edge VALUES (11, DEFAULT, DEFAULT), (12, 'new', DEFAULT) RETURNING *",
             columns=(I, S, N), returned=("11||", "12|new|")),
        Case("INSERT INTO edge(code, id) VALUES (DEFAULT, ?), (?, ?) RETURNING id, code",
             params="int,text,int", values="21,'abc',22", columns=(I, S), returned=("21|", "22|abc")),
        Case("UPDATE edge SET code = DEFAULT RETURNING id,code", columns=(I,S), returned=("3|",)),
        Case("UPDATE edge SET id = (DEFAULT)", execute="23502"),
        Case("UPDATE edge SET price = DEFAULT + 1", "invalid", "42601"),
        Case("INSERT INTO edge VALUES (3) ON CONFLICT(id) DO UPDATE SET price = DEFAULT RETURNING price",
             columns=(N,), returned=("",)),
        Case("INSERT INTO edge VALUES (31,(DEFAULT)) RETURNING id,code", columns=(I,S), returned=("31|",)),
        Case("INSERT INTO edge VALUES (DEFAULT + 1)", "invalid", "42601"),
        Case("UPDATE edge SET code = DEFAULT WHERE DEFAULT", "invalid", "42601"),
        Case("INSERT INTO edge(id) VALUES (DEFAULT)", execute="23502"),
        Case("INSERT INTO edge(id, code) VALUES (DEFAULT)", "invalid", "42601"),
        Case("INSERT INTO edge DEFAULT VALUES RETURNING id", columns=(I,), execute="23502"),
        Case("INSERT INTO edge (id, code) VALUES (?, ?) RETURNING ?, code, id", params="int,text,bool?",
             values="42,'abc',TRUE", columns=(("bool", True), S, I), returned=("t|abc|42",)),
        Case("UPDATE edge AS e SET code = $1 WHERE e.id = $2 RETURNING e.code, e.price",
             params="text,int", values="'new',3", columns=(S, N), returned=("new|1.20",)),
        Case("DELETE FROM edge AS e WHERE e.id = ? RETURNING ?, e.id", params="int,text",
             values="3,'ok'", columns=(("text", False), I), returned=("ok|3",)),
        Case("INSERT INTO edge (id, price) SELECT 88, 3::numeric(6,3) RETURNING id, price",
             columns=(I, N), returned=("88|3.00",)),
        Case("INSERT INTO edge (id) SELECT NULL", "unsupported"),
        Case("INSERT INTO edge (id) SELECT '7'", "unsupported"),
        Case("INSERT INTO edge (id) SELECT 'bad'", "unsupported", "22P02"),
        Case("UPDATE edge SET id = 1.5", "unsupported"),
        Case("INSERT INTO edge(id) VALUES (1) ON CONFLICT(id) DO NOTHING"),
        Case("INSERT INTO edge VALUES (3,'new') ON CONFLICT (id,id) WHERE id > 0 DO NOTHING",
             state=("3|old|1.20",)),
        Case("INSERT INTO edge VALUES (3,'new') ON CONFLICT ON CONSTRAINT edge_pkey "
             "DO UPDATE SET code=excluded.code RETURNING id,code", columns=(I,S), returned=("3|new",)),
        Case("INSERT INTO edge AS t(id) VALUES (?) ON CONFLICT(id) WHERE t.id >= ? "
             "DO UPDATE SET price = ? WHERE excluded.id = ? RETURNING ? AS marker, t.price",
             params="int,int,int,int,text", values="3,0,7,3,'ok'",
             columns=(("text",False),N), returned=("ok|7.00",)),
        Case("INSERT INTO edge VALUES (3,'new') ON CONFLICT(id) WHERE code IS NOT NULL "
             "DO UPDATE SET code=excluded.code WHERE FALSE", state=("3|old|1.20",)),
        Case("INSERT INTO edge VALUES (3) ON CONFLICT(id) DO UPDATE SET code=code",
             "invalid", "42702"),
        Case("INSERT INTO edge VALUES (3) ON CONFLICT(id) WHERE id DO NOTHING", state=("3|old|1.20",)),
        Case("INSERT INTO edge VALUES (3) ON CONFLICT(id) DO UPDATE SET id=3 WHERE excluded.id",
             "invalid", "42804"),
        Case("INSERT INTO edge VALUES (3) ON CONFLICT(code) DO NOTHING",
             "unsupported", execute="42P10"),
        Case("INSERT INTO edge VALUES (1) ON CONFLICT (id) WHERE (SELECT TRUE) DO NOTHING",
             "unsupported", "0A000"),
        Case("INSERT INTO edge(id) VALUES (1) ON CONFLICT DO NOTHING RETURNING id", columns=(I,)),
        Case("INSERT INTO edge (id, code) VALUES (1)", "invalid", "42601"),
        Case("INSERT INTO edge VALUES (1, 'aa', 2, 3)", "invalid", "42601"),
        Case("INSERT INTO edge (id, id) VALUES (1,2)", "invalid", "42701"),
        Case("INSERT INTO edge VALUES (1), (2, 'aa')", "invalid", "42601"),
        Case("INSERT INTO edge(id) VALUES (id)", "invalid", "42703"),
        Case("UPDATE edge SET code = 'longer' WHERE id = 3", execute="22001"),
        Case("UPDATE edge SET id=1, id=2", "invalid", "42601"),
        Case("DELETE FROM edge AS e WHERE edge.id=3", "invalid", "42P01"),
        Case("DELETE FROM edge WHERE code", "invalid", "42804"),
        Case("DELETE FROM edge RETURNING ctid", "unsupported"),
        Case("DELETE FROM edge RETURNING id", "inconclusive", depth=0),
        Case("UPDATE sqlean_mutation.edge SET id = id RETURNING id", columns=(I,)),
        Case("UPDATE edge AS e SET price = s.v FROM src AS s WHERE e.id=s.id RETURNING *",
             columns=(I, S, N, I, I), returned=("3|old|9.00|3|9",)),
        Case("DELETE FROM edge AS e USING src AS s WHERE e.id=s.id RETURNING *",
             columns=(I, S, N, I, I), returned=("3|old|1.20|3|9",)),
        Case("UPDATE edge e SET price = id FROM src", "invalid", "42702"),
        Case("DELETE FROM edge e USING src s WHERE e.id=src.id", "invalid", "42P01"),
        Case("UPDATE edge e SET id=s.id FROM (SELECT e.id) AS s", "invalid", "42P01"),
        Case("UPDATE edge e SET code = ? FROM (SELECT ?::int AS k) s "
             "WHERE e.id=s.k AND ? RETURNING ? AS marker, e.code",
             params="text,int,bool,int?", values="'abc',3,TRUE,17",
             columns=(("int32", True), S), returned=("17|abc",)),
        Case("DELETE FROM edge e USING (SELECT ?::int AS k) s WHERE e.id=s.k AND ? RETURNING ?, e.id",
             params="int,bool,text?", values="3,TRUE,'gone'", columns=(("text", True), I),
             returned=("gone|3",)),
        Case("UPDATE edge e SET code='up' FROM src s LEFT JOIN src r ON FALSE "
             "WHERE e.id=s.id RETURNING e.id, r.v", columns=(I, ("int32", True)), returned=("3|",)),
        Case("UPDATE edge e SET code='up' FROM src e", "invalid", "42712"),
    ]


def merge_cases():
    base = "MERGE INTO sqlean_mutation.edge AS t USING src AS s ON t.id=s.id "
    original = ("3|old|1.20",)
    return [
        Case("MERGE INTO edge t USING (VALUES (41)) s(k) ON FALSE "
             "WHEN NOT MATCHED THEN INSERT(id,code) OVERRIDING USER VALUE VALUES(s.k,DEFAULT)",
             state=("3|old|1.20","41||")),
        Case("MERGE INTO edge t USING (VALUES (42)) s(k) ON FALSE "
             "WHEN NOT MATCHED THEN INSERT OVERRIDING SYSTEM VALUE VALUES(s.k)",
             state=("3|old|1.20","42||")),
        Case(base + "WHEN MATCHED AND s.v>1 THEN UPDATE SET price=s.v, code='new' "
             "WHEN NOT MATCHED THEN INSERT(id,price) VALUES (s.id,s.v)", state=("3|new|9.00",)),
        Case(base + "WHEN MATCHED AND t.price>1 THEN DELETE", state=()),
        Case(base + "WHEN MATCHED THEN DO NOTHING WHEN NOT MATCHED THEN DO NOTHING", state=original),
        Case(base + "WHEN MATCHED AND TRUE THEN DO NOTHING WHEN MATCHED THEN DELETE", state=original),
        Case(base + "WHEN NOT MATCHED THEN INSERT DEFAULT VALUES", state=original),
        Case(base + "WHEN NOT MATCHED AND id=3 THEN DO NOTHING", state=original),
        Case("MERGE INTO edge t USING (VALUES (5), (7)) AS s(k) ON t.id=s.k "
             "WHEN NOT MATCHED THEN INSERT VALUES (s.k)", state=("3|old|1.20", "5||", "7||")),
        Case("MERGE INTO edge t USING (SELECT ?::int AS id) AS s ON t.id=s.id AND ? "
             "WHEN MATCHED AND ? THEN UPDATE SET code = ? "
             "WHEN NOT MATCHED THEN INSERT(id,price) VALUES (s.id, ?)",
             params="int,bool,bool,text,int", values="3,TRUE,TRUE,'xy',8", state=("3|xy|1.20",)),
        Case("MERGE INTO edge t USING src s ON FALSE WHEN NOT MATCHED THEN INSERT DEFAULT VALUES",
             execute="23502", state=original),
        Case("MERGE INTO edge t USING (VALUES (3), (3)) AS s(k) ON t.id=s.k "
             "WHEN MATCHED THEN UPDATE SET price=0", execute="21000", state=original),
        Case(base + "WHEN NOT MATCHED AND t.id=3 THEN DO NOTHING", "invalid", "42P01"),
        Case(base + "WHEN NOT MATCHED AND t.code IS NULL THEN INSERT DEFAULT VALUES", "invalid", "42P01"),
        Case(base + "WHEN NOT MATCHED THEN INSERT(id) VALUES (t.id)", "invalid", "42P01"),
        Case(base + "WHEN MATCHED THEN DO NOTHING WHEN MATCHED AND s.v>0 THEN DELETE", "invalid", "42601"),
        Case(base + "WHEN NOT MATCHED THEN DO NOTHING WHEN NOT MATCHED THEN INSERT DEFAULT VALUES",
             "invalid", "42601"),
        Case(base + "WHEN MATCHED THEN UPDATE SET price=id", "invalid", "42702"),
        Case(base + "WHEN MATCHED THEN UPDATE SET id=3, id=5", "invalid", "42601"),
        Case(base + "WHEN MATCHED AND t.id THEN DELETE", "invalid", "42804"),
        Case(base + "WHEN NOT MATCHED THEN INSERT(id,code) VALUES (1)", "invalid", "42601"),
        Case("MERGE INTO edge e USING src e ON TRUE WHEN MATCHED THEN DO NOTHING", "invalid", "42712"),
        Case("MERGE INTO edge e USING (SELECT e.id) s ON TRUE WHEN MATCHED THEN DO NOTHING", "invalid", "42P01"),
        Case("MERGE INTO edge e USING src s JOIN src r ON s.id=r.id ON e.id=s.id "
             "WHEN MATCHED THEN DO NOTHING", "unsupported"),
    ]


def populations():
    crud = FIXTURES / "crud"
    no_output = []
    for category in ("insert", "update", "delete"):
        lines = (crud / (category + ".sql")).read_text().splitlines()
        require(len(set(lines)) == len(lines) == 50, category + " population changed")
        no_output.extend(Case(sql) for sql in lines)
    pg = FIXTURES / "postgresql"
    lines = (pg / "returning.sql").read_text().splitlines()
    types = json.loads((pg / "expected_types.json").read_text())["returning"]
    require(len(types) == len(lines) == len(set(lines)) == 50, "RETURNING population changed")
    type_names = {"i": "int32", "t": "text", "b": "bool", "r": "real"}
    returning = [Case(sql, columns=tuple((type_names[c.lower()], c.isupper()) for c in row))
                 for sql, row in zip(lines, types)]
    for name, directory, cases in [("crud", crud, no_output), ("returning", pg, returning)]:
        path = directory / "schema.json"
        yield name, path, table_setup(json.loads(path.read_text()), False), cases


def static(case, schema):
    args = ["--assurance", "contract", "--schema", str(schema), "--max-depth", str(case.depth)]
    if case.params:
        args += ["--param-types", case.params]
    proc = invoke(args, stdin=case.sql)
    require(not proc.stderr, f"{case.sql}: {proc.stderr}")
    report = strict_json(proc.stdout)
    require((proc.returncode, report.get("status"), report.get("profile"), report.get("assurance")) ==
            (EXIT_CODES[case.status], case.status, PROFILE, "declarative"), f"{case.sql}: {report}")
    if case.status != "valid":
        require(report["evidence"] == "none" and report["diagnostic"]["code"] and
                report["diagnostic"]["message"] and "outputColumns" not in report, f"{case.sql}: {report}")
        return []
    columns = report["outputColumns"]
    require(report["evidence"] == "declarative-derivation" and report["typePrecision"] == "exact"
            and report["catalogUnchanged"] is True, f"{case.sql}: {report}")
    require(all(type(c["nullable"]) is bool and isinstance(c["name"], str) for c in columns)
            and tuple((c["type"], c["nullable"]) for c in columns) == case.columns, f"{case.sql}: {columns}")
    collations = ["default" if t in ("text", "varchar(3)") else None for t, _ in case.columns]
    require(report["outputCollations"] == collations, f"{case.sql}: {report}")
    return [c["name"] + "|" + PG_TYPES[c["type"]] for c in columns]


def native(psql, setup, cases, descriptors):
    commands = ["BEGIN;", "SET LOCAL statement_timeout='5s';", "CREATE SCHEMA sqlean_mutation;",
                "SET LOCAL search_path=sqlean_mutation,pg_catalog;", *setup,
                "CREATE FUNCTION pg_temp.observe(command text) RETURNS text LANGUAGE plpgsql AS $$ "
                "BEGIN EXECUTE command; RETURN '00000'; EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END $$;"]
    expected = []
    for i, (case, desc) in enumerate(zip(cases, descriptors)):
        key = f"mutation-{i}"
        commands += ["SAVEPOINT test_row;", "\\echo " + key]
        expected.append(key)
        declarations = "(" + case.params.replace("?", "") + ")" if case.params else ""
        prep = "PREPARE mutation" + declarations + " AS " + question_parameters(case.sql).strip().removesuffix(";")
        commands.append("SELECT pg_temp.observe(" + sql_literal(prep) + ");")
        expected.append(case.prepare)
        if case.prepare == "00000":
            params = "(" + case.values + ")" if case.values else ""
            execute = "EXECUTE mutation" + params
            if case.status == "valid":
                commands += [execute, "\\gdesc"]
                expected.extend(desc or ["The command has no result, or the result has no columns."])
            if case.execute:
                commands.append("SELECT pg_temp.observe(" + sql_literal(execute) + ");")
                expected.append(case.execute)
            if case.returned:
                commands.append(execute + ";")
                expected.extend(case.returned)
            if case.state is not None:
                if not case.execute:
                    commands.append(execute + ";")
                commands.append("SELECT id,code,price FROM edge ORDER BY id;")
                expected.extend(case.state)
            commands.append("DEALLOCATE mutation;")
        commands.append("ROLLBACK TO SAVEPOINT test_row;")
    commands.append("ROLLBACK;")
    proc = run([*psql, "-XqAt", "-v", "ON_ERROR_STOP=1", "-F", "|"], input="\n".join(commands), timeout=120)
    seen = proc.stdout.splitlines()
    for line, want in enumerate(expected):
        if line >= len(seen) or seen[line] != want:
            key = next(item for item in reversed(expected[:line + 1]) if item.startswith("mutation-"))
            raise AssertionError((cases[int(key.split("-")[1])].sql, want, seen[line:line + 2]))
    require(len(seen) == len(expected), "unexpected trailing native output")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True, help="PostgreSQL 16 private cluster binaries")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temporary, connection(args) as psql:
        version = run([*psql, "-XAtc", "SHOW server_version_num"]).stdout.strip()
        require(160000 <= int(version) < 170000, "PostgreSQL 16 required")
        schema = Path(temporary) / "schema.json"
        schema.write_text(json.dumps(EDGE_SCHEMA))
        for name, path, setup, cases in [*populations(), ("boundaries", schema, EDGE_SETUP, edge_cases()),
                                         ("merge", schema, EDGE_SETUP, merge_cases())]:
            descriptors = [static(case, path) for case in cases]
            native(psql, setup, cases, descriptors)
            print(f"PASS: {name}: {len(cases)} mutation contract and PG {version} PREPARE outcomes, "
                  f"{sum(map(len, descriptors))} ordered result columns; {dict(Counter(c.status for c in cases))}")


if __name__ == "__main__":
    main()
