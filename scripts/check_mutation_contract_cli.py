#!/usr/bin/env python3
"""Compare bounded mutation contracts to PostgreSQL 16 analysis and execution."""
import argparse
from collections import Counter
from dataclasses import dataclass, replace
from hashlib import sha256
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
            "tid": "tid", "xid": "xid", "oid": "oid",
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
    diagnostic: str = ""
    paired: bool = False


I = ("int32", False)
S = ("varchar(3)", True)
N = ("numeric(5,2)", True)
TID = ("tid", False)
OID = ("oid", False)
XID = ("xid", False)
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
        Case("INSERT INTO edge (id) SELECT NULL", execute="23502", paired=True),
        Case("INSERT INTO edge (id) SELECT '7'", state=("3|old|1.20", "7||"), paired=True),
        Case("INSERT INTO edge (id) SELECT 'bad'", "invalid", "22P02", diagnostic="postgresql.22P02", paired=True),
        Case("UPDATE edge SET id = 1.5", state=("2|old|1.20",), paired=True),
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
             "unsupported", execute="42P10", diagnostic="on_conflict", paired=True),
        Case("INSERT INTO edge VALUES (1) ON CONFLICT (id) WHERE (SELECT TRUE) DO NOTHING",
             "invalid", "0A000", diagnostic="postgresql.0A000", paired=True),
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
        Case("DELETE FROM edge RETURNING ctid", columns=(TID,), paired=True),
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
             "WHEN MATCHED THEN DO NOTHING", state=original, paired=True),
    ]


def assignment_cases():
    return [
        # Type resolution of the original SELECT precedes target conversion.
        Case("INSERT INTO edge(id) SELECT '2147483648' AS n", "invalid", "22003", diagnostic="postgresql.22003"),
        Case("INSERT INTO edge(id) SELECT '2147483648' WHERE false", "invalid", "22003", diagnostic="postgresql.22003"),
        Case("INSERT INTO edge(id) SELECT '2147483648' FROM src", "invalid", "22003", diagnostic="postgresql.22003"),
        Case("INSERT INTO edge(id) SELECT 'bad' ORDER BY 1", "invalid", "42804", diagnostic="postgresql.42804"),
        Case("INSERT INTO edge(id) SELECT 'bad' UNION ALL SELECT '7'",
             "invalid", "42804", diagnostic="postgresql.42804"),
        Case("INSERT INTO edge(id) SELECT '7'::text", "invalid", "42804", diagnostic="postgresql.42804"),
        Case("INSERT INTO edge(id) SELECT '7' FROM src s WHERE s.id = 3"),
        Case("INSERT INTO edge(id) SELECT a FROM (SELECT '7' AS a) t",
             "invalid", "42804", diagnostic="postgresql.42804"),
        Case("INSERT INTO edge(id) SELECT '7' AS a ORDER BY 1", "invalid", "42804", diagnostic="postgresql.42804"),
        Case("INSERT INTO edge(id,code,price) SELECT '7' AS n, 'xyz', '4.125' RETURNING *",
             columns=(I, S, N), returned=("7|xyz|4.13",)),
        Case("INSERT INTO edge(id,code,price) SELECT NULL, NULL, NULL RETURNING id", columns=(I,)),
        Case("INSERT INTO edge(id,price) SELECT '7', 'not a decimal'",
             "invalid", "22P02", diagnostic="postgresql.22P02"),
        Case("INSERT INTO edge(id,code) SELECT 'bad' WHERE false", "invalid", "42601", diagnostic="write_targets"),
        Case("INSERT INTO edge(id,code) SELECT 'bad', 'text', NULL", "invalid", "42601", diagnostic="write_targets"),
        Case("INSERT INTO edge(id) SELECT 'bad', missing", "invalid", "42703", diagnostic="postgresql.42703"),
        Case("INSERT INTO edge(id) SELECT 'bad', 'x'::int", "invalid", "22P02", diagnostic="postgresql.22P02"),
        Case("INSERT INTO edge(id,code) SELECT '7', s.v::text FROM src AS s RETURNING id, code", columns=(I, S)),
        # Typed numeric assignment can still overflow at execution.
        Case("INSERT INTO edge(id) SELECT 1.5 RETURNING id", columns=(I,)),
        Case("INSERT INTO edge(id) SELECT 1::bigint RETURNING id", columns=(I,)),
        Case("INSERT INTO edge(id) VALUES ('7') RETURNING id", columns=(I,)),
        Case("INSERT INTO edge(id) VALUES ('bad') RETURNING id", "invalid", "22P02", diagnostic="postgresql.22P02"),
        Case("UPDATE edge SET id = 1.5 RETURNING id", columns=(I,), returned=("2",)),
        Case("UPDATE edge SET id = price RETURNING id", columns=(I,), returned=("1",)),
        Case("UPDATE edge SET id = 2147483648.5 RETURNING id", columns=(I,), execute="22003"),
        Case("UPDATE edge SET id = 'bad' RETURNING id", "invalid", "22P02", diagnostic="postgresql.22P02"),
        Case("UPDATE edge SET id = '8' RETURNING id", columns=(I,)),
        Case("UPDATE edge SET id = 'bad'::text RETURNING id", "invalid", "42804", diagnostic="postgresql.42804"),
        # Index predicates reject sublinks before inspecting their query.
        Case("INSERT INTO edge VALUES (3) ON CONFLICT(id) WHERE EXISTS (SELECT missing) DO NOTHING",
             "invalid", "0A000", diagnostic="postgresql.0A000"),
        Case("INSERT INTO edge VALUES (3) ON CONFLICT(id) WHERE (SELECT missing) DO NOTHING",
             "invalid", "0A000", diagnostic="postgresql.0A000"),
        Case("INSERT INTO edge VALUES (3) ON CONFLICT(code) WHERE (SELECT missing) DO NOTHING",
             "invalid", "0A000", diagnostic="postgresql.0A000"),
        Case("INSERT INTO edge VALUES (3) ON CONFLICT(missing) WHERE (SELECT TRUE) DO NOTHING",
             "invalid", "42703", diagnostic="postgresql.42703"),
        Case("INSERT INTO edge VALUES (3) ON CONFLICT(id) WHERE NOT (SELECT true) DO NOTHING",
             "invalid", "0A000", diagnostic="postgresql.0A000"),
        Case("INSERT INTO edge VALUES (3) ON CONFLICT(id) WHERE 1 IN (SELECT missing) DO NOTHING",
             "invalid", "0A000", diagnostic="postgresql.0A000"),
        Case("INSERT INTO edge VALUES (3) ON CONFLICT(id) WHERE (SELECT 1) = 1 DO NOTHING",
             "invalid", "0A000", diagnostic="postgresql.0A000"),
        # The physical relation namespace is independent of user columns.
        Case("DELETE FROM edge e WHERE e.id=3 RETURNING e.ctid AS original", columns=(TID,)),
        Case("DELETE FROM edge e RETURNING edge.ctid", "invalid", "42P01", diagnostic="relation_reference"),
        Case("DELETE FROM edge e RETURNING e.ctid, e.id", columns=(TID, I)),
        Case("DELETE FROM edge e USING src s WHERE e.id=s.id RETURNING ctid",
             "invalid", "42702", diagnostic="postgresql.42702"),
        Case("DELETE FROM edge WHERE false RETURNING tableoid", columns=(OID,)),
        # Source JOIN conditions cannot see the MERGE target. ON and MATCHED can.
        Case("MERGE INTO edge e USING src s LEFT JOIN src r ON s.id=r.id ON e.id=s.id "
             "WHEN MATCHED THEN UPDATE SET id=r.v"),
        Case("MERGE INTO edge e USING src s JOIN src r ON s.id=r.id ON e.id=s.id "
             "WHEN NOT MATCHED THEN INSERT(id) VALUES (r.id)"),
        Case("MERGE INTO edge e USING src s JOIN src r ON s.id=r.id ON e.id=s.id "
             "WHEN NOT MATCHED THEN INSERT(id) VALUES (e.id)",
             "invalid", "42P01", diagnostic="relation_reference"),
        Case("MERGE INTO edge e USING src s JOIN src r ON s.id=r.id ON e.id=s.id "
             "WHEN MATCHED THEN UPDATE SET id=v", "invalid", "42702", diagnostic="column_binding"),
        Case("MERGE INTO edge e USING src s JOIN src r ON s.id=r.id ON e.id=s.id "
             "WHEN NOT MATCHED AND e.id=3 THEN DO NOTHING",
             "invalid", "42P01", diagnostic="relation_reference"),
        # A JOIN has no single relation alias to compare with the target.
        Case("MERGE INTO edge e USING src s JOIN src e ON s.id=e.id ON true WHEN MATCHED THEN DO NOTHING"),
        Case("MERGE INTO edge e USING src e JOIN src r ON e.id=r.id ON true WHEN MATCHED THEN DO NOTHING"),
        Case("MERGE INTO edge e USING src s JOIN src s ON true ON true WHEN MATCHED THEN DO NOTHING",
             "invalid", "42712", diagnostic="duplicate_relation_alias"),
        Case("MERGE INTO edge e USING src s JOIN src r ON e.id=s.id ON true WHEN MATCHED THEN DO NOTHING",
             "invalid", "42P01", diagnostic="relation_reference"),
        Case("MERGE INTO edge e USING src s JOIN src r ON true ON id=s.id WHEN MATCHED THEN DO NOTHING",
             "invalid", "42702", diagnostic="column_binding"),
        Case("MERGE INTO edge e USING src s JOIN src r ON s.v ON e.id=s.id WHEN MATCHED THEN DO NOTHING",
             "invalid", "42804", diagnostic="join_predicate_type"),
        Case("MERGE INTO edge e USING src s JOIN src r USING (id) ON e.id=id WHEN MATCHED THEN DO NOTHING",
             "invalid", "42702", diagnostic="column_binding"),
        Case("MERGE INTO edge e USING src s JOIN src r USING (id) ON e.id=s.id WHEN MATCHED THEN DO NOTHING"),
        Case("MERGE INTO edge e USING src s CROSS JOIN src r ON e.id=r.id WHEN MATCHED THEN DO NOTHING"),
        Case("MERGE INTO edge e USING src s JOIN (SELECT id FROM src) r ON s.id=r.id ON e.id=s.id "
             "WHEN MATCHED THEN DO NOTHING"),
        Case("MERGE INTO edge e USING src s JOIN src r ON s.id=r.id JOIN src q ON q.id=r.id ON e.id=q.id "
             "WHEN MATCHED THEN DO NOTHING"),
        # System attributes remain outside star expansion, including in a USING join.
        Case("DELETE FROM edge RETURNING xmin", columns=(XID,)),
        Case("DELETE FROM edge RETURNING xmax", columns=(XID,)),
        Case("DELETE FROM edge RETURNING ctid,xmin,xmax,tableoid", columns=(TID, XID, XID, OID)),
        Case("DELETE FROM edge RETURNING ctid,*", columns=(TID, I, S, N)),
        Case("DELETE FROM edge USING src RETURNING edge.ctid", columns=(TID,)),
        Case("DELETE FROM edge USING src RETURNING src.ctid", columns=(TID,)),
        Case("DELETE FROM edge e USING src s RETURNING e.ctid,s.ctid", columns=(TID, TID)),
        Case("DELETE FROM edge RETURNING id,ctid AS physical,tableoid, code", columns=(I, TID, OID, S)),
        # Sort keys and DISTINCT can force a raw constant to text before assignment.
        Case("INSERT INTO edge(id) SELECT '9' WHERE false RETURNING id", columns=(I,)),
        Case("INSERT INTO edge(id) SELECT DISTINCT '9' RETURNING id",
             "invalid", "42804", diagnostic="postgresql.42804"),
        # The collated wrapper produces XX000 on 16.15. Leave its conversion deferred.
        Case("INSERT INTO edge(id) SELECT '9' COLLATE \"C\" RETURNING id",
             "unsupported", "XX000", diagnostic="assignment_cast"),
        Case("INSERT INTO edge(id) SELECT ('7') LIMIT 1"),
        Case("INSERT INTO edge(id) SELECT '7' UNION SELECT '8'", "invalid", "42804", diagnostic="postgresql.42804"),
        Case("INSERT INTO edge(id) SELECT (SELECT '7')", "invalid", "42804", diagnostic="postgresql.42804"),
        # All expression transformations of a row precede assignment coercion.
        Case("UPDATE edge SET id='bad', price='9000000000'::int", "invalid", "22003", diagnostic="postgresql.22003"),
        Case("UPDATE edge SET id='bad', price=missing", "invalid", "42703", diagnostic="column_binding"),
        Case("UPDATE edge SET id='bad' WHERE missing", "invalid", "42703", diagnostic="column_binding"),
        Case("UPDATE edge SET id='bad' RETURNING missing", "invalid", "42703", diagnostic="column_binding"),
        Case("INSERT INTO edge(id,code) VALUES ('bad','2147483648'::int)",
             "invalid", "22003", diagnostic="postgresql.22003"),
        Case("INSERT INTO edge(id) VALUES ('bad'),('2147483648'::int)",
             "invalid", "22P02", diagnostic="postgresql.22P02"),
        Case("INSERT INTO edge(id,price) SELECT 'bad','2147483648'", "invalid", "22P02", diagnostic="postgresql.22P02"),
        Case("INSERT INTO edge(id) SELECT '7' ORDER BY 1", "invalid", "42804", diagnostic="postgresql.42804"),
        Case("INSERT INTO edge(id) SELECT '7' ORDER BY 1+2"),
        # Duplicate names beneath an unaliased join matter only where referenced.
        Case("MERGE INTO edge e USING src e JOIN src r ON e.id=r.id ON e.id=3 WHEN MATCHED THEN DO NOTHING",
             "invalid", "42P09", diagnostic="ambiguous_relation_reference"),
        Case("MERGE INTO edge e USING src s JOIN src e ON s.id=e.id ON s.id=3 "
             "WHEN MATCHED THEN UPDATE SET code='ok'"),
        Case("MERGE INTO edge e USING src s JOIN src r ON s.id=r.id ON e.id=s.id "
             "WHEN MATCHED THEN UPDATE SET id=1.5"),
        Case("MERGE INTO edge e USING src s JOIN src r ON s.id=r.id ON e.id=s.id "
             "WHEN MATCHED THEN UPDATE SET id='bad'", "invalid", "22P02", diagnostic="postgresql.22P02"),
        # A sublink node is forbidden before checking its arguments.
        Case("INSERT INTO edge VALUES (3) ON CONFLICT(id) WHERE missing IN (SELECT true) DO NOTHING",
             "invalid", "0A000", diagnostic="postgresql.0A000"),
        Case("INSERT INTO edge VALUES (3) ON CONFLICT(id) WHERE missing = (SELECT true) DO NOTHING",
             "invalid", "42703", diagnostic="column_binding"),
    ]


def projection_cases():
    # PostgreSQL 16.15 reports an internal conversion error for an
    # untyped COLLATE wrapper projected into a numeric target. Preserve
    # XX000 as a regression observation and keep that conversion open.
    # A direct VALUES row still exposes the underlying constant. DISTINCT
    # and ORDER BY 1 first force text, just like an explicit text cast.
    for expr in ("'9'", "NULL", "'9'::text"):
        for target in ("code", "price", "id"):
            for collation in ('"C"', '"POSIX"'):
                value = expr + " COLLATE " + collation
                for pos, form in enumerate(("SELECT {}", "SELECT {} ORDER BY 1",
                                            "SELECT DISTINCT {}", "VALUES ({})")):
                    sql = f"INSERT INTO edge({target}) " + form.format(value)
                    if target == "code" or (pos == 3 and expr != "'9'::text"):
                        yield Case(sql)
                    elif pos == 0 and expr != "'9'::text":
                        yield Case(sql, "unsupported", "XX000", diagnostic="assignment_cast")
                    else:
                        yield Case(sql, "invalid", "42804", diagnostic="postgresql.42804")
    # The raw input ordinal follows star expansion. System attributes on
    # the non-preserved side of a join acquire nullability.
    yield Case("INSERT INTO edge(id, code,price) SELECT s.*, '3.14' FROM (SELECT 7 AS id,'xyz'::varchar AS code) s")
    yield Case("INSERT INTO edge(id, code,price) SELECT s.*, 'bad' FROM (SELECT 7 AS id,'xyz'::varchar AS code) s",
               "invalid", "22P02", diagnostic="postgresql.22P02")
    yield Case("INSERT INTO edge(id, code,price) SELECT '7',s.* FROM (SELECT 'xyz' AS code,1.0 AS price) s")
    yield Case("DELETE FROM edge e USING src s LEFT JOIN src r ON false WHERE e.id=s.id RETURNING e.ctid,r.ctid",
               columns=(TID, ("tid", True)))
    yield Case("INSERT INTO edge VALUES (3) ON CONFLICT(missing) WHERE (SELECT true) DO UPDATE SET code='x'",
               "invalid", "42703", diagnostic="postgresql.42703")


PAIR_SHA256 = "e18e6529d412b966ede589a6bf0d5ce6edebe9eb4722cff4045694d529e8f021"


def inference_cases():
    # AND and OR coerce their left argument to Boolean before the
    # right sublink is examined. Other binary operators postpone lookup.
    return [
        Case("INSERT INTO edge VALUES(3) ON CONFLICT(id) WHERE 1 AND (SELECT true) DO NOTHING",
             "invalid", "42804", diagnostic="postgresql.42804"),
        Case("INSERT INTO edge VALUES(3) ON CONFLICT(id) WHERE 1 OR (SELECT true) DO NOTHING",
             "invalid", "42804", diagnostic="postgresql.42804"),
        Case("INSERT INTO edge VALUES(3) ON CONFLICT(id) WHERE id AND (SELECT true) DO NOTHING",
             "invalid", "42804", diagnostic="postgresql.42804"),
        Case("INSERT INTO edge VALUES(3) ON CONFLICT(id) WHERE true AND (SELECT true) DO NOTHING",
             "invalid", "0A000", diagnostic="postgresql.0A000"),
        Case("INSERT INTO edge VALUES(3) ON CONFLICT(id) WHERE 'x' AND (SELECT true) DO NOTHING",
             "invalid", "22P02", diagnostic="postgresql.22P02"),
        Case("INSERT INTO edge VALUES(3) ON CONFLICT(id) WHERE missing AND (SELECT true) DO NOTHING",
             "invalid", "42703", diagnostic="column_binding"),
        Case("INSERT INTO edge VALUES(3) ON CONFLICT(id) WHERE NOT (SELECT missing) DO NOTHING",
             "invalid", "0A000", diagnostic="postgresql.0A000"),
        Case("INSERT INTO edge VALUES(3) ON CONFLICT(id) WHERE 1 = (SELECT missing) DO NOTHING",
             "invalid", "0A000", diagnostic="postgresql.0A000"),
        Case("INSERT INTO edge VALUES(3) ON CONFLICT(id) WHERE 1 + (SELECT missing) DO NOTHING",
             "invalid", "0A000", diagnostic="postgresql.0A000"),
        Case("INSERT INTO edge VALUES(3) ON CONFLICT(id) WHERE lower(code)=(SELECT missing) DO NOTHING",
             "invalid", "0A000", diagnostic="postgresql.0A000"),
        Case("INSERT INTO edge VALUES(3) ON CONFLICT(id) WHERE NOT 1 AND (SELECT missing) DO NOTHING",
             "invalid", "42804", diagnostic="operator_signature"),
        Case("INSERT INTO edge VALUES(3) ON CONFLICT(id) WHERE 'bad'::integer = (SELECT true) DO NOTHING",
             "invalid", "22P02", diagnostic="postgresql.22P02"),
        Case("INSERT INTO edge VALUES(3) ON CONFLICT(id) WHERE (SELECT 1) AND missing DO NOTHING",
             "invalid", "0A000", diagnostic="postgresql.0A000"),
        Case("INSERT INTO edge VALUES(3) ON CONFLICT(id) WHERE id = 1 AND (SELECT missing) DO NOTHING",
             "invalid", "0A000", diagnostic="postgresql.0A000"),
        Case("INSERT INTO edge VALUES(3) ON CONFLICT(id) WHERE id = 1 AND (SELECT true) IS NULL DO NOTHING",
             "invalid", "0A000", diagnostic="postgresql.0A000"),
        Case("INSERT INTO edge VALUES(3) ON CONFLICT(id) WHERE id = 1 OR missing IN (SELECT true) DO NOTHING",
             "invalid", "0A000", diagnostic="postgresql.0A000"),
        Case("INSERT INTO edge VALUES(3) ON CONFLICT(id) WHERE (id > 0) IS FALSE AND (SELECT true) DO NOTHING",
             "invalid", "0A000", diagnostic="postgresql.0A000"),
        # Explicit RHS casts transform before an earlier contextual conversion.
        Case("INSERT INTO edge(id,price) SELECT 'bad', '9000000000'::integer",
             "invalid", "22003", diagnostic="postgresql.22003"),
        Case("INSERT INTO edge(id) VALUES ('bad') ON CONFLICT(missing) WHERE (SELECT 1) DO NOTHING",
             "invalid", "22P02", diagnostic="postgresql.22P02"),
        Case("INSERT INTO edge(id) SELECT 'bad' ON CONFLICT(missing) WHERE (SELECT 1) DO NOTHING",
             "invalid", "22P02", diagnostic="postgresql.22P02"),
        Case("UPDATE edge SET id='bad' WHERE code",
             "invalid", "42804", diagnostic="predicate_type"),
        Case("MERGE INTO edge e USING src s JOIN src r ON s.id=r.id ON s.id=e.id WHEN MATCHED THEN UPDATE SET id='bad',price='9000000000'::int",
             "invalid", "22003", diagnostic="postgresql.22003"),
        Case("INSERT INTO edge(id) VALUES (7) ON CONFLICT(id) DO UPDATE SET id='bad' WHERE missing",
             "invalid", "22P02", diagnostic="postgresql.22P02"),
        Case("UPDATE edge SET id='7' COLLATE \"C\" RETURNING id", columns=(I,), returned=("7",)),
    ]


def paired_cases():
    cases = ([c for c in edge_cases() + merge_cases() if c.paired] + assignment_cases() +
             list(projection_cases()) + inference_cases())
    sources = [c.sql for c in cases]
    require(len(cases) == len(set(sources)) == 193, "mutation pair population changed")
    return cases


def paired_checks(psql, path, setup, cases, pin=None):
    # Require both spellings to give the same static judgment as their
    # direct command. Compare the result against PostgreSQL PREPARE and
    # the descriptor on the same fresh data, with rollback for every case.
    def typed(sql):
        reply = invoke(["--postgres-typed", "--schema", str(path)], stdin=sql)
        doc = strict_json(reply.stdout)
        require(not reply.returncode and not reply.stderr and doc["status"] == "typed", (sql, doc))
        item, = doc["statements"]
        return item

    spellings, descriptors, pairs = [], [], []
    for case in cases:
        left = typed(case.sql)
        right = typed(left["canonical"])
        require(all(left[k] == right[k] for k in ("ast", "canonical", "static")), case.sql)
        pairs.append([case.sql, left["canonical"]])
        for sql in (case.sql, left["canonical"]):
            form = replace(case, sql=sql)
            spellings.append(form)
            descriptors.append(static(form, path, expected=left["static"]))
    if pin is not None:
        require(sha256(json.dumps(pairs).encode()).hexdigest() == pin, "mutation spelling changed")
    native(psql, setup, spellings, descriptors)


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


def static(case, schema, expected=None):
    args = ["--assurance", "contract", "--schema", str(schema), "--max-depth", str(case.depth)]
    if case.params:
        args += ["--param-types", case.params]
    proc = invoke(args, stdin=case.sql)
    require(not proc.stderr, f"{case.sql}: {proc.stderr}")
    report = strict_json(proc.stdout)
    if expected is not None:
        require(expected == report, (case.sql, expected, report))
    if case.diagnostic:
        require(report["diagnostic"]["code"] == case.diagnostic, (case.sql, report))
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


def numeric_casts(psql):
    # A typed numeric RHS can be assigned across widths, including the
    # narrowing direction. No ordinary text type has such a numeric cast.
    sql = """
        SELECT src.typname, dst.typname
          FROM pg_catalog.pg_cast c
          JOIN pg_catalog.pg_type src ON src.oid = c.castsource
          JOIN pg_catalog.pg_type dst ON dst.oid = c.casttarget
         WHERE c.castcontext IN ('i','a') AND src.oid <> dst.oid
           AND src.typnamespace = 'pg_catalog'::regnamespace
           AND dst.typnamespace = 'pg_catalog'::regnamespace
           AND src.typname IN ('int2','int4','int8','numeric','float4','float8',
                               'name','text','varchar','bpchar')
           AND dst.typname IN ('int2','int4','int8','numeric','float4','float8')
    """
    names = ("int2", "int4", "int8", "numeric", "float4", "float8")
    observed = run([*psql, "-XAt", "-F", "|", "-c", sql]).stdout.splitlines()
    expected = {a + "|" + b for a in names for b in names if a != b}
    require(set(observed) == expected, ("numeric assignment casts", observed))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True, help="PostgreSQL 16 private cluster binaries")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temporary, connection(args) as psql:
        version = run([*psql, "-XAtc", "SHOW server_version_num"]).stdout.strip()
        require(160000 <= int(version) < 170000, "PostgreSQL 16 required")
        numeric_casts(psql)
        schema = Path(temporary) / "schema.json"
        schema.write_text(json.dumps(EDGE_SCHEMA))
        for name, path, setup, cases in [*populations(), ("boundaries", schema, EDGE_SETUP, edge_cases()),
                                         ("merge", schema, EDGE_SETUP, merge_cases())]:
            descriptors = [static(case, path) for case in cases]
            native(psql, setup, cases, descriptors)
            print(f"PASS: {name}: {len(cases)} mutation contract and PG {version} PREPARE outcomes, "
                  f"{sum(map(len, descriptors))} ordered result columns; {dict(Counter(c.status for c in cases))}")

        controls = paired_cases()
        paired_checks(psql, schema, EDGE_SETUP, controls, PAIR_SHA256)
        # A positive declaration of an immediate unique index supplies
        # the missing evidence for the same ON CONFLICT clause.
        indexed = json.loads(schema.read_text())
        indexed["tables"][0]["uniqueKeys"] = [["code"]]
        schema.write_text(json.dumps(indexed))
        unresolved, = (c for c in controls if c.diagnostic == "on_conflict")
        known = replace(unresolved, status="valid", diagnostic="", execute="")
        paired_checks(psql, schema, EDGE_SETUP + ["CREATE UNIQUE INDEX code_idx ON edge(code);"], [known])
        print(f"PASS: {len(controls)} mutation pairs and a supplied unique-index control")


if __name__ == "__main__":
    main()
