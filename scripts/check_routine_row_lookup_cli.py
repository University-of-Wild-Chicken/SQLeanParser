#!/usr/bin/env python3
"""Compare SQL argument, field and whole-row lookups in a private PostgreSQL 16.15 cluster."""
import argparse
import json
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import BASIC_SCHEMA, EXIT_CODES, ROOT, invoke
from check_create_schema_cli import canonical
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_routine_aliases_cli import relation_argument_cases


PROFILE = "sqlean-pg16-routine-body-v0.1"
FALLBACK = "argument-fallback"
WHOLE = "table-row-function"
STOCK = "builtin-row-function"

SETUP = [
    "CREATE TABLE users(id int NOT NULL, age int NOT NULL, name text NOT NULL, city text NOT NULL)",
    "INSERT INTO users VALUES (1,19,'A','B')",
    "CREATE TABLE orders(id int PRIMARY KEY)",
]
SCALAR = "CREATE FUNCTION public.n(int) RETURNS int LANGUAGE sql RETURN 99"
TEXT = "CREATE FUNCTION public.n(text) RETURNS int LANGUAGE sql RETURN 101"
ROW = "CREATE FUNCTION public.n(users) RETURNS int LANGUAGE sql RETURN 98"
TWICE = "CREATE FUNCTION public.n(u public.users) RETURNS int LANGUAGE sql RETURN u.age*2"
OTHER = "CREATE FUNCTION public.n(orders) RETURNS int LANGUAGE sql RETURN 97"
REAL_FIELD = "ALTER TABLE users ADD COLUMN n int DEFAULT 27"
SAME_NAME = "CREATE FUNCTION public.n(users, int DEFAULT 10) RETURNS int LANGUAGE sql RETURN 93"
SHADOW = "CREATE FUNCTION public.n(users) RETURNS text LANGUAGE sql RETURN 'test'"
OTHER_NAME = "CREATE FUNCTION public.delta(users) RETURNS int LANGUAGE sql RETURN 17"
REGISTRY = {
    "integer": [SCALAR],
    "text": [TEXT],
    "unrelated": [OTHER],
    "row": [ROW],
    "qualified": [TWICE],
    "overloaded": [SCALAR,ROW],
    "twoRows": [OTHER,ROW],
    "column": [ROW],
    "differentResult": [SHADOW],
    "renamed": [OTHER_NAME],
    "defaults": [SAME_NAME],
    "twoDefaults": ["CREATE FUNCTION public.n(users, int DEFAULT 10, int DEFAULT 3) RETURNS int LANGUAGE sql RETURN 91"],
    "required": ["CREATE FUNCTION public.n(users, int) RETURNS int LANGUAGE sql RETURN 95"],
    "ambiguous": [SAME_NAME,ROW],
    "variadic": ["CREATE FUNCTION public.n(users, variadic int[]) RETURNS int LANGUAGE sql RETURN 84"],
    "withScalar": [SCALAR,SAME_NAME],
    "stock": [],
    "omitted": None,
}
BUILTINS = [
    ('pg_column_size', '"any"', 'integer'),
    ('pg_typeof', '"any"', 'regtype'),
    ('quote_literal', 'anyelement', 'text'),
    ('quote_literal', 'text', 'text'),
    ('quote_nullable', 'anyelement', 'text'),
    ('quote_nullable', 'text', 'text'),
    ('row_to_json', 'record', 'json'),
    ('row_to_json', 'record, boolean', 'json'),
    ('to_json', 'anyelement', 'json'),
    ('to_jsonb', 'anyelement', 'jsonb'),
]
INVENTORY = """SELECT proname::text, oidvectortypes(proargtypes), prorettype::regtype::text
    FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace AND proname = ANY(%s)
    AND prokind='f' AND NOT proretset ORDER BY 1,2"""
USER = {"id":1,"age":19,"name":"A","city":"B"}
REVIEWED = "2913b23824b0fa72f9ddfc4a3b0020326975e8dd06526bedb162fa9dc1c90005"


def snapshot(group):
    user = deepcopy(json.loads(BASIC_SCHEMA.read_text())["tables"][0])
    require(user["name"] == "users" and [c["name"] for c in user["columns"]] == list(USER), user)
    user.pop("uniqueKeys", None)
    if group == "column":
        user["columns"].append({"name":"n","type":"int","nullable":True})
    schema = {"tables":[user,{"name":"orders","columns":[{"name":"id","type":"int"}]}]}
    definitions = REGISTRY[group]
    if definitions is not None:
        schema["routineRegistry"] = {"definitions":definitions,"searchPath":["public"]}
    return schema


def definitions(command, arg="n", result="int", name="f"):
    head = f"CREATE FUNCTION {name}({arg} int) RETURNS {result} LANGUAGE sql "
    yield head + "AS $$" + command + "$$"
    yield head + "BEGIN ATOMIC " + command + "; END"


def scenarios():
    # A scalar overload cannot accept the row. Cover the pre-existing
    # SELECT, UPDATE, DELETE and INSERT matrix in both SQL body syntaxes.
    for case in relation_argument_cases():
        if "f.n" in case.sql:
            error = "42703" if case.status == "invalid" else None
            yield "integer", case.sql, FALLBACK, error, None if error else int(case.result)
    args = [
        "SELECT f.n FROM users AS f",
        "SELECT n FROM users AS f",
        "SELECT f.n FROM users AS f",
        "SELECT f.age+f.n FROM users AS f",
        "UPDATE users AS f SET age=f.n RETURNING age",
        "DELETE FROM users AS f RETURNING f.n",
        "INSERT INTO users AS f(id,age,name,city) VALUES(101,42,'X','Y') RETURNING f.n",
        "SELECT f.n FROM users AS f WHERE f.n>0",
        "SELECT f.n FROM users AS f WHERE f.n<f.age",
        "SELECT f.n::bigint FROM users AS f",
        "SELECT -f.n FROM users AS f",
    ]
    for group, decision, v in [
        ("text", FALLBACK, 5), ("unrelated", FALLBACK, 5),
        ("row", WHOLE, 98), ("qualified", WHOLE, 38), ("overloaded", WHOLE, 98),
        ("twoRows", WHOLE, 98), ("column", None, 27),
    ]:
        values = [v,27 if group == "column" else 5,v,v+19,v,v,
                  84 if group == "qualified" else v,v,v if v<19 else None,v,-v]
        for idx,(body,value) in enumerate(zip(args,values,strict=True)):
            state = "42703" if decision == FALLBACK and idx == 2 else None
            for sql in definitions(body, "age" if idx == 2 else "n", "bigint" if idx == 9 else "int"):
                yield group, sql, None if idx == 1 else decision, state, value
    for sql in definitions(args[0]):
        yield "differentResult", sql, WHOLE, "42P13", None
        yield "omitted", sql, None, "outside", 5
        yield "defaults", sql, WHOLE, None, 93
        yield "twoDefaults", sql, WHOLE, None, 91
        yield "withScalar", sql, WHOLE, None, 93
        yield "required", sql, FALLBACK, None, 5
        yield "ambiguous", sql, None, "outside", 5
        yield "variadic", sql, None, "outside", 5
    for sql in definitions("SELECT chosen.delta FROM users AS chosen","delta","int","chosen"):
        yield "renamed", sql, WHOLE, None, 17
    for field, result, value in [
        ("pg_column_size", "int", "size"),
        ("row_to_json","json",USER), ("to_json","json",USER), ("to_jsonb","jsonb",USER),
        ("quote_nullable","text","'(1,19,A,B)'"), ("quote_literal","text","'(1,19,A,B)'"),
    ]:
        command = f"SELECT f.{field} FROM users AS f"
        for sql in definitions(command,field,result):
            yield "stock", sql, STOCK, None, value
        if result != "int":
            for sql in definitions(command,field):
                yield "stock", sql, STOCK, "42P13", None
    for sql in definitions("SELECT f.pg_typeof FROM users AS f","pg_typeof"):
        yield "stock", sql, STOCK, None, "oid"
    for sql in definitions("SELECT f.pg_typeof FROM users AS f","pg_typeof","regtype"):
        yield "stock", sql, STOCK, None, "users"


def forms():
    sources = list(dict.fromkeys(sql for _,sql,*_ in scenarios()))
    pairs = {source:(source,canonical(source)) for source in sources}
    require(fingerprint(list(pairs.values())) == REVIEWED, "review SQL routine qualifier spellings")
    return pairs


def reports(path, sql, decision, state):
    results = []
    for tier in ("contract","checked"):
        status = "invalid" if state else "valid"
        if tier == "checked":
            status = "rejected" if state else "checked"
        if state == "outside":
            status = "unsupported"
        process = invoke(["--assurance",tier,"--schema",str(path)], stdin=sql)
        out = json.loads(process.stdout)
        require(process.returncode == EXIT_CODES[status] and out["status"] == status, (sql,out))
        require(out["profile"] == PROFILE, (sql,out))
        require(out.get("qualifiedBinding") == decision, (sql,out))
        if decision:
            qualifier = "chosen" if "chosen" in sql else "f"
            field = ("delta" if qualifier == "chosen" else "n")
            if decision == STOCK:
                field = next(f for f,_,_ in BUILTINS if "f."+f+" " in sql or f'"f"."{f}"' in sql)
            require(out["argumentQualifier"] == qualifier and out["qualifiedField"] == field and
                    out["externalConditions"], (sql,out))
        if state:
            code = "whole_row_function" if state == "outside" else "postgresql." + state
            require(out["diagnostic"]["code"] == code and out["evidence"] == "none" and
                    "outputColumns" not in out, (sql,out))
        else:
            evidence = "declarative-derivation" if tier == "contract" else "checker-acceptance"
            require(out["evidence"] == evidence and out["outputColumns"] == [], (sql,out))
        results.append(out)
    return results


def native(conn, sql, state, value):
    import psycopg
    with conn.transaction(force_rollback=True):
        try:
            conn.execute(sql, prepare=False)
        except psycopg.Error as exc:
            require(exc.sqlstate == state, (sql,exc))
            return
        require(state in (None,"outside"), sql)
        if value == "size":
            value = conn.execute("SELECT pg_column_size(users) FROM users").fetchone()[0]
        if value == "oid":
            value = conn.execute("SELECT 'users'::regtype::oid").fetchone()[0]
        call = "SELECT chosen(5)" if "chosen" in sql else "SELECT f(5)"
        result = conn.execute(call).fetchone()[0]
        require(value == result, (sql,value,result))


def compare(conn, pairs, path):
    names = sorted({name for name,_,_ in BUILTINS})
    require(conn.execute(INVENTORY,(names,)).fetchall() == BUILTINS, "stock signatures changed")
    casts = conn.execute("""SELECT castsource::regtype::text, castcontext
        FROM pg_cast WHERE castsource IN ('regtype'::regtype,'json'::regtype,'jsonb'::regtype,'text'::regtype)
        AND casttarget='integer'::regtype AND castcontext IN ('i','a')""").fetchall()
    require(casts == [("regtype","a")], "whole-row assignment casts changed")
    count = 0
    for group, defs in REGISTRY.items():
        with conn.transaction(force_rollback=True):
            for sql in SETUP:
                conn.execute(sql)
            if group == "column":
                conn.execute(REAL_FIELD)
            for sql in defs or []:
                conn.execute(sql,prepare=False)
            path.write_text(json.dumps(snapshot(group)))
            for name, source, decision, state, value in scenarios():
                if name != group:
                    continue
                observations = []
                for sql in pairs[source]:
                    native(conn,sql,state,value)
                    observations.append(reports(path,sql,decision,state))
                require(observations[0] == observations[1], (source,observations))
                count += 1
    require(count == len(list(scenarios())), "unchecked lookup context")
    return count


FIELD_PROFILE = "sqlean-pg16-supplied-field-v0.1"
FIELD_SETUP = [
    "CREATE SCHEMA qa", "CREATE SCHEMA qb",
    "CREATE TABLE qa.users(id integer NOT NULL, name text NOT NULL, active boolean NOT NULL)",
    "INSERT INTO qa.users VALUES (1,'A',true)",
    "CREATE TABLE qb.users(id integer NOT NULL, title text)",
    "INSERT INTO qb.users VALUES (3,NULL)",
    "CREATE TABLE items(id integer NOT NULL, score integer, name text NOT NULL)",
    "INSERT INTO items VALUES (2,NULL,'B')",
    "SET LOCAL search_path = qa,qb,public",
]
FIELD_SELECTS = [
    ("SELECT qa.users.absent FROM qa.users", None),
    ("SELECT qa.users.to_json FROM qa.users", "json"),
    ("SELECT users.to_json FROM qa.users", "json"),
    ("SELECT d.absent FROM (SELECT qa.users.id FROM qa.users) d", None),
    ("SELECT d.absent FROM (SELECT id FROM items) d", None),
    ("SELECT d.to_json FROM (SELECT id FROM items) d", "json"),
    ("SELECT f.row_to_json AS data FROM qa.users AS f", "json"),
    ("SELECT qb.users.to_jsonb FROM qb.users", "jsonb"),
    ("SELECT qa.users.pg_typeof FROM qa.users", "regtype"),
    ("SELECT users.pg_column_size FROM qa.users", "int32"),
    ("SELECT d.pg_typeof FROM (SELECT id FROM items) d", "regtype"),
    ("SELECT t.quote_nullable FROM qb.users AS t", "text"),
    ("SELECT t.quote_literal FROM qa.users AS t", "text"),
    ("SELECT missing_source.unknown_field FROM items AS missing_source", None),
]
FIELD_PIN = "cefd70cb3e61f7f0433c02eb2696c2e29428445bf1452ef2f7c24d863a38d85d"


def field_snapshot():
    base = json.loads((ROOT/"fixtures/qualified_names/schema.json").read_text())
    tables = [t for t in base["tables"] if t["schema"] in ["qa","qb"] and t["name"] == "users"]
    require(len(tables) == 2, "fixture users lookup")
    tables.append({"name":"items","columns":[{"name":"id","type":"int"},
                  {"name":"score","type":"int","nullable":True},{"name":"name","type":"text"}]})
    return {"tables":tables,"routineRegistry":{"searchPath":["qa","qb","public"],"definitions":[]}}


def field_forms():
    pairs = {sql:(sql,canonical(sql)) for sql,_ in FIELD_SELECTS}
    require(fingerprint(list(pairs.values())) == FIELD_PIN, "review field lookups")
    return pairs


def describe(conn, sql, expected):
    import psycopg
    with conn.transaction(force_rollback=True):
        try:
            conn.execute("CREATE TEMP VIEW selected AS "+sql,prepare=False)
        except psycopg.Error as exc:
            require(expected is None and exc.sqlstate == "42703", (sql,exc))
            return None
        cols = conn.execute("""SELECT attname,format_type(atttypid,atttypmod),
            (SELECT collname FROM pg_collation WHERE oid=attcollation)
            FROM pg_attribute WHERE attrelid='pg_temp.selected'::regclass AND attnum>0""").fetchall()
        (label,ty,collation), = cols
        require(expected is not None and ty == {"int32":"integer"}.get(expected,expected), (sql,cols))
        records = conn.execute("SELECT * FROM selected").fetchall()
        require(len(records) == 1 and records[0][0] is not None, (sql,records))
        return label,collation,records


def field_reports(path, sql, expected, result, binding=STOCK):
    observations = []
    for tier in ("contract","checked"):
        if tier == "contract":
            status = "valid" if expected else "invalid"
        else:
            status = "checked" if expected else "rejected"
        p = invoke(["--assurance",tier,"--schema",str(path)], stdin=sql)
        out = json.loads(p.stdout)
        require(p.returncode == EXIT_CODES[status] and out["status"] == status and
                out["profile"] == FIELD_PROFILE and out["externalConditions"],(sql,out))
        if expected:
            require(out["qualifiedBinding"] == binding and out["outputColumns"] ==
                    [{"name":result[0],"type":expected,"nullable":binding == WHOLE}] and
                    out["outputCollations"] == [result[1]],(sql,out,result))
        else:
            require(out["refutation"] == "missing-qualified-field" and
                    out["diagnostic"]["code"] == "postgresql.42703" and
                    out["evidence"] == "none" and "outputColumns" not in out,(sql,out))
        observations.append(out)
    return observations


EXACT_USER = "CREATE FUNCTION public.to_json(qa.users) RETURNS int LANGUAGE sql RETURN 96"
EXACT_FIELDS = ["SELECT qa.users.to_json FROM qa.users", "SELECT users.to_json FROM qa.users"]


def compare_fields(conn, pairs, path):
    path.write_text(json.dumps(field_snapshot()))
    with conn.transaction(force_rollback=True):
        for sql in FIELD_SETUP:
            conn.execute(sql)
        for source, expected in FIELD_SELECTS:
            outcomes = []
            for sql in pairs[source]:
                result = describe(conn,sql,expected)
                outcomes.append((result,field_reports(path,sql,expected,result)))
            require(outcomes[0] == outcomes[1], (source,outcomes))

        # The same expressions can resolve to a different type. Without
        # registry information the ordinary field checker must defer.
        snapshot = field_snapshot()
        del snapshot["routineRegistry"]
        path.write_text(json.dumps(snapshot))
        for source in EXACT_FIELDS:
            for sql in pairs[source]:
                p = invoke(["--assurance","contract","--schema",str(path)], stdin=sql)
                out = json.loads(p.stdout)
                require(out["status"] == "unsupported" and
                        out["diagnostic"]["code"] == "whole_row_function", (sql,out))
        conn.execute(EXACT_USER)
        snapshot = field_snapshot()
        snapshot["routineRegistry"]["definitions"] = [EXACT_USER]
        path.write_text(json.dumps(snapshot))
        for source in EXACT_FIELDS:
            outcomes = []
            for sql in pairs[source]:
                result = describe(conn,sql,"int32")
                require(result[2] == [(96,)], (source,result))
                outcomes.append((result,field_reports(path,sql,"int32",result,WHOLE)))
            require(outcomes[0] == outcomes[1], (source,outcomes))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    texts = forms()
    field_texts = field_forms()
    with TemporaryDirectory() as tmp, local_cluster(parser.parse_args().local_bin) as conn:
        n = compare(conn, texts, Path(tmp)/"context.json")
        compare_fields(conn,field_texts,Path(tmp)/"fields.json")
    print(f"Passed {n} routine and {len(FIELD_SELECTS)+len(EXACT_FIELDS)} SELECT lookup scenarios in source and rendered form on PostgreSQL 16.15.")


if __name__ == "__main__":
    main()
