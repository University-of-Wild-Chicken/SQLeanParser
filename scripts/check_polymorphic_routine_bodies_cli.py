#!/usr/bin/env python3
"""Compare concrete invocations of PostgreSQL's polymorphic SQL and PL/pgSQL bodies."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_sql_polymorphic_projection_cli import check_projection
from check_assurance_cli import EXE, EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_initial_creation_cli import direct, typed
from check_plpgsql_body_corpus import SOURCE, statements
from check_polymorphic_obligations_cli import earlier_control
from check_postgresql_cli import connection
from sql_family_context import invocation
from plpgsql_body_context import symbolic_body


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    originals = {i: sql for i, _, sql in statements(SOURCE.read_text())}
    count = 0
    with connection(parser.parse_args()) as pg, TemporaryDirectory() as directory:
        path = Path(directory) / "invocation.json"

        def compare(source, types, query=None, value=None, state=None, boundary=None, outputs=None, context=None, fields=None):
            nonlocal count
            path.write_text(json.dumps({"tables": [], **(context or {}), **({"routineInvocationTypes": types} if types is not None else {})}))
            for sql in (source, canonical(source)):
                assert canonical(sql) == canonical(source)
                for tier, positive, negative in (("contract","valid","invalid"), ("checked","checked","rejected")):
                    status = "unsupported" if boundary else negative if state else positive
                    proc = invoke(["--assurance",tier,"--schema",str(path)], stdin=sql)
                    out = json.loads(proc.stdout)
                    assert (out["status"],proc.returncode) == (status,EXIT_CODES[status]), (source, types, tier, out)
                    if boundary or state:
                        assert out["diagnostic"]["code"] == (boundary or "postgresql."+state), out
                    if fields:
                        assert {k: out.get(k) for k in fields} == fields, out
                    if outputs:
                        assert [(c["name"],c["type"]) for c in out["routineOutputColumns"]] == outputs, out
                command = "BEGIN;" + sql.rstrip().rstrip(";") + ";" + (query or "") + ";ROLLBACK"
                observed = native(pg, command, state)
                if not state:
                    assert observed == (value or ""), (command, observed, value)
                count += 1

        fixtures = [
            (301,["integer"],"f1(42)","integer|43"),
            (301,["numeric"],"f1(4.5)","numeric|5.5"),
            (305,["integer"],"f1(42)","integer[]|{43,44}"),
            (308,["numeric[]"],"f1(ARRAY[4.5,7.7])","numeric|4.5"),
            (312,["integer[]"],"f1(ARRAY[2,4])","integer[]|{2,4}"),
            (317,["int4range"],"f1(int4range(42,49))","integer[]|{42,49}"),
            (317,["numrange"],"f1(numrange(NULL,7.8))","numeric[]|{NULL,7.8}"),
            (320,["integer","numeric"],"f1(2,4.5)","numeric[]|{2,4.5}"),
            (323,["int4range","integer","smallint"],"f1(int4range(42,49),11,2::smallint)","integer[]|{42,49,11,2}"),
            (328,["numrange","integer[]"],"f1(numrange(1,5),ARRAY[2])","numrange|[1,5)"),
        ]
        for i,types,call,value in fixtures:
            compare(originals[i], types, f"SELECT pg_typeof(x), x FROM (SELECT {call} AS x) s", value)
        compare(originals[331], ["int","int[]","int","numeric"],
                "SELECT x,pg_typeof(x),y,pg_typeof(y) FROM f1(11,ARRAY[1,2],42,34.5)",
                "{11,1,2}|integer[]|{42,34.5}|numeric[]",outputs=[("x","integer[]"),("y","numeric[]")])
        compare(originals[355], ["text"], "SELECT j,k FROM duplic('foo'::text)", "foo|{foo,foo}",
                outputs=[("j","text"),("k","text[]")])
        compare(originals[359], ["int4range"], "SELECT j,k FROM duplic(int4range(42,49))", "42|{42,49}",
                outputs=[("j","int32"),("k","integer[]")])
        for i in (316,327):
            compare(originals[i], None, state="42P13")
        # An empty variable list leaves the same stock call available.
        # A nonempty list still requires independent variable binding.
        compare(originals[301], None, "SELECT public.f1(42)", "43")
        compare(originals[301], None, "SELECT public.f1(42)", "43", context={"rawModeVariables": []})
        for form in (originals[301], canonical(originals[301])):
            call = direct(form, ["--schema", str(path)])
            assert call["bodyContext"]["site"] == "call"
            assert symbolic_body(call)["diagnostic"]["code"] == "routine_polymorphic_invocation"
        compare(originals[301], None, boundary="routine_polymorphic_invocation",
                context={"rawModeVariables": ["v"]})
        compare(originals[323], ["int4range","integer","numeric"], "SELECT f1(int4range(1,2),1,2.5)",
                state="42883")
        compare("CREATE FUNCTION test(x anyelement) RETURNS anyelement LANGUAGE SQL AS 'SELECT $1'",
                ["text"], "SELECT test('value'::text)", "value")
        compare("CREATE FUNCTION test(x anycompatible,y anycompatible) RETURNS anycompatible LANGUAGE SQL AS 'SELECT $1'",
                ["smallint","bigint"], "SELECT pg_typeof(test(1::smallint,2::bigint))", "bigint")
        compare("CREATE FUNCTION test(x anyelement) RETURNS anyelement LANGUAGE SQL RETURN x", ["int"], state="42P13")
        compare("CREATE FUNCTION test(x anyelement, y anycompatible, OUT z anycompatible) RETURNS anyelement "
                "LANGUAGE plpgsql AS 'BEGIN z := x; END'", ["int","int"], state="42P13")
        identity = "CREATE FUNCTION mr(x anymultirange) RETURNS anymultirange LANGUAGE SQL AS 'SELECT $1'"
        compare(identity, ["int4multirange"], "SELECT mr('{[1,4)}'::int4multirange)", "{[1,4)}")
        compare(identity, ["int4range"], "SELECT mr('[1,4)'::int4range)",
                state="42883")
        family = ("CREATE FUNCTION mr(x anycompatiblemultirange,y anycompatible) "
                  "RETURNS anycompatible LANGUAGE SQL AS 'SELECT $2'")
        compare(family, ["int4multirange", "smallint"],
                "SELECT pg_typeof(mr('{}'::int4multirange,2::smallint))", "integer")
        compare(family, ["int4multirange", "bigint"], "SELECT mr('{}'::int4multirange,2::bigint)",
                state="42883")
        compare("CREATE FUNCTION bad(VARIADIC anyelement) RETURNS int LANGUAGE sql AS 'SELECT 1'",
                ["integer[]"], state="42P13")
        compare("CREATE FUNCTION packed(VARIADIC anyarray) RETURNS anyelement LANGUAGE sql AS "
                "'SELECT greatest($1[1],max($1[i])) FROM generate_subscripts($1,1,true) g(i)'",
                ["integer[]"], "SELECT packed(VARIADIC ARRAY[3,5])", "5")
        compare("CREATE FUNCTION packed(anyelement,VARIADIC anyarray) RETURNS anyelement LANGUAGE sql AS "
                "'SELECT greatest($1,max($2[i])) FROM generate_subscripts($2,1,true) g(i)'",
                ["integer","integer[]"], "SELECT packed(1,VARIADIC ARRAY[3,5])", "5")
        compare("CREATE FUNCTION greeting(anyelement DEFAULT 'World'::text) RETURNS text LANGUAGE sql AS "
                "'SELECT $1::text'", ["integer"], "SELECT greeting(),greeting(3)", "World|3")
        compare("CREATE FUNCTION est(anyelement) RETURNS SETOF anyelement LANGUAGE sql COST 0.125 ROWS 1.75 "
                "AS 'SELECT $1'", ["integer"], "SELECT est(4)", "4", fields={"plannerCost": 0.125, "plannerRows": 1.75})
        record = ("CREATE FUNCTION pairs(anyarray) RETURNS SETOF record LANGUAGE sql AS "
                  "'SELECT i,$1[i] FROM generate_subscripts($1,1) g(i)'")
        attrs = [{"name": key, "type": "int", "nullable": True} for key in ("position", "item")]
        compare(record, ["int[]"], "SELECT * FROM pairs(ARRAY[8]) AS t(position int,item int)", "1|8",
                context={"plpgsqlExpectedRecord": attrs}, outputs=[("position", "int32"), ("item", "int32")])
        compare(record, ["int[]"], "SELECT * FROM pairs(ARRAY[8]) AS t(position int)",
                state="42P13", context={"plpgsqlExpectedRecord": attrs[:1]})
        compare(record, ["int[]"], boundary="routine_signature")
        # The SQL validator registers the declaration independently of a later
        # caller's SETOF record descriptor. At invocation each target position
        # admits assignment casts, including width-limited types.
        for sql in (record, canonical(record)):
            native(pg, "BEGIN;" + sql.rstrip(";") + ";ROLLBACK")
        for fields, declaration, value, state in [
            (["bigint", "text"], "position bigint,item text", "1|8", None),
            (["numeric", "numeric"], "position numeric,item numeric", "1|8", None),
            (["int", "varchar(2)"], "position int,item varchar(2)", "1|8", None),
            (["int", "bool"], "position int,item bool", None, "42P13"),
            (["int", "int", "int"], "position int,item int,extra int", None, "42P13"),
        ]:
            fields = [dict(name=n, type=t, nullable=True) for n, t in zip(("position", "item", "extra"), fields)]
            compare(record, ["int[]"], "SELECT * FROM pairs(ARRAY[8]) AS t(" + declaration + ")",
                    value=value, state=state, context={"plpgsqlExpectedRecord": fields})
        # The same admissible varchar(2) assignment can fail on a larger value.
        for sql in (record, canonical(record)):
            native(pg, "BEGIN;" + sql.rstrip(";") +
                   ";SELECT * FROM pairs(ARRAY[800]) AS t(position int,item varchar(2));ROLLBACK", "22001")
        native(pg, "CREATE TYPE public.colour AS ENUM ('red','blue')")
        enum = {"typeCatalog": {"searchPath": ["pg_catalog","public"], "relations": [],
                                "enums": [{"schema": "public", "name": "colour", "labels": ["red","blue"]}]}}
        convert = "CREATE FUNCTION label(anyenum) RETURNS text LANGUAGE plpgsql AS $$BEGIN RETURN $1::text; END$$"
        compare(convert, ["public.colour"], "SELECT label('blue'::colour)", "blue", context=enum)
        compare(convert, ["int"], "SELECT label(3)", state="42883")
        # Unconverted enum inputs must never acquire ordinary text operators.
        compare(convert.replace("$1::text", "upper($1)"), ["public.colour"], "SELECT label('red'::colour)",
                state="42883", boundary="routine_polymorphic_types", context=enum)
        # PostgreSQL parses these SQL bodies when validating the declaration.
        # A missing table and an incompatible final column surface only at invocation.
        path.write_text('{"tables":[]}')
        declaration = "CREATE FUNCTION deferred_body(x anyelement) RETURNS anyelement LANGUAGE sql AS $$"
        for body, state in [
            ("SELECT $1", None),
            ("SELECT x FROM absent_relation", "42P01"),
        ]:
            sql = declaration + body + "$$"
            for form in (sql, canonical(sql)):
                observed = typed(form)
                assert observed["definitionBody"]["stage"] == "polymorphic-raw-body"
                assert observed["definitionBody"]["statementCount"] == 1
                creation = observed["static"].copy()
                judgment = creation.pop("bodyAssurance")
                assert ("familyContext" in judgment) == (state is None)
                pending = invocation(judgment).copy()
                if state is None:
                    assert judgment["familyContext"] == dict(schema="public", domain="broad", policy="uniform",
                                                            count=7, admitted=7, refused=0)
                    proof = pending.pop("staticContract")
                    assert proof["kind"] == "polymorphic" and proof["rule"] == "projection"
                    assert proof["derivation"]["inputPositions"] == [1] and proof["obligations"]
                elif state == "42P01":
                    assert judgment["status"] == "invalid" and judgment["diagnostic"]["code"] == "postgresql.42P01"
                    assert judgment["polymorphicEntry"]["installation"] == "initial"
                    proof = pending.pop("staticContract")
                    assert proof["rule"] == "missing-range" and proof["derivation"]["sqlstate"] == state
                    assert proof["resultTypes"] is None and proof["derivation"]["relation"] == "absent_relation"
                assert creation["stage"] == "sql-creation" and creation["status"] == "valid"
                assert creation["outputRoutine"]["args"] == [2283] and creation["outputRoutine"]["result"] == 2283
                assert pending["stage"] == "sql-body" and pending["status"] == "unsupported"
                assert pending["diagnostic"]["code"] == "routine_polymorphic_invocation"
                plain = direct(form)
                checked = direct(form, level="checked")
                for doc in (plain, checked):
                    assert ("familyContext" in doc) == (state is None)
                    if state is None:
                        assert doc["familyContext"] == judgment["familyContext"]
                        assert doc["invocationAssurance"]["staticContract"] == proof
                plain, checked = invocation(plain), invocation(checked)
                assert plain.pop("creationAssurance") == creation and plain == pending
                registration = checked.pop("creationAssurance")
                assert checked["status"] == "unsupported" and checked["diagnostic"] == pending["diagnostic"]
                assert registration["status"] == "checked" and registration["stage"] == "sql-creation"
                assert registration["outputRoutine"] == creation["outputRoutine"]
                for extra in (["--schema", str(path)], ["--max-depth", "32"]):
                    for old in (typed(form, extra)["static"], direct(form, extra)):
                        assert "familyContext" not in old
                        if extra[0] == "--schema" and state is None:
                            old = check_projection(old, "contract", ["input:1"])
                            assert old["staticContract"] == proof
                        if extra[0] == "--schema" and state == "42P01":
                            assert old["polymorphicEntry"] == dict(judgment["polymorphicEntry"], installation="assumed")
                            old = invocation(old)
                            assert old["staticContract"] == proof
                        assert old["status"] == "unsupported" and old["diagnostic"] == pending["diagnostic"]
                        assert "outputRoutine" not in old and "creationAssurance" not in old
                native(pg, "BEGIN;" + form + ";ROLLBACK")
                answer = native(pg, "BEGIN;" + form + ";SELECT deferred_body(12);ROLLBACK", state)
                if state is None:
                    assert answer == "12"

        # Only the final SELECT supplies the result. Check all seven stock
        # bindings separately from the two calls with explicit argument types.
        body = "SELECT $1; SELECT true"
        sql = declaration + body + "$$"
        for form in (sql, canonical(sql)):
            observed = typed(form)
            assert observed["definitionBody"]["stage"] == "polymorphic-raw-body"
            assert observed["definitionBody"]["statementCount"] == 2
            creation = observed["static"]
            assert creation["outputRoutine"]["args"] == [2283] and creation["outputRoutine"]["result"] == 2283
            compact = typed(form, ["--schema", str(path)])["static"]
            assert all("familyContext" not in doc["bodyAssurance"] for doc in (creation, compact))
            earlier_control(EXE, form, None, "final-boolean", creation)
            pending = earlier_control(EXE, form, path, "final-boolean", compact)
            assert pending["diagnostic"] == creation["bodyAssurance"]["priorDiagnostic"]
            limited = ["--max-depth", "32"]
            assert typed(form, limited)["static"] == direct(form, limited) == pending
            native(pg, "BEGIN;" + form + ";ROLLBACK")
        compare(sql, ["integer"], "SELECT deferred_body(12)", state="42P13")
        compare(sql, ["boolean"], "SELECT deferred_body(false)", "t")

        for name in ("pg_temp.f", "pg_catalog.f", "abs", "_pg_index_position"):
            sql = f"CREATE FUNCTION {name}(anyelement) RETURNS anyelement LANGUAGE SQL AS 'SELECT $1'"
            for form in (sql, canonical(sql)):
                for old in (typed(form)["static"], direct(form)):
                    assert "familyContext" not in old
                    assert old["diagnostic"]["code"] == "routine_polymorphic_invocation"
                    assert "outputRoutine" not in old and "creationAssurance" not in old
    print(f"Checked {count} original/canonical polymorphic routine outcomes, both assurance tiers, native result "
          "types and values, OUT descriptors, SQLSTATEs and the missing-invocation boundary.")


if __name__ == "__main__":
    main()
