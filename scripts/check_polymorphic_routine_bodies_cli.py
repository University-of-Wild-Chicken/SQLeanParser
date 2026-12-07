#!/usr/bin/env python3
"""Compare concrete invocations of PostgreSQL's polymorphic SQL and PL/pgSQL bodies."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_plpgsql_body_corpus import SOURCE, statements
from check_postgresql_cli import connection


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    originals = {i: sql for i, _, sql in statements(SOURCE.read_text())}
    count = 0
    with connection(parser.parse_args()) as pg, TemporaryDirectory() as directory:
        path = Path(directory) / "invocation.json"

        def compare(source, types, query=None, value=None, state=None, boundary=None, outputs=None):
            nonlocal count
            path.write_text(json.dumps({"tables": [], **({"routineInvocationTypes": types} if types is not None else {})}))
            for sql in (source, canonical(source)):
                assert canonical(sql) == canonical(source)
                for tier, positive, negative in (("contract","valid","invalid"), ("checked","checked","rejected")):
                    status = "unsupported" if boundary else negative if state else positive
                    proc = invoke(["--assurance",tier,"--schema",str(path)], stdin=sql)
                    out = json.loads(proc.stdout)
                    assert (out["status"],proc.returncode) == (status,EXIT_CODES[status]), (source, types, tier, out)
                    if boundary or state:
                        assert out["diagnostic"]["code"] == (boundary or "postgresql."+state), out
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
        compare(originals[301], None, boundary="routine_polymorphic_invocation")
        compare(originals[323], ["int4range","integer","numeric"], "SELECT f1(int4range(1,2),1,2.5)",
                state="42883", boundary="routine_polymorphic_binding")
        compare("CREATE FUNCTION test(x anyelement) RETURNS anyelement LANGUAGE SQL AS 'SELECT $1'",
                ["text"], "SELECT test('value'::text)", "value")
        compare("CREATE FUNCTION test(x anycompatible,y anycompatible) RETURNS anycompatible LANGUAGE SQL AS 'SELECT $1'",
                ["smallint","bigint"], "SELECT pg_typeof(test(1::smallint,2::bigint))", "bigint")
        compare("CREATE FUNCTION test(x anyelement) RETURNS anyelement LANGUAGE SQL RETURN x", ["int"], state="42P13")
        compare("CREATE FUNCTION test(x anyelement, y anycompatible, OUT z anycompatible) RETURNS anyelement "
                "LANGUAGE plpgsql AS 'BEGIN z := x; END'", ["int","int"], state="42P13")
        # PostgreSQL parses these SQL bodies when validating the declaration.
        # A missing table and an incompatible final column surface only at invocation.
        for body, state, width in [
            ("SELECT $1", None, 1),
            ("SELECT x FROM absent_relation", "42P01", 1),
            ("SELECT $1; SELECT true", "42P13", 2),
        ]:
            sql = "CREATE FUNCTION deferred_body(x anyelement) RETURNS anyelement LANGUAGE sql AS $$" + body + "$$"
            for form in (sql, canonical(sql)):
                observed = json.loads(invoke(["--postgres-typed"], stdin=form).stdout)["statements"][0]
                assert observed["definitionBody"]["stage"] == "polymorphic-raw-body"
                assert observed["definitionBody"]["statementCount"] == width
                assert observed["static"]["diagnostic"]["code"] == "routine_polymorphic_invocation"
                native(pg, "BEGIN;" + form + ";ROLLBACK")
                answer = native(pg, "BEGIN;" + form + ";SELECT deferred_body(12);ROLLBACK", state)
                if state is None:
                    assert answer == "12"
    print(f"Checked {count} original/canonical polymorphic routine outcomes, both assurance tiers, native result "
          "types and values, OUT descriptors, SQLSTATEs and the missing-invocation boundary.")


if __name__ == "__main__":
    main()
