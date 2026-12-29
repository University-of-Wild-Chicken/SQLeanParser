#!/usr/bin/env python3
"""Default expansion and procedure selection in SQL-language function bodies."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_sql_callee_paths_cli import NORMAL, PIN, STOCK, snapshot, stub
from check_sql_signature_obligations_cli import CALLEES, creation, pinned
from check_vendored_postgresql_cli import source_spans, vendored_sources

# Each schema contains all ten callee names. A caller may spell public.setter()
# explicitly, even when public appears later in the search path.
FULL = "integer DEFAULT 2"
TWO = "boolean DEFAULT false, text DEFAULT NULL"


def definitions(namespace, suffix="", *, procedure=False, mismatched=False):
    for name, (args, result) in STOCK.items():
        params = ", ".join(arg for arg in (args, suffix) if arg)
        if procedure:
            yield f"CREATE PROCEDURE {namespace}.{name}({params}) LANGUAGE SQL AS 'SELECT 1'"
        else:
            if mismatched:
                result = {"setter": "integer", "functest_is_4a": "boolean", "recurse": "boolean",
                          "sepgsql_setcon": "integer"}.get(name, result)
            yield stub(namespace, name, params, result)


def scenarios():
    plain = list(definitions("public"))
    optional = list(definitions("alt", FULL))
    long = list(definitions("public", TWO))
    procs = list(definitions("alt", FULL, procedure=True))
    # Specify the expected SQLSTATE independently of both parsers.
    yield "public", ["public"], long, {}
    yield "optional", NORMAL, optional, {2: "42883"}
    yield "qualified", NORMAL, optional + long, {}
    yield "reversed", NORMAL[::-1], optional + long, {}
    yield "same", NORMAL, long + plain, dict.fromkeys(CALLEES, "42725")
    yield "conflict", NORMAL, optional + list(definitions("alt", TWO)) + plain, {
        k: "42725" for k in CALLEES if k != 2}
    yield "shadow", NORMAL, optional + plain, {}
    yield "skip", NORMAL, list(definitions("alt", "integer")) + long, {}
    yield "not-supplied", NORMAL, list(definitions("alt", "integer, integer DEFAULT 2")), dict.fromkeys(CALLEES, "42883")
    yield "procedure", NORMAL, list(definitions("public", TWO, procedure=True)), dict.fromkeys(CALLEES, "42809")
    yield "mixed", NORMAL, procs + plain, {k: "42809" for k in CALLEES if k != 2}
    yield "mixed-reversed", NORMAL[::-1], procs + plain, {}
    yield "mixed-tie", NORMAL, plain + list(definitions("public", FULL, procedure=True)), dict.fromkeys(CALLEES, "42725")
    yield "assignment", NORMAL, list(definitions("public", FULL, mismatched=True)), {
        2: "42P13", 16: "42P13", 103: "42804", 204: "42P13"}


def probes():
    # Unlike a missing trailing parameter, a supplied optional parameter
    # participates in overload selection and expression coercion.
    yield 16, [stub("alt", "sepgsql_setcon", "text DEFAULT NULL", "boolean")], "00000"
    yield 114, [stub("alt", "voidtest1", "bigint, text DEFAULT NULL", "integer"),
                stub("public", "voidtest1", "integer, integer DEFAULT NULL", "integer")], "00000"
    yield 114, [stub("alt", "voidtest1", "bigint, text DEFAULT NULL", "integer"),
                stub("public", "voidtest1", "double precision, integer DEFAULT NULL", "integer")], "00000"
    yield 114, [stub("alt", "voidtest1", "boolean, text DEFAULT NULL", "integer")], "42883"
    yield 432, [stub("alt", "setenv", "integer, text, integer DEFAULT 1", "integer")], "22P02"
    yield 432, ["CREATE PROCEDURE alt.setenv(integer,text,integer DEFAULT 1) LANGUAGE SQL AS 'SELECT 1'"], "42809"
    yield 432, [stub("alt", "setenv", "bigint, text, integer DEFAULT 1", "integer"),
                stub("public", "setenv", "integer, text, boolean DEFAULT NULL", "integer")], "42725"
    yield 432, [stub("alt", "setenv", "bigint, text, integer DEFAULT 1", "integer"),
                stub("public", "setenv", "text, text, boolean DEFAULT NULL", "integer")], "00000"

    # A fixed procedure can also win before conversion of an unknown
    # literal. Competing functions can remove that diagnostic entirely.
    numeric = "CREATE PROCEDURE alt.setenv(integer,text) LANGUAGE SQL AS 'SELECT 1'"
    string = "CREATE PROCEDURE alt.setenv(text,text) LANGUAGE SQL AS 'SELECT 1'"
    selected = stub("public", "setenv", "integer,text", "integer")
    yield 432, [numeric], "42809"
    yield 432, [numeric, stub("public", "setenv", "text,text", "integer")], "00000"
    yield 432, [string, selected], "42809"
    yield 432, [selected], "22P02"
    for arg in ["bigint", "boolean"]:
        yield 114, [f"CREATE PROCEDURE alt.voidtest1({arg}) LANGUAGE SQL AS 'SELECT 1'",
                    stub("public", "voidtest1", "double precision", "integer")], "00000"


def void_definitions():
    # Preserve the actual SQL implementations and signatures for three
    # pinned callees. The C test library for dblink is external, so install
    # a harmless SQL body under exactly the same ordinary input signature.
    files = {
        "contrib/dblink/sql/dblink.sql": (432, 11),
        "src/test/regress/sql/create_function_sql.sql": (114, 361),
        "src/test/regress/sql/privileges.sql": (299, 1275),
        "src/test/regress/sql/vacuum.sql": (418, 49),
    }
    result = {}
    for name, path, _ in vendored_sources():
        if name not in files:
            continue
        k, line = files[name]
        sql = path.read_text()
        text, = [sql[b:e] for _, b, e in source_spans(sql) if sql[:b].count("\n") + 1 == line]
        assert text.startswith("CREATE FUNCTION " + CALLEES[k][0] + "(")
        text = text.removesuffix(";").replace("CREATE FUNCTION ", "CREATE FUNCTION public.", 1)
        if k == 432:
            assert "AS :'regresslib'" in text
            text = text.split("AS :")[0] + "LANGUAGE SQL AS 'SELECT 1'"
        result[k] = text
    assert set(result) == {114, 299, 418, 432}
    return result


def void_inventory():
    actual = void_definitions()
    for k, (name, args, _, _) in CALLEES.items():
        if name == "sepgsql_getcon" and k != 13:
            continue
        yield actual.get(k, f"CREATE FUNCTION public.{name}({args}) RETURNS void LANGUAGE SQL AS 'SELECT 1'")


def view_binding(db, k):
    # A quoted SQL function does not store pg_depend edges for its body.
    # Create a view with the same input types, including unknown literals,
    # to observe which pg_proc identity the server selected.
    name, args, _, _ = CALLEES[k]
    expr = ("public." if k == 2 else "") + name
    inputs = "'PGSERVICEFILE', NULL::text" if k == 432 else ",".join(
        "NULL::" + arg for arg in args.split(",") if arg)
    with db.transaction(force_rollback=True):
        db.execute(f"CREATE VIEW public.default_path_probe AS SELECT {expr}({inputs}) IS NULL AS result")
        row, = db.execute("""SELECT n.nspname,
            ARRAY(SELECT format_type(t,NULL) FROM unnest(p.proargtypes) t), p.pronargdefaults
            FROM pg_rewrite r JOIN pg_depend d ON d.classid='pg_rewrite'::regclass AND d.objid=r.oid
            JOIN pg_proc p ON d.refclassid='pg_proc'::regclass AND p.oid=d.refobjid
            JOIN pg_namespace n ON n.oid=p.pronamespace
            WHERE r.ev_class='public.default_path_probe'::regclass AND p.proname=%s""", (name,)).fetchall()
        return row


def cases(db, schemas, definitions, expected, sources):
    db.execute("SELECT set_config('search_path',%s,true)", (",".join(schemas),))
    assert db.execute("SELECT current_schemas(true)").fetchone()[0] == ["pg_catalog", *schemas]
    for sql in definitions:
        db.execute(sql)
    for k, forms in sources.items():
        code = expected.get(k, "00000")
        for source in forms:
            creation(db, source, code)
        winner = None
        try:
            winner = view_binding(db, k)
            assert code in {"00000", "42P13", "42804", "42704"}, (k, code, winner)
        except psycopg.Error as err:
            assert err.sqlstate == code and code not in {"00000", "42P13", "42804"}, (k, code, err)
        yield k, code, winner


def check(path, tag, state, k, forms, rows, code, winner):
    a, b = rows
    doc = a["static"]
    assert a["ast"] == b["ast"] and doc == b["static"], (tag, k)
    assert doc["status"] == ("valid" if code == "00000" else "invalid"), (tag, k, code, doc)
    if code != "00000":
        assert doc["diagnostic"]["code"] == "postgresql." + code, (tag, k, code, doc)
    # Direct projections already handled by the main routine checker
    # do not emit the additional lookup evidence.
    if "sqlCallee" not in doc:
        assert code == "00000" and (k == 2 or (tag == "public" and k in {13, 14, 15})), (tag, k, doc)
    else:
        sel = doc["sqlCallee"]
        name, args, _, site = CALLEES[k]
        assert sel["searchPath"] == state["routineRegistry"]["searchPath"] and sel["site"] == site
        assert sel["callee"] == name and sel["schema"] == ("public" if k == 2 else None)
        if winner:
            namespace, inputs, defaults = winner
            assert (sel["selectedSchema"], sel["selectedInputs"]) == (namespace, inputs), (tag, k, sel, winner)
            if tag == "void":
                assert sel["selectedKind"] == "void-function" and sel["omittedDefaults"] == 0
            if defaults:
                omitted = len(inputs) - len([arg for arg in args.split(",") if arg])
                assert sel["selectedKind"] == "function" and sel["omittedDefaults"] == omitted <= defaults
        elif code == "42809":
            assert sel["selectedKind"] == "procedure" and sel["selectedSchema"] is not None
        else:
            assert sel["selectedSchema"] is sel["selectedInputs"] is None
    for form in forms:
        checked_report(EXE, path, form, doc)


def run(db, path):
    ids, raw = pinned()
    sources = {k: q for k, q in zip(ids, raw, strict=True) if k in CALLEES}
    base = typed(EXE, path, list(sources.values()), {"tables": []})
    pairs = [(k, q, row["canonical"]) for (k, q), row in zip(sources.items(), base, strict=True)]
    assert len(pairs) == 12 and digest(pairs) == PIN
    forms = {k: [source, printed] for k, source, printed in pairs}
    db.execute("CREATE SCHEMA alt; CREATE SCHEMA s")
    totals = Counter()
    tests = [(tag, schemas, defs, expected, forms) for tag, schemas, defs, expected in scenarios()]
    for i, (k, defs, code) in enumerate(probes()):
        tests.append((f"probe-{i}", NORMAL, defs, {k: code}, {k: forms[k]}))
    tests.append(("void", ["public"], list(void_inventory()),
                  {2: "42P13", 16: "42P13", 56: "42704", 103: "42804", 204: "42P13"}, forms))
    for tag, schemas, defs, expected, subset in tests:
        state = snapshot(schemas, defs)
        docs = typed(EXE, path, [text for texts in subset.values() for text in texts], state)
        with db.transaction(force_rollback=True):
            for i, (k, code, winner) in enumerate(cases(db, schemas, defs, expected, subset)):
                check(path, tag, state, k, subset[k], docs[i*2:i*2+2], code, winner)
                totals[code] += 1
    assert totals == {"00000": 107, "42883": 14, "42725": 36, "42809": 26,
                      "42P13": 6, "42804": 2, "22P02": 2, "42704": 1}
    print("SQL callee defaults and kinds", sum(totals.values()), dict(totals))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as folder:
        run(db, Path(folder) / "schema.json")


if __name__ == "__main__":
    main()
