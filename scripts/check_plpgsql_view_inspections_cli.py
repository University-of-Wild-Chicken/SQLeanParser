#!/usr/bin/env python3
"""Check first-use view attributes, statement lifetime and return observations."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_dynamic_obligations_cli import pairs
from check_initial_database_transitions_cli import local_cluster
from check_pg_expression_forms_cli import type_matrix
from check_pg_xml_constructors_cli import VALID as XML
from check_pg_xmltable_cli import VALID as XMLTABLE
from check_plpgsql_session_failures_cli import environment, observe
from check_polymorphic_obligations_cli import typed
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance

INPUTS = "eba81e116d4204667aa49b9f874a52b948a38080afe9c6775958561e3fbf13d4"
NATIVE = "bea78fae8e9da4afc16b8044ece802bafec943ec11b9e5356ffbcbc6f95dfbea"

# Original describe_sql invocations producing types outside the old four.
MATRIX = [
    0, 1, 2, 3, 7, 8, 20, 21, 25, 26, 38, 39, 43, 44, 55, 56, 57, 61, 62,
    73, 74, 75, 79, 80, 91, 92, 93, 97, 98, 136, 154, 172, 190, 208, 226,
    234, 262, 288, 306, 333, 351, 352, 369, 387, 405, 424, 505, 506, 507,
    511, 512, 513, 514,
]
TYPES = [
    "1::smallint", "1::numeric", "12::numeric(5)", "'4.25'::numeric(9,4)", "NULL::numeric(4,-2)",
    "3::real", "2.25::float8", "'2014-03-01'::date", "NULL::time", "NULL::timetz(3)",
    "NULL::timestamp(1)", "NULL::timestamptz(5)", "INTERVAL '2 minutes'", "NULL::interval(4)",
    "NULL::interval day to second(4)", "'x'::varchar", "'A'::varchar(4) COLLATE \"C\"",
    "'é'::char(2)", "'qq'::name", "'a'::bytea", "'[null]'::json", "'{\"v\":4}'::jsonb",
    "'00112233-4455-6677-8899-aabbccddeeff'::uuid", "'0101'::bit(4)", "'10'::varbit(5)",
    "ARRAY[1,2,3]", "ARRAY['red','blue']", "NULL::text[]", "NULL::numeric(4,2)[]",
    "NULL::varchar(3)[]", "NULL::int4range", "NULL::daterange", "NULL::int8multirange",
    "NULL::pg_catalog.oid", "NULL::pg_catalog.inet", "NULL::pg_lsn", "NULL::point",
    "NULL::jsonpath", "NULL::tsvector", "NULL::money", "NULL::macaddr",
]

MODES = {"describe_sql": ("type-name", "probe"), "inspect_sql": ("records", "observed"),
         "frame_observe": ("ordered-values", "framed"), "observe": ("first-row", "probe")}


def queries(mode):
    if mode == "type-name":
        matrix = type_matrix()
        for index in MATRIX:
            yield "matrix", matrix[index]
    elif mode == "first-row":
        for expr, _, _, label, *_ in XML:
            if label not in ("boolean", "text"):
                yield "xml", "SELECT " + expr
    elif mode == "records":
        yield "xmltable", XMLTABLE[8][0]
    if mode in {"prepared", "first-row"}:
        yield "additional", "SELECT 1 AS a, 2 AS b"
    if mode == "ordered-values":
        yield "additional", "SELECT * FROM (VALUES(2,4::numeric),(1,3::numeric)) AS j(id,val)"
        yield "additional", "SELECT 1::smallint AS id, 2 AS val"
    for expr in TYPES:
        yield "additional", "SELECT " + ("1 AS id, " if mode == "ordered-values" else "") + expr + " AS val"


def cases(binary):
    result = []
    for name, kind, forms, _ in pairs(binary):
        if kind != "view":
            continue
        mode, view = MODES[name]
        if "PREPARE observed" in forms[0]:
            mode, view = "prepared", "description"
        for i, (origin, query) in enumerate(queries(mode)):
            result.append((name, forms, mode, view, origin, query, environment([query], i % 2 == 0)))
    return result


def metadata(db, mode, query):
    # Install the query independently of either routine, retaining the
    # explicit column alias from the describe_sql frame.
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW inspected" + ("(r)" if mode == "type-name" else "") + " AS " + query)
        rows = db.execute("""
          SELECT a.attname, format_type(a.atttypid, a.atttypmod), a.atttypid::regtype::text,
                 NOT a.attnotnull, c.collname
          FROM pg_attribute AS a LEFT JOIN pg_collation AS c ON c.oid=a.attcollation
          WHERE attrelid='pg_temp.inspected'::regclass AND attnum>0 ORDER BY attnum
        """).fetchall()
    fields = [dict(name=n, type=t, regtype=r, nullable=b, collation=c) for n, t, r, b, c in rows]
    positions = list(range(1, len(rows) + 1)) if mode == "records" else [2 if mode == "ordered-values" else 1]
    return dict(mode=mode, attributes=fields, inspectedAttnums=positions,
                preparedName="observed" if mode == "prepared" else None)


def native(db, name, forms, mode, query):
    desc = metadata(db, mode, query)
    fields = desc["attributes"]
    field = fields[desc["inspectedAttnums"][0] - 1]
    results = [observe(db, form, name, [query]) for form in forms]
    require(results[0] == results[1], (mode, query, results))
    if mode == "type-name":
        require(results[0] == "00000|" + field["regtype"], (mode, query, results, desc))
    else:
        row = json.loads(results[0])
        if mode == "records":
            attrs = [{k: v for k, v in a.items() if k != "regtype"} for a in fields]
            header = ["00000", attrs]
        elif mode == "prepared":
            header = ["00000", field["name"], field["regtype"]]
        else:
            header = ["00000", field["name"], field["type"], field["collation"]]
        # XML constructors include three distinct handled execution errors.
        state = next((x[-1] for x in XML if mode == "first-row" and query == "SELECT " + x[0]), "00000")
        require(row[:-1] == [*header, state], (mode, query, results, desc))
    return desc, results


def compare(args, path, forms, env, view, desc):
    path.write_text(json.dumps(env))
    for form in forms:
        for tier, status, evidence in [("contract", "valid", "declarative-derivation"),
                                       ("checked", "checked", "checker-acceptance")]:
            doc = assurance(args.binary, form, tier, path)
            require(doc.pop("creationAssurance")["status"] == "unsupported"
                    and doc["stage"] == "plpgsql-body", (form, env, doc))
            if args.baseline:
                require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "plpgsql_dynamic_sql"
                        and "viewInspection" not in doc, (form, env, doc))
                continue
            require(doc["status"] == status and doc["evidence"] == evidence and doc["externalConditions"]
                    and doc.get("dynamicCommandBinding") == "temporary-view"
                    and doc.get("temporaryViewName") == view and doc.get("viewColumnCount") == len(desc["attributes"])
                    and doc.get("viewInspection") == desc, (form, env, desc, doc))
            if tier == "contract":
                require(typed(args.binary, form, path)["static"]["bodyAssurance"] == doc, (form, env, doc))


def controls(args, path, population, db):
    originals = {mode: forms[0] for _, forms, mode, *_ in population}
    active = "SELECT 2::smallint AS val"
    base = environment([active], False)
    envs = [
        {}, dict(plpgsqlInitialCatalog=False), dict(base, plpgsqlInitialCatalog=False),
        dict(base, routineInvocationNulls=[True]), dict(base, routineInvocationArguments=[]),
        dict(base, plpgsqlCommandText="SELECT 1::real"), dict(base, preparedState=[]),
        environment([active + " FROM not_defined"], True), environment([active + "; SELECT 1"], False),
        environment(["SELECT $1::numeric AS val"], True), environment(["SELECT 2::smallint AS val, 3 AS val"], False),
    ]
    tests = [(originals["prepared"], {"tables": [], **env}) for env in envs]
    for mode, text in [("ordered-values", active), ("ordered-values", "SELECT 2::real AS val, 1 AS id"),
                       ("ordered-values", "SELECT '{}'::json AS id, 2::real AS val"),
                       ("records", "SELECT 2::smallint AS t")]:
        tests.append((originals[mode], environment([text], True)))
    for mode, before, after in [
            ("prepared", "EXECUTE observed", "EXECUTE wrong"),
            ("prepared", "DEALLOCATE observed", "DEALLOCATE wrong"),
            ("first-row", "DROP VIEW probe", "DROP VIEW wrong"),
            ("type-name", "attnum=1", "attnum=2"),
            ("records", "ORDER BY attnum", "ORDER BY attname"),
            ("ordered-values", "ORDER BY id", "ORDER BY val")]:
        form = originals[mode]
        require(before in form, (mode, before))
        text = "SELECT 1 AS id, 2::real AS val" if mode == "ordered-values" else active
        tests.append((form.replace(before, after), environment([text], True)))
    for form, env in tests:
        path.write_text(json.dumps(env))
        doc = assurance(args.binary, form, "contract", path)
        require("viewInspection" not in doc, (form, env, doc))
        if env == {"tables": []} and not args.baseline:
            # With no invocation, the compact catalog certifies two example
            # commands. The caller's actual command is still unresolved.
            bindings = [dict(tables=[], plpgsqlCommandText=f"SELECT {n} AS a", plpgsqlInitialCatalog=True)
                        for n in (3, 7)]
            require(doc["status"] == doc["creationAssurance"]["status"] == "valid"
                    and doc["evidence"] == "declarative-derivation"
                    and doc["commandContext"] == dict(bindings=bindings, installation="temporary",
                         kind="dynamic", policy="checked-bindings", rule="view", schema="pg_temp")
                    and doc["invocationAssurance"]["status"] == "unsupported"
                    and doc["invocationAssurance"]["diagnostic"]["code"] == "plpgsql_dynamic_sql",
                    (form, env, doc))
            name, forms = next((name, forms) for name, forms, mode, *_ in population if mode == "prepared")
            require(forms[0] == form, "prepared helper changed")
            for binding in bindings:
                native(db, name, forms, "prepared", binding["plpgsqlCommandText"])
        else:
            require(doc["status"] == "unsupported", (form, env, doc))
    return len(tests)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    population = cases(args.binary)
    require(len({(forms[1], query) for _, forms, _, _, _, query, _ in population}) == len(population),
            "duplicate invocations")
    require(digest(encoded(population)) == INPUTS, "changed inputs")
    observations, counts = [], Counter()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "env.json"
        for name, forms, mode, view, origin, query, env in population:
            desc, returned = native(db, name, forms, mode, query)
            compare(args, path, forms, env, view, desc)
            observations.append([forms, env, desc, returned])
            counts[mode, origin] += 1
        held = controls(args, path, population, db)
    result = digest(encoded(observations))
    print("PL/pgSQL view inspections", len(population), dict(sorted(counts.items())), "guards", held, result)
    require(result == NATIVE and held == 21, "changed view replay")


if __name__ == "__main__":
    main()
