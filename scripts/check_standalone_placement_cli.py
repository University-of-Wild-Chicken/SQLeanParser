#!/usr/bin/env python3
"""Compare conditional table placements and PostgreSQL 16.15 catalog entries."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import copy
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES
from check_create_population_cli import compare_constraints, compare_properties, normalized, relation_sql
from check_definition_prerequisites_cli import code, compare_typed, digest, direct, paired
from check_initial_database_transitions_cli import local_cluster
from check_isolated_registrations_cli import AUX, EMPTY_SCHEMA, default_sql, native_signature
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import EMPTY, probes
from check_table_shape_obligations_cli import HEAD
from check_vendored_postgresql_cli import collect

PROFILE = "sqlean-pg16-standalone-placement-v0.1"
GENERATED = 1264
# Sorted, reviewed IDs in the upstream CREATE TABLE population.
UPSTREAM = (
    5, 6, 8, 9, 10, 12, 13, 30, 87, 88, 89, 91, 127, 128, 182, 183, 208, 235, 259, 260, 261, 262, 265,
    266, 312, 318, 322, 323, 326, 362, 500, 517, 582, 632, 633, 653, 776, 777, 824, 825, 826, 827, 830,
    861, 868, 880, 931, 934, 935, 943, 946, 958, 966, 973, 975, 976, 978, 986, 1121, 1147, 1150, 1151,
    1191, 1202, 1403, 1404, 1405, 1406, 1407, 1409, 1411, 1412, 1472, 1473, 1474, 1475, 1494, 1566,
    1569, 1571, 1572, 1573, 1574, 1575, 1578, 1584, 1585, 1682, 1706, 1707, 1709, 1710, 1711, 1720,
    1735, 1847, 1877, 1878, 1879, 1888, 1889, 1894, 1917, 1919, 1929, 1933, 1942, 1949, 1977, 1978,
    1979, 2015, 2016, 2017, 2018, 2019, 2034, 2035, 2036, 2038, 2058, 2108, 2109, 2110, 2112, 2119,
    2120, 2122, 2126, 2129, 2163, 2186, 2206, 2264, 2283, 2286, 2290, 2292, 2307, 2312, 2316, 2322,
    2361, 2362, 2369, 2386, 2453, 2519, 2526, 2620, 2751, 2752, 2753, 2817, 2991, 3195, 3208, 3210,
    3211, 3320, 3322, 3328, 3332, 3352, 3368, 3369, 3394, 3500, 3516, 3521, 3599, 3600, 3620, 3625,
    3662, 3679, 3680, 3681,
)
BEFORE = "768097ad899889ad0c39076a4e460d921e4ee5a2259f78dbebcb2ffbb18ea921"
CHECKED = "4658a10f7a9d85fcd2db335d671fb63519f8acf4a5d36705bf8c21578327e3b5"
PAIRS = "5d21ce48576fa0a55a361c6cda9357b21bd63c00fb9468f4d163862432e90925"
RESULT = "db2c721776521fad0fb39b876ca19e78740d8c7758aab78737f7d44b5bb76504"
NATIVE = "fb159acf4c5c7b54b8ed5eb550b94a207dbda2b7bcbc2b2e03f7d543260b03ea"


def upstream():
    _, _, sources, _ = collect()
    population = sorted(q for q in sources if HEAD.match(q))
    require(len(population) == 3682 and
            digest(population) == "167f3257cce089e606d5cd5b450ea05e9c3cbb52e2bfc2030b4d7f22328a55b8",
            "changed CREATE TABLE population")
    selected = [population[i] for i in UPSTREAM]
    require(len(set(selected)) == len(selected) == 178 and
            digest(selected) == "d640c62a029689d06397dda52cc79ec879de0ca737f4ab1328d79a58671bca0f",
            "changed placement inputs")
    return selected


def changed():
    return {q: ("valid", None) for q in upstream()}


def registration(report, schema):
    require(report["status"] == "valid" and report["profile"] == PROFILE and
            report["evidence"] == "declarative-derivation" and not report["catalogUnchanged"] and
            report["outputColumns"] == report["outputCollations"] == [] and
            all(k not in report for k in ("staticContract", "isolatedHeap", "outputCatalog", "diagnostic")), report)
    conditions = report["externalConditions"]
    reg = report["tableRegistration"]
    require(reg["table"]["schema"] == reg["requiredSchema"] == schema and
            reg["sessionTemporary"] == (reg["persistence"] == "t") and reg["table"]["exposeUnqualified"] and
            len(conditions) == 3 and "empty, writable and visible" in conditions[0], report)
    if schema == "pg_temp":
        require(reg["sessionTemporary"] and "pg_temp" in conditions[0], report)
    elif schema is not None:
        require(not reg["sessionTemporary"] and json.dumps(schema) in conditions[0], report)
    return reg


def generated(report):
    reg = registration(report, None)
    require(reg["table"] == dict(name="witness_1", schema=None, exposeUnqualified=True, columns=[],
                                 primaryKey=[], uniqueKeys=[], namedKeys={}, columnCollations=[]) and
            reg["relations"] == ["witness_1"] and reg["rowType"] == "witness_1" and
            reg["arrayType"] == "_witness_1" and reg["persistence"] == "p" and reg["onCommit"] is None and
            reg["properties"] == dict(attributes=[], constraints=[], options=[], sequences=[], partition=None,
                                      bound=None), reg)


RELATIVE = relation_sql(include_public=True).replace("n.nspname IN ('ddl','public')", "n.nspname=%s")


def inspect(db, text, schema):
    from psycopg import sql
    import psycopg

    require(HEAD.match(text) and ";" not in text.strip().removesuffix(";"), ("unexpected DDL", text))
    # Removing the named destination invalidates the assumption even when
    # 'tables' stays empty. pg_temp is a session alias. Hide public only
    # inside the disposable fixture's rollback transaction.
    if schema not in (None, "pg_temp"):
        with db.transaction(force_rollback=True):
            if schema == "public":
                db.execute("ALTER SCHEMA public RENAME TO hidden_fixture")
            try:
                with db.transaction(force_rollback=True):
                    db.execute(text, prepare=True)
            except psycopg.Error as exc:
                require(exc.sqlstate == "3F000", (text, "absent schema", exc.sqlstate))
            else:
                raise AssertionError(("absent schema succeeded", text))
    with db.transaction(force_rollback=True):
        if schema not in (None, "pg_temp", "public"):
            db.execute(sql.SQL("CREATE SCHEMA {}").format(sql.Identifier(schema)))
            db.execute(sql.SQL("SET LOCAL search_path = {}").format(sql.Identifier(schema)))
        db.execute(text, prepare=True)
        row, = db.execute(RELATIVE, (schema or "public",)).fetchone()[0]
        aux, = db.execute(AUX, (row["relOid"],)).fetchall()
        require(aux[7] == (row["persistence"] == "t") and aux[8], (text, aux))
        require((schema in (None, "pg_temp")) if aux[7] else row["id"][0] == (schema or "public"), (text, row))
        require(db.execute("SELECT pg_table_is_visible(%s)", (row["relOid"],)).fetchone() == (True,), text)
    require(db.execute(EMPTY_SCHEMA).fetchone() == (True,), ("rollback left names", text))
    return row, aux


def assigned(col):
    value, kind = col["default"], col["type"]
    if kind.startswith("BIT") and re.fullmatch("B?'[01]+'", value):
        cast = "bit varying" if kind.startswith("BIT VARYING") and not value.startswith("B") else '"bit"'
        return value.removeprefix("B") + "::" + cast
    if kind == "DOUBLE PRECISION" and re.fullmatch(r"[0-9]+\.[0-9]+", value):
        return value
    if value in ('"now"()', '"random"()'):
        return value.replace('"', "")
    if value == 'CAST("timeofday"() AS TIMESTAMP)':
        return "(timeofday())::timestamp without time zone"
    if match := re.fullmatch(r'\(CAST\("now"\(\) AS DATE\) ([+-] [0-9]+)\)', value):
        return "((now())::date " + match[1] + ")"
    if match := re.fullmatch(r'''"repeat"\(('[^']*'), ([0-9]+)\)''', value):
        return f"repeat({match[1]}::text, {match[2]})"
    if match := re.fullmatch(r"\(([0-9]+) IN \(([0-9]+(?:, [0-9]+)+)\)\)", value):
        return f"({match[1]} = ANY (ARRAY[{match[2]}]))"
    return default_sql(col)


def compare(db, reg, form, row, aux):
    table, props = reg["table"], reg["properties"]
    columns = [[z["name"], normalized(z["type"]).replace(", ", ","), z["nullable"]] for z in table["columns"]]
    action = "drop" if "ON COMMIT DROP" in form else "delete" if "ON COMMIT DELETE ROWS" in form else None
    require(row["columns"] == columns and table["name"] == row["id"][1] and
            all(not col["primaryKey"] and not col["unique"] for col in table["columns"]), (form, columns))
    require(reg["persistence"] == row["persistence"] and reg["onCommit"] == action and
            aux[:2] == (reg["rowType"], reg["arrayType"]) and not aux[3] and not aux[4] and
            aux[2] == ("heap" if row["kind"] == "r" else None) and not row["parents"] and row["ofType"] is None and
            sorted(reg["relations"]) == sorted(aux[6]), (form, reg, aux))
    compare_properties(props, row)
    expected = copy.deepcopy(props)
    for ct in expected["constraints"]:
        if "foreignKey" in ct:
            # Both public identities must name the same table. Compare
            # against its actual placement, including the session slot.
            require(ct["foreignKey"]["target"] == [table["schema"], table["name"]], (form, ct))
            ct["foreignKey"]["target"] = row["id"]
    compare_constraints(expected, table, row)
    named = {k["name"]: [columns[i-1][0] for i in k["keys"]] for k in row["constraints"] if k["kind"] in ("p", "u")}
    primary = [named[k["name"]] for k in row["constraints"] if k["kind"] == "p"]
    uniques = [named[k["name"]] for k in row["constraints"] if k["kind"] == "u"]
    require(named == table["namedKeys"] and primary == ([table["primaryKey"]] if table["primaryKey"] else []) and
            sorted(uniques) == sorted(table["uniqueKeys"]), (form, named, table))
    coll = {e["column"]: e["collation"] for e in table["columnCollations"]}
    for name, typ, _ in columns:
        if typ.split("(")[0].strip() in ("character", "character varying", "text", "text[]", "bpchar"):
            coll.setdefault(name, "default")
        if typ == "name":
            coll.setdefault(name, "C")
    require(coll == row["columnCollations"], (form, coll, row["columnCollations"]))
    defaults = {col["name"]: assigned(col) for col in table["columns"] if "default" in col}
    for seq in props["sequences"]:
        require(seq["column"] not in defaults, (form, seq, defaults))
        if seq["dependency"] == "a":
            name, = db.execute("SELECT quote_ident(%s)", (seq["name"],)).fetchone()
            defaults[seq["column"]] = "nextval('" + name.replace("'", "''") + "'::regclass)"
    require(defaults == (aux[5] or {}), (form, defaults, aux[5]))


def native_pair(db, report, text, form, schema):
    pair = []
    for sql in (text, form):
        row, aux = inspect(db, sql, schema)
        if report is not None:
            compare(db, registration(report, schema), form, row, aux)
        pair.append(native_signature(row, aux))
    require(pair[0] == pair[1], ("native canonical drift", text, form))
    return pair[0]


def matrix():
    bodies = [
        "(i int PRIMARY KEY)",
        "(i serial PRIMARY KEY, t text COMPRESSION pglz)",
        "(i int PRIMARY KEY, parent int REFERENCES t(i))",
        "(i int DEFAULT 4, j text DEFAULT 'sample')",
        "(i int, j text, UNIQUE(i) INCLUDE(j))",
        "(i int CHECK(i > 0) NO INHERIT)",
        "(n name, o oid, a inet, b box, c xml)",
        "(i int DEFAULT 1) PARTITION BY RANGE(i)",
    ]
    return [(schema, f'CREATE TABLE "{schema}".t {body}')
            for schema in ["public", "pg_temp", "Case", "S 1"] for body in bodies]


BOUNDARIES = [
    "CREATE TABLE public.t(i abc.unknown_type)",
    "CREATE TEMP TABLE public.t(i int)",
    "CREATE UNLOGGED TABLE pg_temp.t(i int)",
    "CREATE TABLE public.t(i serial CONSTRAINT t_i_seq UNIQUE)",
    "CREATE TABLE public.t(i int DEFAULT nextval('missing'))",
    "CREATE TABLE public.t(i int PRIMARY KEY, j int REFERENCES other.t(i))",
    "CREATE TABLE public.t(i int PRIMARY KEY, j int REFERENCES t(missing))",
    "CREATE TABLE public.t(i int UNIQUE DEFERRABLE, j int REFERENCES t(i))",
    "CREATE TABLE public.t(i int PRIMARY KEY, j int REFERENCES other_table(i))",
    "CREATE TABLE public.t(i int, j int, UNIQUE(i)) PARTITION BY RANGE(j)",
    "CREATE TABLE public.t(i int, LIKE absent)",
    "CREATE TABLE public.t(i int) TABLESPACE absent",
    "CREATE TABLE public.t(i int) USING missing",
    "CREATE TABLE public.t(i text COMPRESSION lz4)",
    "CREATE TABLE public.t(i int DEFAULT 1) INHERITS (parent)",
    "CREATE TABLE IF NOT EXISTS public.t(i serial)",
    "CREATE TABLE pg_catalog.candidate(i int)",
    "CREATE TABLE public.t(i int) ON COMMIT DROP",
    "CREATE TABLE public.t(i anyarray)",
    "CREATE TABLE public.t(i int, j int GENERATED ALWAYS AS (i + 1) STORED) PARTITION BY LIST(j)",
]
STATES = [
    "3F000", "42P16", "42P16", "42P07", "42P01", "3F000", "42703", "55000", "42P01", "0A000",
    "42P01", "42704", "42704", "00000", "42P01", "00000", "42501", "42P16", "42P16", "42P17",
]


def prior_modes(binary, path, cases, rows):
    def prior(case):
        index, q, f = case
        outputs = []
        for spelling in (q, f):
            for mode in ("contract", "checked"):
                proc = subprocess.run([binary, "--assurance", mode, "--schema", path], input=spelling,
                                      capture_output=True, text=True, timeout=30)
                result = json.loads(proc.stdout)
                require(not proc.stderr and proc.returncode == EXIT_CODES[result["status"]], (index, mode, proc))
                outputs.append(result)
        require(outputs[:2] == outputs[2:], ("prior direct canonical drift", index))
        return outputs[:2]

    with ThreadPoolExecutor(max_workers=3) as pool:
        contracts, checked = zip(*pool.map(prior, cases))
    require(list(contracts) == rows and digest(checked) == CHECKED, "changed direct baseline reports")
    counts = Counter((r["status"], code(r)) for r in checked)
    require(counts == {("unsupported", "ddl_shape"): 142, ("rejected", "expanded.rejected"): 30,
                       ("checked", None): 6}, counts)


def replay(args, db, path):
    texts = upstream()
    forms, rows = paired(args.binary, path, EMPTY, texts)
    require((forms, rows) == paired(args.binary, path, {"tables": []}, texts), "empty variable drift")
    schemas = [item["ast"]["createTable"]["create"]["schema"] for item in compare_typed(args.binary, path, texts)]
    cases = list(zip(UPSTREAM, texts, forms, strict=True))
    reviewed = list(zip(UPSTREAM, texts, forms, schemas, strict=True))
    require(digest(reviewed) == PAIRS, "unreviewed spelling or destination")
    if args.baseline:
        require(digest(rows) == BEFORE and all(r["status"] == "unsupported" for r in rows) and
                Counter(code(r) for r in rows) == {"ddl_shape": 148, "environment_type": 30}, "baseline drift")
        prior_modes(args.binary, path, cases, rows)
    else:
        require(digest([r["tableRegistration"] for r in rows]) == RESULT, "changed placements")
        direct(args.binary, path, cases, rows)
    native = [(schema, native_pair(db, None if args.baseline else r, q, f, schema))
              for (_, q, f, schema), r in zip(reviewed, rows, strict=True)]
    persistence = Counter(r[1] for _, r in native)
    require(digest(native) == NATIVE and persistence == {"p": 149, "t": 23, "u": 6} and
            sum(s is not None for s, _ in native) == 61 and sum(s not in (None, "pg_temp") for s, _ in native) == 59,
            (digest(native), persistence))
    print("PostgreSQL 16.15 standalone placements", len(cases), "upstream pairs, 59 absent schema pairs", persistence)


def controls(args, db, path):
    import psycopg

    inputs = matrix()
    sources = [q for _, q in inputs] + BOUNDARIES + [probes()[GENERATED]["sql"]]
    forms, rows = paired(args.binary, path, EMPTY, sources)
    cases = list(zip(range(len(sources)), sources, forms, strict=True))
    require(digest(list(zip(sources, forms, strict=True))) ==
            "a31395355f8b51328ecd9dbdb2faa616725a8e3ebacbbb4f610f55bfbf635222", "unreviewed control pair")
    # Each placement includes the same-schema requirement for qualified identity sequences.
    pin = ("18a9f081d7db1cc7b9bdc6a8f2add70c2948a8b8bfdc2fa56f1aec8ae73ca369" if args.baseline else
           "65c07550f57eda6039130117793efc248a0ff9690cbdb7e7137d4ec498c49892")
    from check_table_declaration_actions_cli import legacy_control
    from check_isolated_registrations_cli import initial_table_history
    rules = {} if args.baseline else {5: "reference-schema", 15: "heap"}
    boundaries = [initial_table_history(r, state, rules[i]) if i in rules else legacy_control(r, state)
                  for i, (r, state) in enumerate(zip(rows[len(inputs):-1], STATES, strict=True))]
    history = rows[:len(inputs)] + boundaries + rows[-1:]
    require(digest(history) == pin and digest(history[len(inputs):-1]) ==
            "32e615a3e8c833def35b7b4f6bf7ba7dc8e83fba9275f36d66172f52d779adfa", "changed control results")
    direct(args.binary, path, cases, rows)
    for i, (schema, text) in enumerate(inputs):
        native_pair(db, None if args.baseline else rows[i], text, forms[i], schema)
    if args.baseline:
        require(rows[-1]["status"] == "unsupported" and code(rows[-1]) == "ddl_shape", rows[-1])
    else:
        generated(rows[-1])
    native_pair(db, None if args.baseline else rows[-1], sources[-1], forms[-1], None)
    for (index, source, form), expected in zip(cases[len(inputs):-1], STATES, strict=True):
        for text in (source, form):
            require(HEAD.match(text) and ";" not in text.strip().removesuffix(";"), ("unexpected DDL", text))
            try:
                with db.transaction(force_rollback=True):
                    db.execute(text, prepare=True)
                state = "00000"
            except psycopg.Error as exc:
                state = exc.sqlstate
            require(state == expected and db.execute(EMPTY_SCHEMA).fetchone() == (True,), (index, text, state))
    occupied = dict(name="t", columns=[dict(name="x", type="int")])
    for context in [None, {}, dict(tables=[], extra=True), dict(tables=[], rawModeVariables=["x"]),
                    dict(tables=[], tableStorage={}), dict(tables=[], tableNamespace={}),
                    dict(tables=[], searchPath=[]), dict(tables=[occupied]),
                    dict(tables=[dict(occupied, schema="public")]), dict(tables=[dict(occupied, name="other")])]:
        _, reports = paired(args.binary, path, context, [sources[k] for k in (0, 8, 17, 26)])
        require(all(r.get("profile") != PROFILE and "tableRegistration" not in r for r in reports), context)
    print("Checked generated grammar witness", GENERATED, "and 32 placement plus 20 boundary controls")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "catalog.json"
        db.execute("CREATE TEMP TABLE warmup(); DROP TABLE warmup")
        controls(args, db, path)
        replay(args, db, path)


if __name__ == "__main__":
    main()
