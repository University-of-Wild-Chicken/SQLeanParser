#!/usr/bin/env python3
"""Replay named PL/pgSQL row calls with physical descriptors and external observations."""
import argparse
from collections import Counter
import json
import re
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES, invoke
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_row_entry_cli import TARGETS, LAYOUTS, sources
from check_postgresql_grammar_cli import require

FUNCTIONS = {
    576: "tt14f", 1490: "test_table_func_rec", 1502: "test_table_func_row",
    2876: "ret_query2", 3054: "returnqueryf", 185: "getrngfunc9", 237: "rngfunc_mat",
    **{n: "compos" for n in (3086, 3098, 3110, 3119, 3128, 3162, 3178, 3187)},
    **{n: "conflict_test" for n in (3881, 3893, 3906)},
}
OPERATIONS = {"row-literal": "row-construction", "scalar-mismatch": "scalar-mismatch",
              "scan": "table-scan", "conflict": "variable-conflict"}
STREAMS = {185: "select-into", 237: "sequence", 2876: "series-map"}
DATA = {
    "tt14t": [["foo", "bar", "42"], ["", None, "𐌀"]],
    "found_test_tbl": [[2], [None], [-(2**31)], [2]],
    "tabwithcols": [[10, 20, 30, 40], [50, 60, 70, 80]],
    "int8_tbl": [[1, 21], [None, 22], [2**63-1, None], [-2**63, 0]],
    "rngfunc": [[1, 1, "Joe"], [1, 2, "Ed"], [2, 1, "Mary"], [None, 2, "Null"]],
}


def descriptor(name, layout):
    columns = {
        "tt14t": [("f1", "text"), ("f3", "text"), ("f4", "text")],
        "found_test_tbl": [("a", "integer")],
        "record_type": [("t", "text"), ("i", "integer"), ("b", "boolean")],
        "tabwithcols": [(n, "integer") for n in "abcd"],
        "compostype": list(zip(["x", "y"], layout or ())),
        "int8_tbl": [("q1", "bigint"), ("q2", "bigint")],
        "rngfunc": [("rngfuncid", "integer"), ("rngfuncsubid", "integer"), ("rngfuncname", "text")],
        "rngfunc_rescan_t": [("x", "integer"), ("y", "bigint")],
    }[name]
    return dict(name=name, schema="public", exposeUnqualified=True,
                columns=[dict(name=n, type=t) for n, t in columns])


def scenarios(name):
    if name == "compostype":
        for layout in LAYOUTS:
            yield layout, [], None
    elif name == "record_type":
        for n in (None, -9, -8, -7, -1, 0, 4):
            yield None, [n], None
    elif name == "rngfunc_rescan_t":
        for args in ([1, 4], [-2, 2], [0, 0], [3, 2], [None, 4], [3, None], [2**31-2, 2**31-1]):
            yield None, args, None
    elif name == "rngfunc":
        for value in (None, 1, 2, 0):
            yield None, [value], DATA[name]
        yield None, [2], []
    else:
        for rows in (DATA[name], []):
            yield None, [], rows


def install(db, text, desc, rows):
    name = desc["name"]
    fields = ", ".join(c["name"] + " " + c["type"] for c in desc["columns"])
    if rows is None:
        db.execute(f"CREATE TYPE {name} AS ({fields})")
        if name == "rngfunc_rescan_t":
            db.execute("CREATE SEQUENCE rngfunc_rescan_seq2 START WITH 9 INCREMENT BY 3")
        if name == "record_type":
            db.execute("""CREATE FUNCTION fipshash(text) RETURNS text LANGUAGE SQL IMMUTABLE
                          AS $$SELECT CASE WHEN $1 <> '0' THEN 'n=' || $1 END$$""")
    else:
        if name == "tt14t":
            db.execute("CREATE TABLE tt14t(f1 text, f2 text, f3 text, f4 text)")
            db.execute("ALTER TABLE tt14t DROP COLUMN f2")
        else:
            db.execute(f"CREATE TABLE {name} ({fields})")
        for row in rows:
            db.execute(f"INSERT INTO {name} VALUES (" + ",".join(["%s"] * len(row)) + ")", row)
    db.execute(text)


def inputs(db, name, args, desc, rows):
    env = dict(tables=[])
    if rows is None:
        env["plpgsqlCompositeTypes"] = [desc]
    else:
        env["tables"] = [desc]
        seen = [list(r) for r in db.execute(f"SELECT * FROM {name}").fetchall()]
        require(seen == rows, ("unexpected fixture scan", seen, rows))
        env["plpgsqlRowSource"] = dict(scans=[seen] * (2 if name == "tabwithcols" else 1))
    if name == "rngfunc_rescan_t":
        lo, hi = args
        count = 0 if None in args else max(hi - lo + 1, 0)
        env["plpgsqlRowSource"] = dict(sequence="rngfunc_rescan_seq2",
                                       nextval=[9 + 3 * i for i in range(count)])
    if name == "record_type":
        calls = db.execute("""SELECT x::text, fipshash(x::text)
                          FROM generate_series(-8,%s::integer) AS s(x) WHERE x %% 2=0""", args).fetchall()
        env["plpgsqlRowSource"] = dict(function="fipshash", calls=[list(r) for r in calls])
    if args:
        env.update(routineInvocationArguments=args, routineInvocationNulls=[x is None for x in args])
    return env


def native(db, fn, args):
    import psycopg
    query = f"SELECT * FROM {fn}(" + ",".join(["%s::integer"] * len(args)) + ")"
    with db.transaction(force_rollback=True):
        try:
            rows = db.execute(query, args or None).fetchall()
        except psycopg.Error as exc:
            require(exc.sqlstate in ("22001", "22004", "42702", "42804"), (fn, args, exc))
            return dict(sqlstate=exc.sqlstate)
        return dict(sqlstate="00000", rows=[list(r) for r in rows])


def check(text, file, env, mode, expected):
    file.write_text(json.dumps(env))
    flags = ["--schema", str(file)]
    for level in ("contract", "checked"):
        p = invoke(["--assurance", level, *flags], stdin=text)
        doc = json.loads(p.stdout)
        creation = doc.pop("creationAssurance")
        from check_plpgsql_creation_actions_cli import check_registration
        check_registration(EXE, env, text, creation)
        require(EXIT_CODES[doc["status"]] == p.returncode and
                doc["stage"] == "plpgsql-body", (text, doc))
        if mode == "call":
            require(doc["rowInvocation"] == expected and doc["externalConditions"], (text, env, expected, doc))
            state = expected["sqlstate"]
            if state == "00000":
                require(doc["status"] == ("valid" if level == "contract" else "checked"), doc)
            else:
                require(doc["status"] == ("invalid" if level == "contract" else "rejected") and
                        doc["diagnostic"]["code"] == "postgresql." + state, doc)
        elif mode == "open":
            from plpgsql_body_context import symbolic_body
            require("rowInvocation" not in doc and doc["bodyContext"]["site"] == "row", doc)
            prior = symbolic_body(doc)
            fact = prior["staticContract"]
            require(prior["status"] == "unsupported" and all(fact[k] == v for k, v in expected.items())
                    and fact["kind"] == "row-result" and "registration" not in fact
                    and fact["invocation"] == "unresolved", fact)
        else:
            require(doc["status"] == "unsupported" and "rowInvocation" not in doc, (doc, env))
            require(doc["diagnostic"]["code"] == "plpgsql_row_input", (text, env, doc))
        if level == "contract":
            result = {**creation, "bodyAssurance": doc}
    proc = invoke(["--postgres-typed", *flags], stdin=text)
    item, = json.loads(proc.stdout)["statements"]
    require(not proc.returncode and item["static"] == result, (text, env, result, item))
    return result


def exercise(db, file, pairs, verify=check):
    counts = Counter()
    for key, (name, kind, many, _) in TARGETS.items():
        fn = FUNCTIONS[key[1]]
        operation = OPERATIONS.get(kind) or STREAMS[key[1]]
        header = dict(type=name, operation=operation)
        observations = []
        for text in pairs[key]:
            results = [verify(text, file, dict(tables=[]), "open", dict(header, returnsSet=many))]
            for layout, args, rows in scenarios(name):
                desc = descriptor(name, layout)
                with db.transaction(force_rollback=True):
                    install(db, text, desc, rows)
                    env = inputs(db, name, args, desc, rows)
                    obs = native(db, fn, args)
                    if name == "rngfunc_rescan_t":
                        values = env["plpgsqlRowSource"]["nextval"]
                        require(db.execute("SELECT last_value, is_called FROM rngfunc_rescan_seq2").fetchone()
                                == (values[-1] if values else 9, bool(values)), (values, obs))
                    expected = dict(header, columns=[c["name"] for c in desc["columns"]], **obs)
                    results.append((obs, verify(text, file, env, "call", expected)))
                    counts[obs["sqlstate"]] += 1
            for invalid in ({}, dict(scans=[[[False]]]), dict(scans=[], extra=True),
                            dict(sequence="wrong", nextval=[1]), dict(function="wrong", calls=[])):
                results.append(verify(text, file, dict(env, plpgsqlRowSource=invalid), "guard", header))
                counts["guard"] += 1
            observations.append(results)
        require(observations[0] == observations[1], key)
        if key[1] in (185, 2876):
            for text in pairs[key]:
                strict, n = re.subn(r"(?i)\blanguage plpgsql\b", "LANGUAGE plpgsql STRICT", text)
                require(n == 1, text)
                desc = descriptor(name, None)
                with db.transaction(force_rollback=True):
                    rows = DATA.get(name)
                    install(db, strict, desc, rows)
                    env = inputs(db, name, [None], desc, rows)
                    del env["plpgsqlRowSource"]
                    obs = native(db, fn, [None])
                    require(obs == dict(sqlstate="00000", rows=[] if many else [[None] * len(desc["columns"])]), obs)
                    verify(strict, file, env, "call", dict(header, columns=[c["name"] for c in desc["columns"]], **obs))
                    counts["strict"] += 1
        if key[1] in (3086, 3128):
            for text in pairs[key]:
                for label in ("é𐌀aç", "é𐌀a   "):
                    variant = text.replace("hello", label)
                    require(variant != text, text)
                    desc = descriptor(name, ("bigint", "varchar(3)"))
                    with db.transaction(force_rollback=True):
                        install(db, variant, desc, None)
                        obs = native(db, fn, [])
                        want = (dict(sqlstate="22001") if key[1] == 3086 and label.endswith("ç") else
                                dict(sqlstate="00000", rows=[[1, "é𐌀a"]]))
                        require(obs == want, (variant, obs))
                        env = inputs(db, name, [], desc, None)
                        verify(variant, file, env, "call", dict(header, columns=["x", "y"], **obs))
                        counts["width"] += 1
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    pairs = sources(EXE)
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        counts = exercise(db, Path(tmp) / "schema.json", pairs)
    require(counts == {"guard": 180, "00000": 92, "42804": 90, "22001": 4, "42702": 4, "22004": 4,
                       "strict": 4, "width": 8}, counts)
    print("Named PL/pgSQL row results", dict(counts))


if __name__ == "__main__":
    main()
