#!/usr/bin/env python3
"""Replay prepared aggregate definitions, parameter OIDs and plan lifetimes on PostgreSQL 16.15."""
import argparse
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_inferred_prepare_cli import EMPTY, OID, catalog, direct, error, fields
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_maintenance_production_pairs_cli import observe
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import INPUT, INPUT_SHA
from check_vendored_postgresql_cli import vendored_sources


def definitions():
    paths = {name: path for name, path, _ in vendored_sources()}

    def statement(file, start, count=1):
        lines = paths[f"src/test/regress/sql/{file}.sql"].read_text().splitlines()
        return "\n".join(lines[start-1:start-1+count])

    join = statement("join", 916, 4)
    simple = statement("select_parallel", 102)
    grouped = statement("write_parallel", 38)
    return dict(
        foo=join, tenk1_count=simple, prep_stmt=grouped,
        joined=join.replace("foo", "joined").replace("left join", "join"),
        swapped=join.replace("foo", "swapped").replace("left join", "right join"),
        combined="""PREPARE combined(integer) AS SELECT sum(a.unique1) AS s, count(*) AS n
            FROM tenk1 a WHERE a.hundred > $1;""",
        wrong_type=join.replace("foo(bool)", "wrong_type(integer)"),
        missing=simple.replace("tenk1_count", "missing").replace("$1", "$2"),
        wrong_key=grouped.replace("prep_stmt", "wrong_key").replace("group by length(stringu1)", "group by length(stringu2)"),
        extra_slot=grouped.replace("prep_stmt", "extra_slot").replace("group by", "where unique1 > $1 group by"),
        plain="PREPARE plain(integer) AS SELECT hundred FROM tenk1 WHERE unique1=$1;")


CASES = {
    "foo": ([16], ["true", "false", "NULL"], [("count", 20, False)]),
    "tenk1_count": ([23], ["5", "15", "35"], [("count", 20, False)]),
    "prep_stmt": ([], [None], [("length", 23, True)]),
    "joined": ([16], ["true", "false"], [("count", 20, False)]),
    "swapped": ([16], ["true", "false"], [("count", 20, False)]),
    "combined": ([23], ["15", "50"], [("s", 20, True), ("n", 20, False)]),
    "plain": ([23], ["1"], [("hundred", 23, True)]),
}
CONTROLS = {"wrong_type": "42804", "missing": "00000", "wrong_key": "42803", "extra_slot": "00000"}
# Declared types keep their written typenames in the replayable SQL.
# The upstream alias bool renders as "bool" and resolves to pg_catalog.bool.
DECLARED = OID | {16: '"bool"'}
TYPES = {20: "bigint", 23: "int32"}
FORMS = "5f29178ad6269b51fc4ef5549099b9df5edbfde5384bbbec1e767daaad68b898"
PRIOR = "4f790490be31f9211ba40cdba7a4c66eb1dd277358a645cfbdc1b202f1107d90"
RETAINED = "a34b5701d4b48e0684aec6e66fac48864ffb320b867f4e2aed6c709f2d873517"
NATIVE = "05bec9f71770d5fe3534aeda91901528b0123baab661172229ba18bbffa510e9"


def commands():
    for name, sql in definitions().items():
        yield (name, "register"), sql
        yield (name, "drop"), f"DEALLOCATE {name};"
        if name in CASES:
            for arg in CASES[name][1]:
                suffix = "" if arg is None else f"({arg})"
                yield (name, arg), f"EXECUTE {name}{suffix};"


def snapshots(binary, root):
    schema = json.loads(INPUT.read_bytes())["schema"]
    profiles = {}
    commands_by_key = dict(commands())
    pairs, forms = {}, []
    for mode in ("tables", "closed"):
        env = dict(schema)
        if mode == "closed":
            env["routineRegistry"] = dict(searchPath=["public"], definitions=[])
        path = root / f"{mode}.json"
        path.write_text(json.dumps(env))
        rows = typed(binary, path, list(commands_by_key.values()))
        again = typed(binary, path, [r["canonical"] for r in rows])
        static = {}
        batch = []
        for (key, sql), row, back in zip(commands_by_key.items(), rows, again, strict=True):
            require(row["ast"] == back["ast"] and row["canonical"] == back["canonical"], ("roundtrip", key))
            pairs[key] = [sql, row["canonical"]]
            batch.append([key, pairs[key], row["ast"]])
            if key[1] == "register":
                static[key[0]] = [row["static"], back["static"]]
        if forms:
            require(forms == batch, "schema-dependent syntax")
        forms = batch
        profiles[mode] = (path, static)
    return profiles, pairs, fingerprint(forms)


def pin(profiles, controls=False):
    return fingerprint([[mode, name, docs] for mode, (_, rows) in profiles.items()
                        for name, docs in rows.items() if not controls or name in CONTROLS or name == "plain"])


def native(db, pairs, name, i):
    from psycopg import pq
    sql = pairs[name, "register"][i]
    state, _ = observe(db, sql)
    require(state == CONTROLS.get(name, "00000"), (sql, state))
    row = catalog(db, name)
    if state != "00000":
        require(row is None, name)
        return dict(sqlstate=state)
    desc = db.pgconn.describe_prepared(name.encode())
    require(desc.status == pq.ExecStatus.COMMAND_OK and row[0] == sql and row[3], (sql, row))
    cols = fields(desc)
    require(row[1] == [desc.param_type(j) for j in range(desc.nparams)]
            and row[2] == [f[1] for f in cols], (sql, row, cols))
    outputs = []
    if name in CASES:
        params, args, expected = CASES[name]
        require(row[1] == params and cols == [[n, oid, -1] for n, oid, _ in expected], (name, row, cols))
        require(observe(db, sql) == ("42P05", []), ("duplicate statement", name))
        for arg in args:
            cur = db.execute(pairs[name, arg][i], prepare=False)
            require(fields(cur.pgresult) == cols, name)
            outputs.append(sorted([list(r) for r in cur.fetchall()], key=repr))
        require(catalog(db, name) == row, ("changed plan", name))
    require(observe(db, pairs[name, "drop"][i]) == ("00000", []) and catalog(db, name) is None, name)
    if name in CASES:
        require(observe(db, pairs[name, args[0]][i]) == ("26000", []), name)
    return dict(sqlstate=state, parameters=row[1], output=cols, results=outputs)


def reference(bins, pairs):
    results = {}
    with local_cluster(bins) as db:
        for t in json.loads(INPUT.read_bytes())["schema"]["tables"]:
            cols = ", ".join(c["name"] + " " + c["type"] for c in t["columns"])
            db.execute(f"CREATE TABLE {t['name']} ({cols})")
        db.execute("""INSERT INTO tenk1(unique1,unique2,hundred,thousand,stringu1) VALUES
            (1,2,10,2,'aa'),(2,1,20,1,'xxx'),(2,1,30,1,'zzz'),(NULL,4,40,2,NULL)""")
        for name in definitions():
            left, right = [native(db, pairs, name, i) for i in range(2)]
            require(left == right, ("native round trip", name, left, right))
            results[name] = left
        require(db.execute("SELECT count(*) FROM pg_prepared_statements").fetchone() == (0,), "leaked plan")
    return results


# Each overload beats the stock candidate on exact argument type. Reusing
# a previously saved stock result descriptor here would be incorrect.
SHADOWS = {
    "prep_stmt": "CREATE FUNCTION public.length(name) RETURNS text LANGUAGE sql AS $$SELECT $1::text$$",
    "tenk1_count": "CREATE FUNCTION public.count(integer) RETURNS text LANGUAGE sql AS $$SELECT $1::text$$",
}


def check_overloads(bins, binary, root, pairs, states, counts):
    shadowed = {}
    schema = json.loads(INPUT.read_bytes())["schema"]
    path = root / "overload.json"
    saved = root / "previous.json"
    with local_cluster(bins) as db:
        t, = [t for t in schema["tables"] if t["name"] == "tenk1"]
        db.execute("CREATE TABLE tenk1 (" + ", ".join(c["name"] + " " + c["type"] for c in t["columns"]) + ")")
        for name, definition in SHADOWS.items():
            path.write_text(json.dumps(dict(schema, routineRegistry=dict(searchPath=["public"],
                                                                         definitions=[definition]))))
            db.execute(definition)
            for i in range(2):
                sql = pairs[name, "register"][i]
                drop = pairs[name, "drop"][i]
                call = pairs[name, CASES[name][1][0]][i]
                db.execute(sql, prepare=False)
                row = catalog(db, name)
                require(row[2] == [25] and fields(db.pgconn.describe_prepared(name.encode()))[0][1] == 25, row)
                db.execute(drop, prepare=False)
                shadowed[name] = row[2]
                saved.write_text(json.dumps(states[name, i]))
                for text, state in ((sql, None), (call, saved), (drop, saved)):
                    held = direct(binary, path, text, counts, state)
                    require(held["status"] == "unsupported" and held["diagnostic"]["code"] in
                            ("group_by", "aggregate"), ("user overload", name, text, held))
    return shadowed


def replay(binary, root, profiles, pairs, counts):
    saved = root / "plans.json"
    states = {}
    for mode, (path, rows) in profiles.items():
        for name, docs in rows.items():
            for i, static in enumerate(docs):
                sql = pairs[name, "register"][i]
                saved.write_text(json.dumps(EMPTY))
                emitted = deepcopy(static)
                if name not in CONTROLS:
                    entry, = emitted["outputPreparedState"]["statements"]
                    require(entry["sql"] == sql.removesuffix(";"), (name, entry))
                    entry["sql"] = sql
                else:
                    require(static["status"] == "unsupported", (name, static))
                for state in (None, saved):
                    require(direct(binary, path, sql, counts, state) == emitted, (mode, name, state))
                if name in CONTROLS:
                    continue
                params, args, output = CASES[name]
                columns = [dict(name=n, type=TYPES[oid], nullable=null) for n, oid, null in output]
                collations = [None] * len(columns)
                expected = dict(statements=[dict(sql=sql, parameterTypes=[DECLARED[t] for t in params],
                                                 outputColumns=columns, outputCollations=collations)])
                require(emitted["status"] == "valid" and emitted["outputPreparedState"] == expected and
                        emitted["outputColumns"] == emitted["outputCollations"] == [], (name, emitted))
                if name != "plain":
                    require(any("stock PostgreSQL" in s for s in emitted["externalConditions"]), emitted)
                plan = (emitted if mode == "tables" else static)["outputPreparedState"]
                states[name, i] = plan
                saved.write_text(json.dumps(plan))
                error(direct(binary, path, sql, counts, saved), "prepared_duplicate")
                for arg in args:
                    call = pairs[name, arg][i]
                    result = direct(binary, path, call, counts, saved)
                    require(result["status"] == "valid" and result["outputPreparedState"] == plan and
                            result["outputColumns"] == columns and result["outputCollations"] == collations,
                            ("descriptor", call, result))
                drop = pairs[name, "drop"][i]
                removed = direct(binary, path, drop, counts, saved)
                require(removed["status"] == "valid" and removed["outputPreparedState"] == EMPTY, drop)
                saved.write_text(json.dumps(EMPTY))
                error(direct(binary, path, call, counts, saved), "prepared_missing")
                wrong = deepcopy(plan)
                wrong["statements"][0]["outputColumns"][0]["nullable"] = not columns[0]["nullable"]
                saved.write_text(json.dumps(wrong))
                error(direct(binary, path, drop, counts, saved), "prepared_registry")
    return states


def run(args, root):
    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    require(digest(INPUT) == INPUT_SHA, "different supplied catalog")
    if args.prior_binary:
        before, _, shape = snapshots(args.prior_binary, root)
        require(shape == FORMS and pin(before) == PRIOR and pin(before, True) == RETAINED, "prior drift")
        for _, rows in before.values():
            for name in CASES:
                if name != "plain":
                    require(all(d["status"] == "unsupported" for d in rows[name]), name)
    profiles, pairs, shape = snapshots(args.binary, root)
    require(shape == FORMS and pin(profiles, True) == RETAINED, "syntax or unchanged controls drift")
    results = reference(args.local_bin, pairs)
    require(fingerprint(results) == NATIVE, ("changed native results", results))
    counts = Counter()
    states = replay(args.binary, root, profiles, pairs, counts)
    shadowed = check_overloads(args.local_bin, args.binary, root, pairs, states, counts)
    require(binary == digest(args.binary) and pg == digest(args.local_bin / "postgres"), "changed executable")
    return dict(serverVersion=160015, postgresCommit=COMMIT, postgresSha256=pg, binarySha256=binary,
                driverSha256=digest(Path(__file__)), inventorySha256=INPUT_SHA, formsSha256=FORMS,
                priorStaticSha256=PRIOR, retainedSha256=RETAINED, staticSha256=pin(profiles),
                nativeSha256=NATIVE, observations=results, userOverloadResultTypes=shadowed,
                regressionIndices=[155, 453, 571], directAssuranceChecks=counts, typedChecks=4*len(pairs),
                resolved=[n for n in CASES if n != "plain"], deferred=list(CONTROLS))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(args, Path(tmp))
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("Prepared aggregates", report["regressionIndices"], report["directAssuranceChecks"])


if __name__ == "__main__":
    main()
