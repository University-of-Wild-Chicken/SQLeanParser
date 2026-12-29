#!/usr/bin/env python3
"""Replay the SQL aggregate matrix from polymorphism.sql on PostgreSQL 16.15."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_obligations_cli import BASE, typed
from check_polymorphic_search_path_cli import reports, statements
from check_polymorphic_source_calls import digest, encoded, population
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import REVIEWED, definition

INPUTS = "b5303b8dde3fd2f546b94c106e11c9dd5020b77577629667f811c068fd8fa238"
OUTPUTS = "1b97c6ac5505de5b69f5d0cfaa87c2afb09cab24b7aa5ad0165f8d2739fd3834"
TYPES = {23: "integer", 25: "text", 1007: "integer[]"}
COLUMNS = [("f1", "integer"), ("f2", "integer[]"), ("f3", "text")]


def forms(binary, sql):
    src = typed(binary, sql)
    canon = typed(binary, src["canonical"])
    require(src["ast"] == canon["ast"] and src["canonical"] == canon["canonical"], sql)
    return sql, src["canonical"]


def corpus(binary):
    rows = population(json.loads(BASE.read_bytes()), "sql")
    require(len(rows) == 90 and digest(encoded([[r["sqlSha256"], r["canonicalSha256"]]
            for r in rows])) == REVIEWED, "changed definition population")
    source = rows[44]["source"]
    lines = [(i, s) for i, s in statements(source) if 216 <= i <= 552]
    helpers = {i: forms(binary, s) for i, s in lines if i <= 244}
    targets = {}
    for ix in range(44, 50):
        row = rows[ix]
        line = row["line"]
        src, canon = helpers[line]
        require(row["source"] == source and definition(row) == src and
                digest(canon.encode()) == row["canonicalSha256"], (ix, line))
        targets[canon.split('"')[1]] = line
    ddl = {i: forms(binary, s) for i, s in lines if 261 <= i <= 514}
    setup = [s for i, s in lines if 518 <= i <= 526]
    queries = {i: forms(binary, s) for i, s in lines if 529 <= i <= 552}
    require(len(lines) == 103 and len(targets) == 6 and len(ddl) == 61 and
            len(helpers) == len(setup) == 9 and len(queries) == 24, source)
    return helpers, targets, ddl, setup, queries


def declare(db, sql):
    import psycopg
    try:
        with db.transaction():
            db.execute(sql)
    except psycopg.Error as exc:
        msg = exc.diag.message_primary
        if exc.sqlstate == "42P13":
            require(msg == "cannot determine transition data type", (sql, msg))
            return exc.sqlstate, "state", None
        require(exc.sqlstate == "42883" and msg.startswith("function "), (sql, msg))
        # Inspect the missing support name, independently of the AST.
        stage = "final" if msg.startswith("function ffnp(") else "transition"
        return exc.sqlstate, stage, msg
    return "00000", "created", None


def catalog(db):
    items = db.execute("""
        SELECT p.oid, p.proname, ARRAY(SELECT format_type(x,NULL) FROM unnest(p.proargtypes) x),
               format_type(a.aggtranstype,NULL), format_type(p.prorettype,NULL), a.agginitval,
               t.proname, f.proname
          FROM pg_aggregate a JOIN pg_proc p ON p.oid=a.aggfnoid
          JOIN pg_proc t ON t.oid=a.aggtransfn LEFT JOIN pg_proc f ON f.oid=a.aggfinalfn
         WHERE p.pronamespace='public'::regnamespace AND a.aggkind='n'
    """).fetchall()
    result = {}
    for oid, name, args, state, output, init, step, last in items:
        require(state == output and name not in result, (name, state, output))
        result[name] = (oid, dict(aggregate=name, arguments=args, state=state, initial=init,
                                  transition=step, final=last, phase="created"))
    return result


def execute(db, sql, installed):
    # PostgreSQL records the resolved aggregate and actual type OIDs in
    # the stored query tree. Do not infer them from a fixture type vector.
    db.execute("CREATE TEMP VIEW observed AS " + sql)
    tree, = db.execute("""SELECT ev_action::text FROM pg_rewrite
                           WHERE ev_class='observed'::regclass AND rulename='_RETURN'""").fetchone()
    db.execute("DROP VIEW observed")
    ref, = re.findall(r"\{AGGREF :aggfnoid (\d+) :aggtype (\d+) [^{}]+? :aggargtypes (.*?) :aggdirectargs", tree)
    oid, result, types = ref
    state = TYPES[int(result)]
    params = [TYPES[int(n)] for n in re.findall(r"\d+", types)]
    plan, = [v for k, v in installed.values() if k == int(oid)]
    cur = db.execute(sql)
    cols = [(x.name, TYPES[x.type_code]) for x in cur.description]
    require(cols[-1] == (plan["aggregate"], state), sql)
    # Both selected signatures are state preserving in this matrix.
    invocation = dict(plan, phase="invocation", bodies=dict(result=state, transition=[state] + params,
                      final=[state] if plan["final"] else None))
    return invocation, cols, cur.fetchall()


def replay(db, source, index):
    helpers, _, ddl, setup, queries = source
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL search_path = public")
        for pair in helpers.values():
            db.execute(pair[index])
        outcomes = {i: declare(db, pair[index]) for i, pair in ddl.items()}
        installed = catalog(db)
        declarations = {}
        for i, (code, stage, detail) in outcomes.items():
            name = ddl[i][1].split('"')[1]
            require((code == "00000") == (name in installed), i)
            declarations[i] = (code, stage, detail, installed[name][1] if name in installed else None)
        for sql in setup:
            db.execute(sql)
        columns = db.execute("""SELECT attname,format_type(atttypid,NULL) FROM pg_attribute
                                 WHERE attrelid='t'::regclass AND attnum>0 ORDER BY attnum""").fetchall()
        require(columns == COLUMNS, columns)
        calls = {i: execute(db, pair[index], installed) for i, pair in queries.items()}
        require({r[0]["aggregate"] for r in calls.values()} == set(installed), "unexercised aggregate")
        return declarations, calls


def context(helpers):
    installed = [f.replace('FUNCTION "', 'FUNCTION public."', 1) for _, f in helpers.values()]
    return dict(tables=[], routineRegistry=dict(searchPath=["public"], definitions=installed))


def call_context(helpers, ddl):
    env = context(helpers)
    env["tables"] = [dict(name="t", columns=[dict(name=k, type=t, nullable=True) for k, t in COLUMNS])]
    env["aggregateDefinition"] = ddl
    return env


def compare(args, path, sql, env, kind, key, expected, code="00000", stage="created", columns=None):
    docs = reports(args, (sql,), path, env)
    if args.baseline:
        prior = {"definition": "callable_definition.coverage", "body": "routine_polymorphic_invocation",
                 "query": "group_by" if key != 552 else "function_signature"}[kind]
        expected_prior = [("unsupported", prior)] * 2
        if kind == "query":
            expected_prior[1] = ("rejected", "expanded.rejected")
        require([(d["status"], d["diagnostic"]["code"]) for d in docs] == expected_prior and
                all("sqlAggregate" not in d for d in docs), (kind, key, docs))
    else:
        states = ["valid", "checked"] if code == "00000" else ["invalid", "rejected"]
        require([d["status"] for d in docs] == states and
                all(d["externalConditions"] and d["sqlAggregate"] == docs[0]["sqlAggregate"] for d in docs),
                (kind, key, docs))
        proof = docs[0]["sqlAggregate"]
        if expected is not None:
            require(proof == expected and all("diagnostic" not in d for d in docs), (key, proof, expected))
        else:
            require(proof["phase"] == stage and "bodies" not in proof and
                    all(d["diagnostic"]["code"] == "postgresql." + code for d in docs), (key, docs))
        if columns:
            for d in docs:
                require([(c["name"], c["type"].replace("int32", "integer")) for c in d["outputColumns"]] ==
                        columns and all(c["nullable"] for c in d["outputColumns"]), (key, columns, d))
    return docs[0].get("sqlAggregate")


def check(args, path, source, observed):
    helpers, targets, ddl, _, queries = source
    declarations, calls = observed
    env = context(helpers)
    by_name = {}
    for i, (code, phase, _, entry) in declarations.items():
        pair = ddl[i]
        docs = [compare(args, path, form, env, "definition", i, entry, code, phase) for form in pair]
        require(docs[0] == docs[1], i)
        if entry:
            by_name[entry["aggregate"]] = pair
    sites = []
    for i, (report, columns, _) in calls.items():
        pair = by_name[report["aggregate"]]
        for j, query in enumerate(queries[i]):
            ctx = call_context(helpers, pair[j])
            compare(args, path, query, ctx, "query", i, report, columns=columns)
            for role in ("transition", "final"):
                name = report[role]
                if name not in targets:
                    continue
                line = targets[name]
                compare(args, path, helpers[line][j], dict(ctx, routineNamedCall=query),
                        "body", (line, i, role), report)
                if not j:
                    sites.append((line, i, role))
    require({x[0] for x in sites} == set(targets.values()), sites)
    return sites


def controls(args, db, path, source):
    helpers, _, ddl, setup, queries = source
    # All of these variations must stay outside the certificate.
    create = context(helpers)
    registry = create["routineRegistry"]
    installed = registry["definitions"]
    variants = [dict(registry, definitions=installed + installed),
                dict(registry, definitions=installed[:2]), dict(registry, searchPath=["private"])]
    count = 0

    def outside(forms, env):
        nonlocal count
        docs = reports(args, forms, path, env)
        require(all(d["status"] == "unsupported" and "sqlAggregate" not in d for d in docs), (forms, docs))
        count += 1

    for variant in variants:
        outside(ddl[379], dict(create, routineRegistry=variant))
    for tail in ("SSPACE = 128", "FINALFUNC_MODIFY = READ_ONLY", "INITCOND = '{}'"):
        outside(tuple(f.rstrip(";")[:-1] + ", " + tail + ")" for f in ddl[379]), create)

    ctx = dict(call_context(helpers, ddl[379][0]), routineNamedCall=queries[539][0])
    for variant in variants:
        outside(helpers[223], dict(ctx, routineRegistry=variant))
    for variant in (dict(ctx, tables=[]), dict(ctx, aggregateDefinition=ddl[381][0]),
                    dict(ctx, aggregateDefinition=ddl[510][0]), dict(ctx, routineInvocationTypes=[]),
                    dict(ctx, routineNamedCall=queries[539][0].replace("f1", "f3")),
                    dict(ctx, routineNamedCall=queries[539][0].replace("order by f3", "order by f1"))):
        outside(helpers[223], variant)
    outside(helpers[216], ctx)
    changed = deepcopy(ctx)
    changed["tables"][0]["columns"][0]["type"] = "bigint"
    outside(helpers[223], changed)

    # A polymorphic body can pass both CREATEs and still fail when first
    # invoked. A declaration-time signature match must never certify this.
    import psycopg
    bad = forms(args.binary, helpers[223][0].replace("select $1 || $2", "select $2"))
    require(bad[0] != helpers[223][0], bad)
    for j, form in enumerate(bad):
        with db.transaction(force_rollback=True):
            db.execute(form)
            db.execute(helpers[241][j])
            db.execute(ddl[379][j])
            for s in setup:
                db.execute(s)
            try:
                db.execute(queries[539][j])
            except psycopg.Error as exc:
                require(exc.sqlstate == "42P13" and "return type mismatch" in exc.diag.message_primary, exc)
            else:
                raise AssertionError("unusable transition was executed")
    broken = call_context({**helpers, 223: bad}, ddl[379][0])
    outside(bad, dict(broken, routineNamedCall=queries[539][0]))
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True, type=Path)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    source = corpus(args.binary)
    inputs = digest(encoded(source))
    require(inputs == INPUTS, inputs)
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp, ThreadPoolExecutor(4) as pool:
        first = replay(db, source, 0)
        require(encoded(first) == encoded(replay(db, source, 1)), "native canonical mismatch")
        args.pool = pool
        path = Path(tmp) / "schema.json"
        guards = controls(args, db, path, source)
        sites = check(args, path, source, first)
    counts = dict(sorted(Counter(x[1] for x in first[0].values()).items()))
    outputs = digest(encoded([first, sites]))
    print("Polymorphic aggregate calls", counts, "queries", len(first[1]), "sites", len(sites),
          "declarations", sorted(Counter(x[0] for x in sites).items()), "guards", guards, inputs, outputs)
    require(outputs == OUTPUTS and guards == 18, outputs)


if __name__ == "__main__":
    main()
