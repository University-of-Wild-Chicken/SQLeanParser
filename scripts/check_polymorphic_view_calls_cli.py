#!/usr/bin/env python3
"""Match CREATE VIEW targets and stored SQL call arguments against PostgreSQL 16.15."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_obligations_cli import BASE, typed
from check_polymorphic_search_path_cli import pending, reports, statements
from check_polymorphic_source_calls import digest, encoded, population
from check_polymorphic_table_calls_cli import COLUMNS, metadata, setup
from check_polymorphic_targets_cli import format_name
from check_postgresql_cli import sql_identifier
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import REVIEWED, definition

INPUTS = "2852feb20553e542320f91072a7afc5d955c38e8946973d39b60cf2f27c87bfb"
OUTPUTS = "e54a0d41123f358d7f4fa576be34e50ff193521632b75990bcc38bf9cdd690c6"


def plans(i, row, name):
    if i == 57:
        yield 988, dict(statements(row["source"]))[988]
        for field in COLUMNS:
            a = "t." + field
            other = "t.k" if field not in ("k", "val") else "t.txt"
            for args in (
                    f"a => {a}", f"{a}, flag := t.k > 0", f"b => {a}, a => {a}",
                    f"{a}, b := {a}, flag := false", f"flag => true, b => {a}, a => {a}",
                    f"{a}, flag := t.k < t.val, b := {a}", f"{a}, {other}", f"{a},x => t.k",
                    f"{a}, a => {a}", f"flag := true, b := {a}",
                    f"a := {a}, {a}", f"a => {a}, a := {a}"):
                yield 0, f"CREATE VIEW probe AS SELECT k, {name}({args}) AS v FROM inputs t ORDER BY v, 1"
        for text in (
                "SELECT dfunc(k), dfunc(b)", "SELECT k, dfunc(k) AS k",
                "SELECT k, dfunc(k) AS k ORDER BY 1", "SELECT k, dfunc(k) AS k ORDER BY 0",
                "SELECT k, dfunc(k), dfunc(k, txt)", "SELECT dfunc(k), dfunc(a=>k,a=>k)",
                "SELECT dfunc(k,txt), dfunc(a=>k,a=>k)", "SELECT dfunc(a=>k,a=>k), dfunc(k,txt)",
                "SELECT dfunc(k) AS v ORDER BY 2", "SELECT dfunc(k) AS v ORDER BY 0"):
            a, _, b = text.partition(" ORDER BY ")
            yield 0, "CREATE VIEW probe AS " + a + " FROM inputs" + (" ORDER BY " + b if b else "")
        for aliases in ("(x)", "(x,y)", "(x,y,z)", "(x,x)", "(x,x,x)"):
            yield 0, f"CREATE VIEW probe{aliases} AS SELECT dfunc(k), dfunc(b) FROM inputs"
            yield 0, f"CREATE VIEW probe{aliases} AS SELECT k, dfunc(k) AS v FROM inputs ORDER BY v"
        return
    terms = {
        6: list(COLUMNS), 27: ["k", "x=>b", "n"], 28: ["k", "x:=val", "b", "n"],
        29: ["nums", "x=>letters", "vals", "k"], 30: ["nums", "letters", "x:=vals", "txt"],
        31: ["span", "x=>span", "k"], 32: ["k,val", "n,n", "y=>b,x=>b", "word,word", "k,txt"],
        33: ["span,k,val", "z:=k,x:=span,y:=k"], 34: ["spans,k,val", "y=>val,z=>k,x=>spans"],
        35: ["span,nums", "y:=nums,x:=span"], 36: ["spans,nums", "y:=nums,x:=spans"],
        50: ["flag,k,val", "k>0,val,k", "b>0,b,b+1", "flag,txt,txt", "flag,word,word",
             "flag,k,txt", "flag,word,val", "k,k,val", "flag,nums,nums"],
        56: ["k", "b", "txt", "n"], 58: ["k,val", "txt,txt", "b,b", "k,txt"],
        59: ["k,val", "n,n", "b,b", "txt,txt"], 60: ["k,nums", "txt,letters", "n,vals"],
        61: ["k,span"], 62: ["span,span"], 63: ["k,spans"], 64: ["spans,spans"],
        65: ["k,val", "txt,txt", "nums,nums"],
        66: ["k,nums,n,n", "txt,letters,k,k", "d=>b,c=>b,b=>nums,a=>k", "txt,nums,k,k"],
    }
    for args in terms[i]:
        yield 0, f"CREATE VIEW probe AS SELECT k,{name}({args}) AS v FROM inputs ORDER BY 2"
        yield 0, (f"CREATE VIEW public.probe(a,b,c) AS SELECT public.{name}({args}),val,"
                  f"{name}({args}) FROM public.inputs ORDER BY 2")


def cases(binary):
    rows = population(json.loads(BASE.read_bytes()), "sql")
    require(len(rows) == 90 and digest(encoded([[r["sqlSha256"], r["canonicalSha256"]]
            for r in rows])) == REVIEWED, "changed definition population")
    for i in (57, 6, *range(27, 37), 50, 56, *range(58, 67)):
        row = rows[i]
        src = definition(row)
        item = typed(binary, src)
        canon = item["canonical"]
        require(digest(canon.encode()) == row["canonicalSha256"] and
                typed(binary, canon)["ast"] == item["ast"], src)
        name = item["static"]["outputRoutine"]["name"]
        ident = sql_identifier(name)
        installed = canon.replace(ident, "public." + ident, 1)
        for line, sql in plans(i, row, name):
            yield i, line, (src, canon), installed, name, sql


def arguments(text):
    """Read the direct children of FuncExpr.args in a PG16 rule tree.
    These reviewed argument trees use only identifiers, operators and
    numeric and Boolean constants. Ignore nested operator operands.
    """
    level = 0
    for i, c in enumerate(text):
        if c == ")" and not level:
            return
        if c == "{":
            if not level:
                start = i
            level += 1
        if c == "}":
            level -= 1
            if not level:
                yield text[start:i + 1]
    raise AssertionError("unterminated argument list")


def stored(db, view, proc):
    tree, = db.execute("SELECT ev_action::text FROM pg_rewrite WHERE ev_class = %s::regclass "
                       "AND rulename = '_RETURN'", (view,)).fetchone()
    cols = db.execute("""
        SELECT a.attname, format_type(a.atttypid,a.atttypmod), NOT a.attnotnull, c.collname
          FROM pg_attribute a LEFT JOIN pg_collation c ON c.oid=a.attcollation
         WHERE a.attrelid=%s::regclass AND a.attnum>0 ORDER BY a.attnum""", (view,)).fetchall()
    sort = {}
    calls = []
    types = {}

    def type_name(oid):
        if oid not in types:
            types[oid] = db.execute("SELECT format_type(%s::oid,NULL)", (int(oid),)).fetchone()[0]
        return types[oid]

    for term in tree.split("{TARGETENTRY :expr ")[1:]:
        target = int(re.search(r":resno (\d+)", term)[1])
        sort[re.search(r":ressortgroupref (\d+)", term)[1]] = target
        if not term.startswith("{FUNCEXPR :funcid " + str(proc) + " "):
            continue
        positions, actual = [], []
        for index, arg in enumerate(arguments(term.split(":args (", 1)[1])):
            named = re.search(r":argnumber (\d+)", arg)
            positions.append(int(named[1]) + 1 if named else index + 1)
            actual.append(type_name(re.search(r":(?:var|const|opresult)type (\d+)", arg)[1]))
        calls.append((target, positions, actual))
    require(calls, (view, proc, tree))
    keys = [sort[k] for k in re.findall(r"SORTGROUPCLAUSE :tleSortGroupRef (\d+)", tree)]
    return cols, keys, calls


def native(db, form, sql, name, view):
    import psycopg
    with db.transaction(force_rollback=True):
        db.execute(form)
        proc, = db.execute("SELECT oid FROM pg_proc WHERE proname=%s AND pronamespace='public'::regnamespace",
                           (name,)).fetchone()
        try:
            result = db.execute(sql)
        except psycopg.Error as err:
            return err.sqlstate, None
        require(result.statusmessage == "CREATE VIEW", sql)
        return "00000", stored(db, view, proc)


def compare(args, db, path, case, seen):
    i, line, forms, installed, name, sql = case
    view = "dfview" if line else "probe"
    ctx = metadata(db, sql, installed)
    first, second = [native(db, f, sql, name, view) for f in forms]
    require(first == second, (sql, first, second))
    code, output = first
    docs = reports(args, forms, path, ctx)
    doc = docs[0]
    key = (i, sql, first, str(doc)[:1600])
    if args.baseline:
        pending(docs, key)
        require(all("polymorphicView" not in d for d in docs), key)
    else:
        success = code == "00000"
        status = ["valid", "checked"] if success else ["invalid", "rejected"]
        require([d["status"] for d in docs] == status * 2 and all(
            d["externalConditions"] and d["polymorphicView"] == doc["polymorphicView"] and
            d.get("diagnostic") == doc.get("diagnostic") for d in docs), key)
        report = doc["polymorphicView"]
        require(report["function"] == name and report["schema"] == "public" and report["view"] == view
                and report["table"] == ("int8_tbl" if line else "inputs"), key)
        if success:
            cols, keys, calls = output
            require(report["stage"] == "created" and report["sortPositions"] == keys
                    and [(c["name"], format_name(c["type"]), c["nullable"], c["collation"])
                         for c in report["columns"]] == cols, key)
            for call, (target, slots, actual) in zip(report["calls"], calls, strict=True):
                require(call["stage"] == "body" and call["target"] == target and call["positions"] == slots
                        and [format_name(call["parameterTypes"][k - 1]) for k in slots] == actual, key)
                if i == 57:
                    require(len(call["parameterTypes"]) == 3 and call["parameterTypes"][2] == "boolean"
                            and call["parameterTypes"][:2] == [call["parameterTypes"][0]] * 2, key)
        else:
            require(doc["diagnostic"]["code"] == "postgresql." + code and "columns" not in report, key)
    example = (i, code, line) not in seen
    if example:
        seen.add((i, code, line))
        for f in forms:
            static = typed(args.binary, f, path)["static"]
            body = static.get("bodyAssurance", static)
            require(body["status"] == doc["status"] and body.get("polymorphicView") == doc.get("polymorphicView"),
                    (key, body))
    # The statement itself must get the same answer with just the table
    # inventory and the installed routine. Reparse the native view command
    # independently of either spelling of the definition.
    del ctx["routineNamedCall"]
    path.write_text(json.dumps(ctx))
    original = typed(args.binary, sql, path)
    rendered = original["canonical"]
    other = typed(args.binary, rendered, path)
    require(original["ast"] == other["ast"] and original["static"] == other["static"]
            and other["canonical"] == rendered, ("view round trip", sql))
    view_doc = original["static"]
    require(native(db, forms[1], rendered, name, view) == first, ("rendered view", key))
    if args.baseline:
        require(view_doc["status"] == "unsupported" and view_doc["diagnostic"]["code"] in
                ("function_signature", "named_function_signature"), key)
    else:
        require(view_doc["status"] == doc["status"] and view_doc.get("polymorphicView") == report
                and view_doc.get("diagnostic") == doc.get("diagnostic"), ("direct", key, view_doc))
        if success:
            require(view_doc["outputViews"] == [dict(schema="public", name=view)] and
                    [(c["name"], format_name(c["type"]), c["nullable"], c["collation"])
                     for c in view_doc["viewColumns"]] == cols, (key, view_doc))
        else:
            require("outputViews" not in view_doc and "viewColumns" not in view_doc, key)
    if example:
        replies = reports(args, (sql, rendered), path, ctx)
        require(replies[0] == replies[2] == view_doc and replies[1] == replies[3]
                and replies[1]["status"] == ("unsupported" if args.baseline else status[1])
                and replies[1].get("polymorphicView") == view_doc.get("polymorphicView"), (key, replies))
    return first


def controls(args, db, path, case):
    _, _, forms, installed, name, sql = case
    ctx = metadata(db, sql, installed)
    probes = [dict(ctx, tables=[]), dict(ctx, routineInvocationTypes=["bigint", "bigint", "boolean"]),
              dict(ctx, routineRegistry=dict(searchPath=["public"], definitions=[])), dict(ctx, unknown=True),
              dict(ctx, routineRegistry=dict(searchPath=["public"], definitions=[installed, installed]))]
    probes.extend(dict(ctx, routineNamedCall=q) for q in (
        sql.replace("CREATE VIEW", "CREATE TEMP VIEW"), sql.replace("CREATE VIEW", "CREATE OR REPLACE VIEW"),
        sql.replace("dfview", "int8_tbl"), sql.replace("dfunc(q1", "missing(q1"),
        sql.replace("q1,q2", "absent,q2"), sql + " SELECT 1",
        "CREATE VIEW probe AS SELECT dfunc(q1) FROM int8_tbl WHERE false",
        "CREATE VIEW probe AS SELECT dfunc(q1) FROM int8_tbl JOIN inputs ON true",
        "CREATE VIEW probe AS SELECT dfunc(q1) FROM int8_tbl ORDER BY missing",
    ))
    for env in probes:
        result = reports(args, forms, path, env)
        require(all(d["status"] == "unsupported" and "polymorphicView" not in d for d in result),
                (name, env, result[0]))
    return len(probes)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True, type=Path)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    batch = list(cases(args.binary))
    require(len(set((c[0], c[5]) for c in batch)) == len(batch), "duplicate case")
    inputs = digest(encoded(batch))
    require(inputs == INPUTS, inputs)
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp, ThreadPoolExecutor(4) as pool:
        args.pool = pool
        db.execute("SET search_path = public")
        db.execute("CREATE TABLE int8_tbl(q1 bigint,q2 bigint)")
        db.execute(setup(6, None, "", False)[0])
        path = Path(tmp) / "schema.json"
        seen = set()
        rows = [compare(args, db, path, c, seen) for c in batch]
        held = controls(args, db, path, batch[0])
    counts = dict(sorted(Counter(c[0] for c in rows).items()))
    observations = digest(encoded(rows))
    print("Polymorphic view calls", len(rows), len(set(c[0] for c in batch)), counts, "guards", held,
          inputs, observations)
    require(observations == OUTPUTS and held == 14, observations)


if __name__ == "__main__":
    main()
