#!/usr/bin/env python3
"""Check PostgreSQL 16.15 grouping, aggregate signatures and descriptors.

Each candidate and its canonical rendering are independently parsed and
described. Bind and Execute are never sent for a candidate.
"""
import argparse
from collections import Counter
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from audit_application_contracts import observe, same_type
from check_assurance_cli import EXE
from check_initial_expressions_cli import typed
from check_initial_relation_audit_cli import check_tiers, public
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require, strict_json

PROFILE = "sqlean-pg16-aggregate-analysis-v0.1"
MATRIX = Counter({"00000": 491, "42883": 252, "42803": 228, "42804": 18, "22P02": 11,
                  "XX000": 4, "22007": 3, "42601": 1, "42704": 1})
BOUNDARIES = {
    "select s.i,every(i>0) from (values (1)) s(i) group by i": "00000",
    "select i%2,every(i>0) from (values (1)) s(i) group by s.i%2": "00000",
    "select i, min(b) from (values (1,true)) s(i,b) group by 2": "42883",
    "select i, length(sum(j)) from (values (2,'x')) s(i,j) group by 1": "42883",
    "select i, bool_or(i) from (values (1)) s(i) group by i": "42883",
    "select sum(a) as total, b as label, every(a>1) as test from (values (2,'x')) s(a,b) group by 2": "00000",
    "select sum(a) as total, b as label, every(a>1) as test from (values (2,'x')) s(a,b) group by 3": "42803",
    "select i, rank(1::bigint) within group(order by i), bool_and(i<0) from (values (1)) s(i) group by 1": "00000",
    "select i, sum(count(*)),length(array_agg(i)) from (values (1)) s(i) group by 1": "42803",
    "select i, length(array_agg(i)), sum(count(*)) from (values (1)) s(i) group by 1": "42883",
    "select rank('0') within group(order by k) from (values (NULL::date)) dt(k)": "22008",
    "select rank('0') within group(order by k) from (values (NULL::regtype)) dt(k)": "00000",
    "select rank('z') within group(order by k) from (values (NULL::regtype)) dt(k)": "42704",
    "select rank(2::bigint) within group(order by k desc) from (values (NULL::money)) dt(k)": "XX000",
    "select a%3, b, every(a>2) from (values (2,'f')) s(a,b) group by b,1": "00000",
    "select a%3, b, every(a>2) from (values (2,'f')) s(a,b) group by b,3": "42803",
    "select a, bool_and(a<0) from (values (1)) s(a) group by a%2": "42803",
    "select a, sum(json_agg(a)) from (values (1)) s(a) group by a": "42883",
    "select coalesce(bool_or(a>0),null) from (values (2)) src(a)": "00000",
    "select length(array_agg(a)) from (values (2)) src(a) group by 1": "42883",
    "select unnest(array_agg(a)) from (values (2)) src(a) group by 1": "42803",
    "select 'wrong'||array_agg(a) from (values (2)) src(a) group by 1": "22P02",
    "select min('bool'::regtype)": "00000",
    "select avg('1/2'::pg_lsn)": "42883",
}


def matrix():
    atoms = {
        "int2vector": "1 2 3", "oidvector": "0 42 65536", "inet": "1.2.3.4/8",
        "macaddr": "00:11:22:33:44:55", "macaddr8": "00:11:22:33:44:55:66:77",
        "pg_lsn": "1/FF", "money": "5.25", "regtype": "int4", '"char"': "a",
    }
    for ty, text in atoms.items():
        arg = f"'{text}'::{ty}"
        for name in ("sum", "avg", "min", "max", "range_agg"):
            for value in (arg, f"array[{arg}]"):
                yield f"select {name}({value})"
    for ty in ("int", "varchar", "text", "float8", "date", "money", "int2vector", "regtype"):
        for direct in ("1", "NULL", "''", "'x'", "'1'", "'x'::varchar", "1::int8", "1::float8"):
            yield f"select rank({direct}) within group(order by x) from (values (NULL::{ty})) v(x)"
    aggregates = ("count(*)", "sum(i)", "json_arrayagg(i)", "string_agg(j,',')", "array_agg(i)",
                  "min(j)", "any_value(i)", "bool_or(i=0)", "percentile_disc(0.5) within group (order by i)")
    targets = ("i,@", "i%2,@", "j,@", "i+@", "j||@", "length(@)", "upper(@::text)",
               "pg_collation_for(@)", "@ is null", "coalesce(@,NULL)", "(@)::text", "'x'||@",
               "(@) + 1", "sum(@)", "pg_typeof(@)", "CASE WHEN @ IS NULL THEN 1 ELSE 0 END",
               "unnest(@)", "array_to_string(@,',')", "json_object('k' : @)")
    for suffix in ("", " group by i", " group by 1", " group by i % 2", " group by j"):
        for aggregate in aggregates:
            for expr in targets:
                yield "select " + expr.replace("@", aggregate) + " from (values (1,'x'), (2,'y')) v(i,j)" + suffix


def batch(binary, sql):
    request = "\n".join(q.rstrip(";") + ";" for q in sql)
    result = subprocess.run([binary, "--postgres-typed"], text=True, input=request, timeout=45,
                            capture_output=True, check=True)
    doc = strict_json(result.stdout)
    require(not result.stderr and doc["status"] == "typed" and len(doc["statements"]) == len(sql), sql)
    return [(item["static"], item["canonical"]) for item in doc["statements"]]


def compare(conn, cache, query, canonical, static):
    native = observe(conn, query, cache)
    require(native == observe(conn, canonical, cache), ("changed native observation", query, canonical))
    if native["status"] == "described":
        require(static["status"] == "valid" and static["evidence"] == "declarative-derivation", (query, static))
        columns = static["outputColumns"]
        require(native["parameters"] == [] and len(columns) == len(native["columns"]) and
                all(c["name"] == label and same_type(c["type"], ty)
                    for c, (label, ty) in zip(columns, native["columns"], strict=True)),
                ("descriptor", query, native, static))
        return "00000", native
    require(native["status"] == "prepare_error" and static["status"] == "invalid" and
            static["diagnostic"]["code"] == "postgresql." + native["sqlstate"], (query, native, static))
    return native["sqlstate"], native


def controls(conn, binary, explicit):
    cache = {}
    queries = list(matrix())
    require(len(set(queries)) == len(queries) == 1009, "changed aggregate matrix")
    states = Counter()
    for i in range(0, len(queries), 16):
        part = queries[i:i+16]
        first = batch(binary, part)
        second = batch(binary, [canonical for _, canonical in first])
        for q, (static, canonical), again in zip(part, first, second, strict=True):
            require((static, canonical) == again, ("unstable rendering", q))
            state, _ = compare(conn, cache, q, canonical, static)
            states[state] += 1
    require(states == MATRIX, ("changed native distribution", states))
    explicit.write_text('{"tables":[]}')
    for q, expected in BOUNDARIES.items():
        static, canonical = typed(binary, q)
        require((static, canonical) == typed(binary, canonical), ("unstable rendering", q))
        state, native = compare(conn, cache, q, canonical, static)
        require(state == expected, (q, expected, state))
        contract = {"status": static["status"], "profile": PROFILE}
        if expected != "00000":
            contract["code"] = "postgresql." + expected
        for spelling in (q, canonical):
            check_tiers(public(binary, spelling, canonical, True), contract, native, True, spelling)
        require(typed(binary, q, explicit)[0]["profile"] != PROFILE, ("explicit schema", q))


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory(prefix="sqlean-grouping-") as tmp:
        with psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres",
                             autocommit=True, options="-c default_transaction_read_only=on") as conn:
            require(conn.info.server_version == 160015, "expected PostgreSQL 16.15")
            controls(conn, args.binary, Path(tmp)/"explicit.json")
    print(f"PASS: {sum(MATRIX.values())} aggregate cases and {len(BOUNDARIES)} tier controls in both forms")


if __name__ == "__main__":
    main()
