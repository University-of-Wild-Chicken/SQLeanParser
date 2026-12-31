#!/usr/bin/env python3
"""PostgreSQL 16.15 Parse/Describe checks for aggregate ownership across subqueries."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_application_contracts import observe, same_type
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import TIERS, typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance


INPUTS = "d0fe5ad11691c036712757ce49d2932509a4432e91d4ac4cf0802b0110ab46a6"
OBSERVATIONS = "1d8f94309af8f84f58b5e02272de1b29ce8b8eab3b3e971f96bcefa2bd4692e0"
SYNTAX = "55438f9b99bbc932282ac1b4767b44771d14594862553ed2c23c627ac43b3273"
PROFILE = "sqlean-pg16-supplied-aggregate-levels-v0.1"
EARLIER = "sqlean-pg16-supplied-analysis-v0.1"
TABLES = {
    "onek": {"ten": "int", "four": "int"},
    "tenk1": {"ten": "int", "four": "int"},
    "int8_tbl": {"q1": "bigint", "q2": "bigint"},
    "int4_tbl": {"f1": "int"},
}
SCHEMA = dict(tables=[
    dict(name=table, columns=[dict(name=name, type=typ, nullable=True) for name, typ in fields.items()])
    for table, fields in TABLES.items()
])


def ownership():
    # 11 arguments × 5 filters × 8 locations. Altering just one reference
    # can move a call into the parent's WHERE clause or out of an aggregate.
    args = (
        "b.ten", "a.ten", "1", "sum(b.ten)", "max(a.ten)", "max(a.ten+b.ten)",
        "(select max(c.ten) from onek c)", "(select max(a.ten) from onek c)",
        "(select a.ten+b.ten from onek c)", "(select b.ten from onek c where c.ten=a.ten)",
        "(select sum(c.ten+a.ten) from onek c)",
    )
    for inner in args:
        for pred in ("", "b.ten > 1", "a.ten > 1", "sum(b.ten)>1", "sum(a.ten)>1"):
            clause = f" filter (where {pred})" if pred else ""
            sub = f"(select max({inner}){clause} from onek b)"
            yield f"select {sub} from onek a"
            yield f"select a.ten,{sub} from onek a"
            yield f"select a.ten,{sub} from onek a group by a.ten"
            yield f"select sum({sub}) from onek a"
            yield f"select a.ten from onek a where {sub}>1"
            yield f"select a.ten from onek a group by a.ten having {sub}>1"
            yield f"select max(a.ten),{sub} from onek a"
            yield f"select max(a.ten),{sub} from onek a group by four"
    for fn in ("sum", "count", "max", "min", "avg"):
        for arg in ("q1", "q1+1", "12345678910", "q1+random()", "1", "q1+q2"):
            yield f"select {fn}({arg}) from int8_tbl"
    yield "select count(*),generate_series(1,3) from onek"
    yield "select ten, sum(four) from onek group by ten order by ten"
    yield "select sum(ten) from onek group by four order by four"
    yield "select min(ten),max(ten),count(*) from onek"
    yield "select exists(select sum(ten) from onek)"
    yield "select sum((select generate_series(1,3))) from onek"
    yield "select sum(a.ten+(select sum(b.four+a.ten) from onek b)) from onek a"
    yield "select rank(3) within group (order by a.ten,b.ten) from onek a cross join tenk1 b"


def cte_queries():
    # An aggregate can move only if each CTE used in a sublink remains
    # visible at the owner. Include local arguments and unbound b controls.
    for arg in (
        "(select a.f1 from qq)", "(select a.f1 from qq) + 2",
        "(select a.f1 from qq) + (select x from qq)", "(select a.f1 from qq where x=1)",
        "a.f1", "(select x from qq)", "(select a.f1 from qq where a.f1=1)",
        "(select a.f1 from qq) + (select 1 from int8_tbl)", "(select a.f1 from qq) + b.q1", "(select 1)",
    ):
        for extra in ("a.f1,", ""):
            for fn in ("sum", "max", "count"):
                for source in ("", " from int8_tbl b"):
                    yield f"select {extra} (with qq(x,y) as (select 1,2) select {fn}({arg}){source}) as ss from int4_tbl a"


BOUNDARY = [
    "select a.ten,(select sum(a.ten) from onek a) from onek a",
    "select a.ten,(select sum(a.ten) from int4_tbl a) from onek a",
    "select a.ten,(select sum(ten) from int4_tbl b) from onek a",
    "select a.ten,(select sum(ten) from onek b,tenk1 c) from onek a",
    "select a.ten,(select sum(missing) from onek b) from onek a",
    "select a.ten,(select sum(ghost.ten) from onek b) from onek a",
    "select a.ten,(select sum(b.ten) from ghost b) from onek a",
    "select a.ten,(select sum(b.ten) from onek b) from missing a",
    "select a.ten,(select sum(b.ten) from onek b) from onek a,tenk1 a",
    "select a.ten,(select sum(b.ten) from onek b) from onek a cross join tenk1 c",
    "select count(*),(select max(b.ten) from onek b where b.ten=a.ten) from onek a",
    "select count(*),(select max(b.ten) from onek b where b.ten=a.ten) from onek a group by a.ten",
    "select count(*),(select max(b.ten) from onek b where b.ten=a.ten) from onek a group by a.four",
    "select sum(a.ten) filter (where max(b.ten)>0) from onek a cross join tenk1 b",
    "select sum(a.ten) filter (where (select max(b.ten) from tenk1 b)>0) from onek a",
    "select sum(a.ten) filter (where (select max(a.ten) from tenk1 b)>0) from onek a",
    "select sum(t.z) from (select max(a.ten) as z from onek a) t",
    "select sum(t.z) from (select max(a.ten) as z from onek a) t cross join (select min(ten) as z from tenk1) u",
    "select sum(z) from (select max(a.ten) as z from onek a) t cross join (select min(ten) as z from tenk1) u",
    "select t.n,u.n from (select count(*) as n from onek) t left join (select count(*) as n from tenk1) u on true",
    "select t.n,u.n from (select count(*) as n from onek) t full join (select count(*) as n from tenk1) u on true",
    "select t.n,u.n from (select count(*) as n from onek) t right join (select count(*) as n from tenk1) u on true",
    "select t.n,u.n,v.n from (select count(*) as n from onek) t left join (select count(*) as n from "
    "tenk1) u on true right join (select count(*) as n from int4_tbl) v on true",
    "select (select sum(b.z) from onek b(z)) from onek a",
    "select (select sum(a.z) from onek b(z)) from onek a(z)",
    "select (select sum(a.z) from onek a) from onek a(z)",
    "select count(*) filter (where (select max(x.ten) from onek y) > 0) from onek x",
    "select count(*) from onek a where (select sum(ten) from int4_tbl b)>0",
    "select count(*) from onek a where (select sum(a.ten+b.f1) from int4_tbl b)>0",
    "select count(a.ten > 0) from onek a",
    "select sum(a.ten),generate_series(1,2) from onek a",
    "select sum(a.ten) from onek a where a.ten > (select max(a.four) from tenk1 b)",
    "select sum(a.ten) from onek a where a.ten > (select max(b.four) from tenk1 b)",
    "select rank(3) within group (order by a.ten,a.four) from onek a",
    "select rank(3) within group (order by a.ten,a.missing) from onek a",
    "with t(x) as (select sum(ten) from onek) select max(x) from t",
    "with t(x) as (select sum(ten) from onek) select (select max(x) from t) from t",
    "with t(x) as (select sum(ten) from onek) select (select max((select a.x from t)) from int4_tbl) from t a",
    "select (with t(x) as (select 1) select sum((select a.ten from t))) from onek a",
    "select (with t(x) as (select 1) select sum((select b.ten from t)) from onek b) from onek a",
]

# Derived tables on the nullable side of a join must lose COUNT's
# non-null guarantee. Parse/Describe itself supplies no nullability bits.
JOIN_NULLS = {
    "left": [False, True], "right": [True, False], "full": [True, True],
    "nested": [True, True, False],
}


def programs():
    return [(SCHEMA, sql) for sql in [*ownership(), *cte_queries(), *BOUNDARY]]


def setup(conn):
    conn.execute("SET search_path TO public")
    require(conn.info.server_version == 160015 and conn.execute("SELECT current_schemas(true)").fetchone()[0]
            == ["pg_catalog", "public"], "expected PostgreSQL 16.15 with pg_catalog before public")
    for table, fields in TABLES.items():
        columns = ", ".join(f"{name} {typ}" for name, typ in fields.items())
        conn.execute(f"CREATE TABLE {table} ({columns})")


def roundtrips(binary, path, sqls):
    for offset in range(0, len(sqls), 24):
        batch = sqls[offset:offset + 24]
        originals = typed(binary, path, batch)
        printed = [item["canonical"] for item in originals]
        reparsed = typed(binary, path, printed)
        for sql, first, second in zip(batch, originals, reparsed, strict=True):
            require(first["ast"] == second["ast"] and first["canonical"] == second["canonical"]
                    and first["static"] == second["static"], ("round trip", sql, first["canonical"]))
            yield sql, first["canonical"], fingerprint(first["ast"]), first["static"]


def compare(binary, path, entry):
    sql, canonical, _, static = entry
    pair = None
    for spelling in (sql, canonical):
        left, right = [assurance(binary, spelling, tier, path) for tier in ("contract", "checked")]
        require(left == static and (pair is None or pair == [left, right]),
                ("inconsistent reports", sql, left, right, static))
        if left.get("profile") in (PROFILE, EARLIER):
            require({k: v for k, v in left.items() if k not in TIERS} ==
                    {k: v for k, v in right.items() if k not in TIERS}, ("different tiers", sql, left, right))
        pair = [left, right]
    return pair


def pg_check(conn, types, entry):
    sql, canonical, _, _ = entry
    original = observe(conn, sql, types)
    rendered = observe(conn, canonical, types)
    require(original == rendered, ("native round trip", sql, canonical, original, rendered))
    return original


def catalog_controls(binary, path):
    sql = "select a.ten,(select sum(b.ten) from onek b) from onek a"
    table = SCHEMA["tables"][0]
    malformed = [
        ([], "relation_binding"),
        ([table, table], "invalid_environment"),
        ([dict(table, columns=table["columns"] * 2)], "invalid_environment"),
        ([dict(table, columns=table["columns"][1:])], "whole_row_function"),
    ]
    for tables, code in malformed:
        path.write_text(json.dumps(dict(tables=tables)))
        left, right = [assurance(binary, sql, tier, path) for tier in ("contract", "checked")]
        require(left["diagnostic"]["code"] == code and left["status"] in ("invalid", "unsupported")
                and right["status"] == "rejected" and
                all(doc["evidence"] == "none" and doc.get("profile") != PROFILE for doc in (left, right)),
                ("invalid catalog", tables, left, right))
    return len(malformed)


def verify(entry, native, pair):
    sql = entry[0]
    left, right = pair
    state = native.get("sqlstate", "00000")
    detail = (sql, native, left, right)
    if state == "00000":
        require(native["status"] == "described" and not native["parameters"]
                and (left["status"], right["status"]) == ("valid", "checked")
                and left["evidence"] == "declarative-derivation" and right["evidence"] == "checker-acceptance"
                and left["typePrecision"] == "exact" and right["typePrecision"] == "family"
                and left["catalogUnchanged"] and right["catalogUnchanged"], detail)
        exact = left["outputColumns"]
        require(left["outputCollations"] == [None] * len(exact), detail)
        for a, b, (name, typ) in zip(exact, right["outputColumns"], native["columns"], strict=True):
            require(name == a["name"] == b["name"] and same_type(a["type"], typ)
                    and a["nullable"] == b["nullable"], detail)
            # Older expanded checks expose only families. In particular
            # SUM(bigint) can have integer-family inputs and numeric output.
            if right["profile"] == "sqlean-expanded-v0":
                require(b["type"] in {"integer": {"int"}, "bigint": {"int"},
                                       "numeric": {"int", "real"}, "double precision": {"real"}}[typ], detail)
            else:
                require(a["type"] == b["type"], detail)
        if sql.startswith("select t.n,u.n"):
            key = "nested" if len(exact) == 3 else sql.split(" join ", 1)[0].split()[-1]
            require([col["nullable"] for col in exact] == JOIN_NULLS[key], detail)
        return
    require(native["status"] == "prepare_error" and
            all(doc["evidence"] == "none" and "outputColumns" not in doc for doc in pair), detail)
    code = left["diagnostic"]["code"]
    if left.get("profile") in (PROFILE, EARLIER):
        require((left["status"], right["status"]) == ("invalid", "rejected")
                and code == "postgresql." + state, detail)
    elif code in ("relation_binding", "duplicate_relation_alias"):
        require((left["status"], right["status"]) == ("invalid", "rejected")
                and state == {"relation_binding": "42P01", "duplicate_relation_alias": "42712"}[code], detail)
    else:
        # Failed resolution is not evidence of a grouping error. An
        # unresolved column must not fall through to a shadowed outer name.
        require(state in ("42703", "42702", "42P01") and code in ("aggregate", "whole_row_function")
                and left["status"] == "unsupported" and right["status"] in ("unsupported", "rejected"), detail)


def run(args, root):
    entries = programs()
    sqls = [sql for _, sql in entries]
    require(len(set(sqls)) == len(sqls) == 638 and fingerprint(entries) == INPUTS, "changed ownership matrix")
    binary, postgres = digest(args.binary), digest(args.local_bin / "postgres")
    controls = catalog_controls(args.binary, root / "catalog-control.json")
    path = root / "schema.json"
    path.write_text(json.dumps(SCHEMA))
    syntax, observations, pairs = [], [], []
    with local_cluster(args.local_bin) as db, ThreadPoolExecutor(max_workers=args.jobs) as pool:
        setup(db)
        types = {}
        docs = list(roundtrips(args.binary, path, sqls))
        reports = pool.map(lambda entry: compare(args.binary, path, entry), docs)
        for entry, pair in zip(docs, reports, strict=True):
            native = pg_check(db, types, entry)
            verify(entry, native, pair)
            syntax.append(entry[1:3])
            observations.append(native)
            pairs.append(pair)
    require(fingerprint(syntax) == SYNTAX and fingerprint(observations) == OBSERVATIONS,
            ("changed syntax or native observations", fingerprint(syntax), fingerprint(observations)))
    require(binary == digest(args.binary) and postgres == digest(args.local_bin / "postgres"), "changed binaries")
    counts = Counter(doc["status"] for doc, _ in pairs)
    states = Counter(doc.get("sqlstate", "00000") for doc in observations)
    levels = Counter(native.get("sqlstate", "00000") for native, (doc, _) in zip(observations, pairs, strict=True)
                     if doc.get("profile") == PROFILE)
    # Existing supplied analysis retains precedence when both judgments apply.
    earlier = Counter(native.get("sqlstate", "00000") for native, (doc, _) in zip(observations, pairs, strict=True)
                      if doc.get("profile") == EARLIER)
    require(counts == {"valid": 244, "invalid": 381, "unsupported": 13}
            and levels == {"00000": 181, "42803": 300, "0A000": 73, "42883": 2}
            and earlier == {"00000": 17, "42803": 3}, (counts, levels, earlier))
    return dict(binarySha256=binary, postgresSha256=postgres, driverSha256=digest(Path(__file__)),
                serverVersion=160015, contexts=len(entries), contextsSha256=INPUTS,
                syntaxSha256=SYNTAX, nativeSha256=OBSERVATIONS, reportsSha256=fingerprint(pairs),
                counts=counts, sqlstates=states, aggregateLevels=levels, earlierAnalysis=earlier, catalogControls=controls,
                ownership=len(list(ownership())), cte=len(list(cte_queries())), boundary=len(BOUNDARY))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--report-json", type=Path)
    cli.add_argument("--jobs", type=int, default=3)
    args = cli.parse_args()
    with TemporaryDirectory() as folder:
        report = run(args, Path(folder))
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("Supplied aggregate levels", report["contexts"], report["counts"], report["aggregateLevels"])


if __name__ == "__main__":
    main()
