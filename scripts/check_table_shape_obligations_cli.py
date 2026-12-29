#!/usr/bin/env python3
"""Check isolated heap and key allocation against PostgreSQL 16.15."""
import argparse
from collections import Counter
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, digest, direct, paired
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import EMPTY, probes
from check_vendored_postgresql_cli import collect


PROFILE = "sqlean-pg16-isolated-table-create-v0.1"
HEAD = re.compile(r"(?i)^\s*create\s+(?:(?:global|local)\s+)?(?:(?:temp|temporary|unlogged)\s+)?table\b")
# Reviewed members of the sorted, pinned upstream CREATE TABLE slices.
# Freeze this list independently of the binary being evaluated.
UPSTREAM = (
    81, 82, 83, 84, 85, 86, 94, 95, 96, 98, 99, 103, 104, 114, 115, 144, 165, 174, 176, 202, 276, 280,
    283, 296, 297, 298, 310, 311, 438, 439, 465, 601, 602, 629, 634, 701, 709, 794, 901, 903, 944, 970,
    984, 1055, 1068, 1203, 1239, 1379, 1429, 1465, 1466, 1493, 1495, 1502, 1532, 1533, 1545, 1640, 1661,
    1669, 1679, 1812, 1849, 1850, 1852, 1880, 1884, 1902, 1908, 1946, 1966, 1976, 1992, 1995, 1997,
    2011, 2022, 2032, 2068, 2070, 2073, 2075, 2092, 2118, 2121, 2123, 2124, 2125, 2127, 2128, 2130,
    2131, 2132, 2133, 2139, 2140, 2143, 2144, 2145, 2146, 2147, 2148, 2150, 2152, 2155, 2156, 2157,
    2158, 2159, 2160, 2161, 2162, 2164, 2165, 2166, 2170, 2171, 2173, 2174, 2176, 2179, 2185, 2193,
    2198, 2202, 2203, 2207, 2208, 2209, 2210, 2212, 2224, 2226, 2227, 2229, 2230, 2236, 2237, 2238,
    2239, 2240, 2242, 2243, 2247, 2248, 2249, 2250, 2251, 2252, 2255, 2256, 2257, 2259, 2261, 2263,
    2265, 2267, 2268, 2269, 2270, 2271, 2272, 2273, 2274, 2276, 2277, 2278, 2280, 2282, 2284, 2288,
    2291, 2293, 2301, 2302, 2303, 2304, 2305, 2306, 2308, 2309, 2310, 2311, 2314, 2317, 2318, 2319,
    2323, 2324, 2363, 2364, 2368, 2392, 2399, 2400, 2402, 2420, 2516, 2552, 2553, 2554, 2571, 2572,
    2581, 2583, 2586, 2588, 2711, 2742, 2756, 2776, 2777, 2778, 2779, 2781, 2929, 2960, 2972, 3078,
    3180, 3181, 3182, 3183, 3184, 3228, 3229, 3238, 3309, 3310, 3323, 3325, 3337, 3458, 3462, 3463,
    3477, 3481, 3482, 3490, 3491, 3493, 3494, 3496, 3498, 3499, 3502, 3508, 3509, 3510, 3512, 3515,
    3517, 3518, 3519, 3520, 3522, 3523, 3524, 3525, 3526, 3531, 3532, 3533, 3534, 3535, 3536, 3537,
    3538, 3539, 3540, 3541, 3542, 3545, 3546, 3548, 3550, 3551, 3560, 3561, 3562, 3563, 3572, 3573,
    3595, 3597, 3601, 3602, 3603, 3604, 3606, 3607, 3608, 3609, 3613, 3614, 3619, 3624, 3627, 3628,
    3629, 3630, 3631, 3632, 3633, 3634, 3639, 3648, 3652, 3655, 3656, 3657, 3658, 3659, 3660, 3661,
    3663, 3664, 3665, 3667, 3668, 3669, 3670, 3672, 3673, 3674, 3675, 3676, 3677,
)
GENERATED = tuple(range(1251, 1258))
# These old --assurance checked results accepted the shape without an output
# catalog. All the corresponding declarative results deferred registration.
EXPANDED = {
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
    27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52,
    53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77,
    78, 79, 80, 81, 82, 189, 190, 191, 192, 193, 194, 196, 197, 198, 199, 200, 201, 203, 204, 205, 206,
    207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 221, 222, 223, 224, 225, 227, 228,
    229, 230, 231, 233, 234,
}
PAIRS = "59a0a13597421b896d7a07109f9c80ce7a1c5542c85b295fabcb871fa9f3c8f6"
BEFORE = "8aa5f7210e33a3df0fd88ee7e03cecc780122f9953fdfe3d2f6263c72e4e2096"


def upstream():
    _, _, sources, _ = collect()
    rows = sorted(q for q in sources if HEAD.match(q))
    require(len(rows) == 3682 and digest(rows) == "167f3257cce089e606d5cd5b450ea05e9c3cbb52e2bfc2030b4d7f22328a55b8",
            "changed upstream CREATE TABLE population")
    selected = [rows[i] for i in UPSTREAM]
    require(len(set(selected)) == len(selected) == 328 and
            digest(selected) == "f58704e0df52338b3a328a54733e4032a3922364398a5ca1c1823aea7221df3b",
            "changed isolated heaps")
    return selected


def generated(i, report):
    table = dict(name="witness_1", schema=None, exposeUnqualified=True, columns=[],
                 primaryKey=[], uniqueKeys=[], namedKeys={}, columnCollations=[])
    require(i in GENERATED and report["profile"] == PROFILE and report["status"] == "valid" and
            report["evidence"] == "declarative-derivation" and not report["catalogUnchanged"] and
            report["outputCatalog"] == {"tables": [table]} and report["externalConditions"] and
            report["isolatedHeap"] == dict(table="witness_1", persistence="u" if i == 1257 else "t", onCommit=None),
            (i, report))


def changed():
    return {q: ("valid", None) for q in upstream()}


# Sample the physical table, row and array types, every column and every
# primary and unique index. Restrict the lookup to the two destination schemas.
TABLES = """
SELECT relname, relpersistence, n.oid=pg_my_temp_schema(), c.oid,
       row_ty.typname, arr_ty.typname, am.amname
  FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace
  JOIN pg_am am ON am.oid=c.relam JOIN pg_type row_ty ON row_ty.oid=c.reltype
  JOIN pg_type arr_ty ON arr_ty.oid=row_ty.typarray
 WHERE c.relkind='r' AND (n.nspname='public' OR n.oid=pg_my_temp_schema())
 ORDER BY c.oid
"""
FIELDS = """
SELECT attname, format_type(atttypid,atttypmod), NOT attnotnull,
       NOT atthasdef AND attidentity='' AND attgenerated='' AND NOT attisdropped
       AND attcollation=t.typcollation
  FROM pg_attribute JOIN pg_type t ON t.oid=atttypid
 WHERE attrelid=%s AND attnum>0 ORDER BY attnum
"""
INDEXES = """
SELECT i.relname, ind.indisprimary,
       ARRAY(SELECT a.attname FROM unnest(ind.indkey) WITH ORDINALITY AS k(id, pos)
               JOIN pg_attribute a ON a.attrelid=ind.indrelid AND a.attnum=k.id ORDER BY k.pos),
       ind.indisunique AND ind.indisvalid AND ind.indimmediate AND ind.indisready AND
       ind.indexprs IS NULL AND ind.indpred IS NULL AND am.amname='btree' AND
       ct.conname=i.relname AND ct.contype=(CASE WHEN ind.indisprimary THEN 'p' ELSE 'u' END)
  FROM pg_index ind JOIN pg_class i ON i.oid=ind.indexrelid
  JOIN pg_am am ON am.oid=i.relam LEFT JOIN pg_constraint ct ON ct.conindid=i.oid
 WHERE ind.indrelid=%s ORDER BY i.oid
"""


def snapshot(db):
    result = []
    for name, storage, temp, oid, row, array, method in db.execute(TABLES):
        require((row, array, method, temp) == (name, "_" + name, "heap", storage == "t"), (name, row, array))
        fields = db.execute(FIELDS, (oid,)).fetchall()
        indexes = db.execute(INDEXES, (oid,)).fetchall()
        require(all(x[-1] for x in fields + indexes), (name, fields, indexes))
        result.append((name, storage, [x[:3] for x in fields], [x[:3] for x in indexes]))
    return result


def observe(db, text):
    require(HEAD.match(text) and ";" not in text.strip().removesuffix(";"), ("unexpected DDL", text))
    before = snapshot(db)
    with db.transaction(force_rollback=True):
        db.execute(text, prepare=True)
        after = snapshot(db)
        require(after[:-1] == before and len(after) == len(before) + 1, (text, before, after))
    require(snapshot(db) == before, ("rollback", text))
    return after


def pgtype(t):
    if t == "CHAR":
        return "character(1)"
    return t.lower().replace("varchar", "character varying").replace("char(", "character(")


def compare(row, sql, actual):
    require(row["status"] == "valid" and row["profile"] == PROFILE and
            row["evidence"] == "declarative-derivation" and not row["catalogUnchanged"] and
            row["outputColumns"] == row["outputCollations"] == [] and len(row["externalConditions"]) == 3
            and "staticContract" not in row and "diagnostic" not in row, (sql, row))
    action = "drop" if "ON COMMIT DROP" in sql else "delete" if "ON COMMIT DELETE ROWS" in sql else None
    require(row["isolatedHeap"] == dict(table=actual[-1][0], persistence=actual[-1][1], onCommit=action), row)
    for table, (name, _, fields, indexes) in zip(row["outputCatalog"]["tables"], actual, strict=True):
        columns = [(c["name"], pgtype(c["type"]), c["nullable"]) for c in table["columns"]]
        require(table["name"] == name and table["schema"] is None and table["exposeUnqualified"] and
                table["columnCollations"] == [] and fields == columns and
                all(not c["primaryKey"] and not c["unique"] and "default" not in c for c in table["columns"]),
                (sql, name, fields, table))
        require(table["namedKeys"] == {label: cols for label, _, cols in indexes} and
                table["primaryKey"] == next((cols for _, pk, cols in indexes if pk), []) and
                table["uniqueKeys"] == [cols for _, pk, cols in indexes if not pk], (sql, indexes, table))


def replay(args, path, db):
    grammar = probes()
    texts = upstream() + [grammar[i]["sql"] for i in GENERATED]
    forms, rows = paired(args.binary, path, EMPTY, texts)
    require(digest(list(zip(texts, forms, strict=True))) == PAIRS, "changed source or canonical spelling")
    require((forms, rows) == paired(args.binary, path, {"tables": []}, texts), "empty variable drift")
    cases = [(i, q, f) for i, (q, f) in enumerate(zip(texts, forms, strict=True))]
    if args.baseline:
        require(digest(rows) == BEFORE and all(code(r) == "ddl_shape" and r["status"] == "unsupported" for r in rows),
                "changed prior declaration results")
        baseline_modes(args.binary, path, cases, rows)
    else:
        direct(args.binary, path, cases, rows)
    native = []
    for (i, q, f), row in zip(cases, rows, strict=True):
        actual = observe(db, q)
        require(actual == observe(db, f) and len(actual) == 1, ("different native outcomes", i, q, f))
        if not args.baseline:
            compare(row, f, actual)
        native.append(actual[0])
    counts = Counter(t[1] for t in native)
    require(digest(native) == "c55bb6164eec56e05a9ee4e9a2fba5f7c24aafadd174edbbfc5c0ca5916996dd",
            "changed native key labels, types or order")
    print("PostgreSQL 16.15 isolated heap pairs", len(UPSTREAM), "upstream,", len(GENERATED), "generated", counts)
    require(counts == {"p": 129, "t": 199, "u": 7}, counts)


def baseline_modes(binary, path, cases, rows):
    import json
    import subprocess
    from check_assurance_cli import EXIT_CODES
    expanded = dict(assurance="executable", evidence="checker-acceptance", outputColumns=[],
                    profile="sqlean-expanded-v0", status="checked", typePrecision="family")
    for (i, q, f), row in zip(cases, rows, strict=True):
        for mode in ("contract", "checked"):
            expected = row if mode == "contract" else expanded if i in EXPANDED else dict(row, assurance="executable")
            for text in (q, f):
                proc = subprocess.run([binary, "--assurance", mode, "--schema", path], input=text,
                                      capture_output=True, text=True, timeout=30)
                require(proc.returncode == EXIT_CODES[expected["status"]] and not proc.stderr and
                        json.loads(proc.stdout) == expected, ("old direct mode", i, mode, proc))


def positive(binary, db, path, state, text):
    (form,), (row,) = paired(binary, path, state, [text])
    direct(binary, path, [(0, text, form)], [row])
    actual = observe(db, text)
    require(actual == observe(db, form), ("changed control", text))
    compare(row, form, actual)
    return form, row["outputCatalog"]


def controls(binary, db, path):
    import psycopg

    # Existing indexes and existing tables reserve names in the same
    # namespace. Feed the exact result into another registration.
    key = "CREATE TABLE t(a int PRIMARY KEY, b text UNIQUE, UNIQUE(a,b))"
    start = dict(tables=[
        dict(name="t_pkey", columns=[dict(name="x", type="integer", nullable=True)]),
        dict(name="base", columns=[dict(name="x", type="integer", nullable=False)],
             primaryKey=["x"], namedKeys={"t_b_key": ["x"]})])
    with db.transaction(force_rollback=True):
        db.execute("CREATE TABLE t_pkey(x int)")
        db.execute("CREATE TABLE base(x int CONSTRAINT t_b_key PRIMARY KEY)")
        form, after = positive(binary, db, path, start, key)
        require(after["tables"][-1]["namedKeys"] ==
                {"t_pkey1": ["a"], "t_b_key1": ["b"], "t_a_b_key": ["a", "b"]}, after)
        db.execute(form)
        _, more = positive(binary, db, path, after,
                           'CREATE UNLOGGED TABLE "Case" ("i" int4, "o" varchar(9), PRIMARY KEY("o","i"))')
        require(more["tables"][:-1] == after["tables"], "existing tables changed")
    require(snapshot(db) == [], "unexpected nonempty namespace")
    for action, rows in [("DROP", None), ("DELETE ROWS", []), ("PRESERVE ROWS", [(3,)])]:
        q = f"CREATE TEMP TABLE scratch(i int PRIMARY KEY) ON COMMIT {action}"
        form, _ = positive(binary, db, path, EMPTY, q)
        for text in (q, form):
            with db.transaction():
                db.execute(text)
                db.execute("INSERT INTO scratch VALUES(3)")
            if rows is None:
                require(db.execute("SELECT to_regclass('scratch')").fetchone() == (None,), text)
            else:
                require(db.execute("TABLE scratch").fetchall() == rows, text)
                db.execute("DROP TABLE scratch")
            require(snapshot(db) == [], "session cleanup")
    # These still require more than the heap profile can express. Check
    # their separate registration evidence and both catalog observations.
    from check_isolated_registrations_cli import native_pair
    physical = [
        "CREATE TABLE t(a serial PRIMARY KEY)",
        "CREATE TABLE t(a int DEFAULT 2, PRIMARY KEY(a))",
        "CREATE TABLE t(a int CONSTRAINT pk PRIMARY KEY)",
        "CREATE TABLE t(a int UNIQUE DEFERRABLE)",
        "CREATE TABLE t(a int PRIMARY KEY) PARTITION BY LIST(a)",
        "CREATE TEMP TABLE t(i int GENERATED ALWAYS AS IDENTITY)",
    ]
    forms, results = paired(binary, path, EMPTY, physical)
    direct(binary, path, list(zip(range(len(physical)), physical, forms, strict=True)), results)
    for q, form, report in zip(physical, forms, results, strict=True):
        native_pair(db, report, q, form)
    outside = [
        ("CREATE TABLE t(a int PRIMARY KEY, UNIQUE(a))", "00000"),
        ("CREATE TABLE t(a int PRIMARY KEY, b int PRIMARY KEY)", "42P16"),
        ("CREATE TABLE t(a int, UNIQUE(missing))", "42703"),
        ("CREATE TABLE IF NOT EXISTS t(a int PRIMARY KEY)", "00000"),
    ]
    forms, results = paired(binary, path, EMPTY, [q for q, _ in outside])
    from check_table_declaration_actions_cli import legacy_control
    from check_stock_table_analysis_cli import previous
    for (q, state), form, report in zip(outside, forms, results, strict=True):
        if state == "00000" and q == outside[0][0]:
            require(report["tableAnalysis"]["effect"]["keys"] ==
                    [dict(name="t_pkey", column="a", primary=True, unique=True)], report)
            report = previous(report, state, "coalesced-key")
        elif state == "42703":
            report = previous(report, state, "key-column")
        else:
            report = legacy_control(report, state)
        require(report["status"] == "unsupported" and code(report) == "ddl_shape" and
                "isolatedHeap" not in report and "outputCatalog" not in report, (q, report))
        for text in (q, form):
            with db.transaction(force_rollback=True):
                try:
                    db.execute(text, prepare=True)
                    require(state == "00000", text)
                except psycopg.Error as exc:
                    require(exc.sqlstate == state, (text, state, exc.sqlstate))
    table = dict(name="x", columns=[dict(name="k", type="int")])
    for context in [None, {}, dict(tables=[], extra=True), dict(tables=[], rawModeVariables=["x"]),
                    dict(tables=[], tableStorage={}), dict(tables=[dict(table, schema="other")]),
                    dict(tables=[dict(table, exposeUnqualified=False)]),
                    dict(tables=[dict(table, primaryKey=["k"])]),
                    dict(tables=[dict(table, name="t")]),
                    dict(tables=[dict(table, namedKeys={"t": ["k"]})])]:
        _, (row,) = paired(binary, path, context, [key])
        require(row.get("profile") != PROFILE and "isolatedHeap" not in row, (context, row))
    print("Isolated heap controls passed, including name collisions, reuse and transaction-end actions")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--binary", type=Path, default=EXE)
    ap.add_argument("--local-bin", type=Path, required=True)
    ap.add_argument("--baseline", action="store_true")
    args = ap.parse_args()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "catalog.json"
        replay(args, path, db)
        if not args.baseline:
            controls(args.binary, db, path)


if __name__ == "__main__":
    main()
