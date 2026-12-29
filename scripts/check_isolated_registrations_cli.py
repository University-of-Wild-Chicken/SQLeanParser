#!/usr/bin/env python3
"""Replay isolated table registrations and inspect each PostgreSQL 16.15 catalog effect."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES
from check_create_population_cli import compare_constraints, compare_properties, normalized, relation_sql
from check_definition_prerequisites_cli import code, digest, direct, paired
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import EMPTY, probes
from check_table_shape_obligations_cli import HEAD
from check_typed_raw_modes_cli import typed
from check_vendored_postgresql_cli import collect

PROFILE = "sqlean-pg16-isolated-registration-v0.1"
# Reviewed input IDs in the independently pinned CREATE TABLE population.
UPSTREAM = (
    25, 26, 27, 102, 105, 113, 131, 143, 145, 150, 156, 191, 192, 195, 198, 210, 214, 216, 222, 232,
    241, 245, 247, 250, 251, 252, 271, 292, 293, 294, 299, 302, 303, 330, 333, 336, 339, 341, 343, 360,
    368, 380, 381, 382, 388, 416, 427, 441, 447, 463, 464, 473, 481, 503, 504, 505, 506, 507, 512, 518,
    519, 533, 579, 583, 585, 586, 587, 600, 604, 605, 609, 616, 626, 628, 649, 654, 660, 663, 667, 670,
    671, 676, 677, 681, 682, 683, 684, 685, 691, 692, 693, 694, 695, 696, 697, 698, 699, 700, 703, 710,
    711, 713, 715, 716, 717, 720, 722, 726, 727, 728, 750, 751, 752, 758, 759, 762, 764, 771, 772, 773,
    774, 787, 789, 790, 815, 816, 817, 818, 834, 858, 860, 863, 864, 865, 869, 870, 872, 874, 876, 877,
    879, 881, 882, 888, 890, 896, 902, 911, 912, 913, 914, 915, 916, 920, 932, 937, 945, 947, 948, 950,
    951, 954, 981, 983, 985, 1013, 1018, 1021, 1023, 1024, 1025, 1027, 1035, 1038, 1039, 1040, 1041,
    1043, 1044, 1047, 1048, 1056, 1058, 1064, 1069, 1070, 1076, 1090, 1094, 1115, 1144, 1146, 1148,
    1149, 1154, 1171, 1179, 1180, 1188, 1207, 1208, 1215, 1219, 1220, 1230, 1236, 1242, 1243, 1256,
    1263, 1264, 1286, 1292, 1293, 1294, 1295, 1300, 1304, 1312, 1316, 1322, 1323, 1333, 1337, 1345,
    1349, 1355, 1356, 1359, 1366, 1367, 1377, 1378, 1387, 1393, 1400, 1422, 1438, 1439, 1440, 1441,
    1442, 1443, 1444, 1445, 1453, 1470, 1478, 1479, 1482, 1485, 1489, 1498, 1525, 1531, 1536, 1551,
    1552, 1597, 1598, 1599, 1601, 1602, 1605, 1609, 1612, 1621, 1623, 1629, 1639, 1648, 1649, 1668,
    1676, 1677, 1680, 1681, 1690, 1691, 1697, 1698, 1699, 1701, 1730, 1797, 1816, 1824, 1828, 1830,
    1837, 1840, 1843, 1856, 1864, 1882, 1885, 1895, 1896, 1900, 1903, 1950, 1962, 1965, 1967, 1969,
    1980, 1993, 2000, 2008, 2024, 2030, 2061, 2066, 2067, 2079, 2080, 2082, 2086, 2093, 2102, 2103,
    2134, 2135, 2137, 2142, 2172, 2180, 2181, 2182, 2183, 2194, 2199, 2233, 2234, 2245, 2246, 2262,
    2281, 2287, 2296, 2297, 2313, 2320, 2337, 2350, 2367, 2370, 2376, 2377, 2380, 2395, 2396, 2408,
    2410, 2415, 2418, 2419, 2423, 2426, 2429, 2435, 2438, 2443, 2449, 2454, 2502, 2506, 2510, 2517,
    2521, 2527, 2536, 2539, 2544, 2563, 2615, 2624, 2625, 2651, 2656, 2658, 2661, 2663, 2666, 2667,
    2668, 2669, 2670, 2671, 2672, 2673, 2674, 2675, 2676, 2677, 2679, 2680, 2681, 2682, 2683, 2684,
    2685, 2688, 2690, 2734, 2740, 2758, 2761, 2770, 2775, 2785, 2790, 2792, 2795, 2800, 2801, 2802,
    2803, 2805, 2806, 2820, 2821, 2822, 2825, 2828, 2830, 2837, 2840, 2843, 2848, 2853, 2858, 2861,
    2869, 2872, 2875, 2879, 2892, 2900, 2901, 2935, 2936, 2942, 2953, 2971, 2973, 2975, 2976, 2987,
    2990, 2992, 2996, 2999, 3019, 3021, 3022, 3024, 3045, 3051, 3052, 3055, 3064, 3067, 3070, 3071,
    3072, 3076, 3082, 3083, 3084, 3087, 3091, 3092, 3095, 3096, 3097, 3102, 3104, 3106, 3109, 3112,
    3115, 3118, 3122, 3123, 3131, 3134, 3139, 3141, 3145, 3146, 3155, 3159, 3160, 3161, 3163, 3165,
    3189, 3198, 3205, 3212, 3213, 3214, 3217, 3223, 3235, 3239, 3243, 3246, 3264, 3268, 3271, 3274,
    3277, 3317, 3321, 3338, 3354, 3357, 3358, 3364, 3367, 3370, 3385, 3388, 3389, 3398, 3399, 3403,
    3413, 3414, 3422, 3427, 3434, 3436, 3455, 3459, 3460, 3461, 3464, 3465, 3468, 3471, 3476, 3478,
    3479, 3480, 3484, 3485, 3486, 3495, 3505, 3528, 3552, 3553, 3556, 3559, 3564, 3574, 3577, 3581,
    3585, 3598, 3605, 3611, 3622, 3626, 3640, 3641, 3643, 3644, 3650, 3666, 3678,
)
EXPANDED = {105, 191, 195, 512, 649, 726, 773, 834, 858, 860, 1551, 2066, 2419, 2761, 3321, 3367}
PAIRS = "e46bdb521190dfc4ffa7dd2717a980e48be086dae9219ee57d7f52f48e74909c"
BEFORE = "a917e3fd8dd15b24f52205cefcdca7bff746782586dfdb95074a7416c5a36666"
RESULT = "e88440e5627100bb804b389dd0e03674f40579012cbf79cd5d50bf67cf45bcae"
NATIVE = "456896e6324955194fbfafbfd2f40b5609835ff64121c7978d562a62a6ddb35a"


def upstream():
    _, _, sources, _ = collect()
    rows = sorted(q for q in sources if HEAD.match(q))
    require(len(rows) == 3682 and digest(rows) == "167f3257cce089e606d5cd5b450ea05e9c3cbb52e2bfc2030b4d7f22328a55b8",
            "changed upstream CREATE TABLE population")
    selected = [rows[i] for i in UPSTREAM]
    require(len(set(selected)) == len(selected) == 574 and
            digest(selected) == "665b4c21cf9625c6ff86ff4a9b1d5516b6e5b074d9f4430ee5fbbb39c49e6cb5",
            "changed inputs for standalone declarations")
    return selected


def changed():
    return {q: ("valid", None) for q in upstream()}


RELATIONS = relation_sql(include_public=True)
# Read names from the destination only. A backend may have any pg_temp_N.
AUX = """
SELECT t.typname, arr.typname, a.amname, c.relispartition, c.relhassubclass,
       (SELECT json_object_agg(x.attname,pg_get_expr(d.adbin,d.adrelid)) FROM pg_attribute x
          JOIN pg_attrdef d ON d.adrelid=x.attrelid AND d.adnum=x.attnum
         WHERE x.attrelid=c.oid AND x.attgenerated=''),
       (SELECT array_agg(relname ORDER BY relname COLLATE "C") FROM pg_class WHERE relnamespace=c.relnamespace),
       c.relnamespace=pg_my_temp_schema(),
       (SELECT bool_and(r.relpersistence=c.relpersistence) FROM pg_class r WHERE r.relnamespace=c.relnamespace)
  FROM pg_class c JOIN pg_type t ON t.oid=c.reltype JOIN pg_type arr ON arr.oid=t.typarray
  LEFT JOIN pg_am a ON a.oid=c.relam WHERE c.oid=%s
"""
EMPTY_SCHEMA = """
SELECT NOT EXISTS(SELECT FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace
                   WHERE n.nspname='public' OR n.oid=pg_my_temp_schema())
   AND NOT EXISTS(SELECT FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace
                   WHERE n.nspname='public' OR n.oid=pg_my_temp_schema())
"""


def observe(db, text):
    require(HEAD.match(text) and ";" not in text.strip().removesuffix(";"), ("unexpected DDL", text))
    with db.transaction(force_rollback=True):
        db.execute(text, prepare=True)
        row, = db.execute(RELATIONS).fetchone()[0]
        aux, = db.execute(AUX, (row["relOid"],)).fetchall()
        require(aux[7] == (row["persistence"] == "t") and aux[8] and
                (aux[7] or row["id"][0] == "public"), (text, aux))
    require(db.execute(EMPTY_SCHEMA).fetchone() == (True,), ("rollback left names", text))
    return row, aux


def native_signature(row, aux):
    # Drop object IDs, source offsets and the backend-specific namespace.
    # The comparators below independently check expression trees and indexes.
    constraints = [{k: c[k] for k in ("name", "kind", "keys", "valid", "deferrable", "deferred", "noInherit")}
                   for c in row["constraints"]]
    partition = row["partition"]
    return (row["id"][1], row["persistence"], row["kind"], row["columns"], row["columnCollations"],
            row["options"], row["sequences"], constraints, aux,
            {k: v for k, v in partition.items() if k != "nodes"} if partition else None)


def default_sql(col):
    value, kind = col["default"], col["type"]
    if kind in {"INTEGER", "BIGINT"}:
        if re.fullmatch(r"\(-[0-9]+\)", value):
            return "'" + value[1:-1] + "'::" + kind.lower()
        return str(int(value.strip("'")))
    if kind.startswith("VARCHAR("):
        return value + "::character varying"
    if kind == "TEXT":
        return value + "::text"
    if kind == "BOOLEAN":
        return value.lower()
    if kind == "DATE" and re.fullmatch(r"'\d{4}-\d\d-\d\d'", value):
        return value + "::date"
    if kind == "TIMESTAMP" and re.fullmatch(r"'\d{4}-\d\d-\d\d'", value):
        return value[:-1] + " 00:00:00'::timestamp without time zone"
    raise AssertionError(("unreviewed default", col))


def compare(db, report, form, row, aux):
    require(report["status"] == "valid" and report["profile"] == PROFILE and
            report["evidence"] == "declarative-derivation" and not report["catalogUnchanged"] and
            report["outputColumns"] == report["outputCollations"] == [] and len(report["externalConditions"]) == 3
            and all(k not in report for k in ("staticContract", "isolatedHeap", "outputCatalog", "diagnostic")),
            (form, report))
    reg = report["tableRegistration"]
    table, props = reg["table"], reg["properties"]
    columns = [[z["name"], normalized(z["type"]).replace(", ", ","), z["nullable"]] for z in table["columns"]]
    action = "drop" if "ON COMMIT DROP" in form else "delete" if "ON COMMIT DELETE ROWS" in form else None
    require(row["columns"] == columns and table["name"] == row["id"][1] and
            table["schema"] is None and table["exposeUnqualified"] and
            all(not col["primaryKey"] and not col["unique"] for col in table["columns"]), (form, columns))
    require(reg["persistence"] == row["persistence"] and reg["onCommit"] == action and
            aux[:2] == (reg["rowType"], reg["arrayType"]) and not aux[3] and not aux[4] and
            aux[2] == ("heap" if row["kind"] == "r" else None) and not row["parents"] and row["ofType"] is None and
            sorted(reg["relations"]) == sorted(aux[6]), (form, reg, aux))
    compare_properties(props, row)
    compare_constraints(props, table, row)
    named = {k["name"]: [columns[i-1][0] for i in k["keys"]] for k in row["constraints"] if k["kind"] in ("p", "u")}
    primary = [named[k["name"]] for k in row["constraints"] if k["kind"] == "p"]
    uniques = [named[k["name"]] for k in row["constraints"] if k["kind"] == "u"]
    require(named == table["namedKeys"] and primary == ([table["primaryKey"]] if table["primaryKey"] else []) and
            sorted(uniques) == sorted(table["uniqueKeys"]), (form, named, table))
    coll = {e["column"]: e["collation"] for e in table["columnCollations"]}
    for name, typ, _ in columns:
        if typ.split("(")[0].strip() in ("character", "character varying", "text", "text[]"):
            coll.setdefault(name, "default")
    require(coll == row["columnCollations"], (form, coll, row["columnCollations"]))
    defaults = {col["name"]: default_sql(col) for col in table["columns"] if "default" in col}
    for seq in props["sequences"]:
        require(seq["column"] not in defaults, (form, seq, defaults))
        if seq["dependency"] == "a":
            name, = db.execute("SELECT quote_ident(%s)", (seq["name"],)).fetchone()
            defaults[seq["column"]] = "nextval('" + name.replace("'", "''") + "'::regclass)"
    require(defaults == (aux[5] or {}), (form, defaults, aux[5]))


def native_pair(db, report, text, form):
    pair = []
    for sql in (text, form):
        row, aux = observe(db, sql)
        if report is not None:
            compare(db, report, form, row, aux)
        pair.append(native_signature(row, aux))
    require(pair[0] == pair[1], ("native canonical drift", text, form))
    return pair[0]


def matrix():
    keys = ["", " PRIMARY KEY", " UNIQUE DEFERRABLE INITIALLY DEFERRED"]
    cols = ["int DEFAULT 5", "text DEFAULT 'sample'", "bigint DEFAULT 7", "serial", "bigserial",
            "int GENERATED ALWAYS AS IDENTITY", "bigint GENERATED BY DEFAULT AS IDENTITY",
            'text COLLATE "C" DEFAULT \'abc\'']
    return [f"CREATE TABLE sales(id {col}{key}, price int CHECK(price > 0)) PARTITION BY {strategy}(id)"
            for strategy in ["HASH","RANGE","LIST"] for col in cols for key in keys]


EXTRAS = [
    "CREATE TABLE t(a serial PRIMARY KEY)",
    "CREATE TABLE t(a int DEFAULT 2, PRIMARY KEY(a))",
    "CREATE TABLE t(a int CONSTRAINT pk PRIMARY KEY)",
    "CREATE TABLE t(a int UNIQUE DEFERRABLE)",
    "CREATE TABLE t(a int PRIMARY KEY) PARTITION BY LIST(a)",
    "CREATE TEMP TABLE t(i int GENERATED ALWAYS AS IDENTITY)",
    "CREATE TABLE t(i int, j int GENERATED ALWAYS AS (i * 2) STORED)",
    "CREATE TABLE t(i int, j int GENERATED ALWAYS AS (i * 2) STORED) PARTITION BY HASH(i)",
    "CREATE TABLE t(i int GENERATED ALWAYS AS IDENTITY (START WITH 17 INCREMENT BY 3))",
    "CREATE UNLOGGED TABLE t(id bigserial PRIMARY KEY, flag boolean DEFAULT true)",
    'CREATE TEMP TABLE "Case"("K" serial, "k" int DEFAULT 1, CONSTRAINT "PK" PRIMARY KEY ("K")) ON COMMIT DROP',
    "CREATE TEMP TABLE t(a serial PRIMARY KEY) ON COMMIT DELETE ROWS",
    "CREATE TEMP TABLE t(a serial PRIMARY KEY) ON COMMIT PRESERVE ROWS",
    "CREATE TABLE t(a int CHECK (a > 0), b text DEFAULT 'str') WITH (fillfactor=80)",
    "CREATE TABLE t(i int, j text) PARTITION BY HASH((i+1))",
    "CREATE TABLE t(i int, j text, PRIMARY KEY(i,j)) PARTITION BY RANGE (i,j)",
]
NEGATIVE = [
    "CREATE TABLE t(a serial CONSTRAINT t_a_seq UNIQUE)",
    "CREATE TABLE t(a serial, b int, CONSTRAINT d UNIQUE(a), CONSTRAINT d UNIQUE(b))",
    "CREATE TABLE t(a int CONSTRAINT d CHECK (a > 0), b int CONSTRAINT d UNIQUE)",
    "CREATE TABLE t(i int, j int GENERATED ALWAYS AS (i * 2) STORED) PARTITION BY HASH(j)",
    "CREATE TABLE t(i text GENERATED ALWAYS AS IDENTITY)",
    "CREATE TABLE t(i int GENERATED ALWAYS AS IDENTITY (INCREMENT 0))",
    "CREATE TABLE t(i int GENERATED ALWAYS AS IDENTITY DEFAULT 5)",
    "CREATE TABLE t(i int DEFAULT 'a')",
    "CREATE TABLE t(i int DEFAULT nextval('missing'))",
    "CREATE TABLE t(i int DEFAULT 1, j int, PRIMARY KEY(i)) PARTITION BY LIST(j)",
    "CREATE TABLE t(i int DEFAULT 1, j int UNIQUE) PARTITION BY HASH((i+1))",
    "CREATE TABLE t(i int DEFAULT 1) PARTITION BY HASH(missing)",
    "CREATE TABLE t(i int DEFAULT 1) PARTITION BY HASH(i missing_ops)",
    "CREATE TABLE t(i int DEFAULT 1) TABLESPACE absent_tablespace",
    "CREATE TABLE t(i int DEFAULT 1) INHERITS (parent)",
    "CREATE TABLE t(i int DEFAULT 1, LIKE parent)",
    "CREATE TABLE IF NOT EXISTS t(i serial)",
    "CREATE TABLE public.t(i serial)",
    "CREATE TABLE pg_class(i serial)",
    "CREATE TABLE t(i serial) ON COMMIT DROP",
    "CREATE TABLE t(i int DEFAULT 1, CHECK (i > 0) NO INHERIT) PARTITION BY HASH(i)",
    "CREATE TABLE t(i int DEFAULT 1) WITH (fillfactor=4)",
    "CREATE TABLE t(i int DEFAULT 1) PARTITION BY HASH(((i,j)::public.t))",
]
STATES = [
    "42P07", "42P07", "42710", "42P17", "22023", "22023", "42601", "22P02", "42P01",
    "0A000", "0A000", "42703", "42704", "42704", "42P01", "42P01", "00000", "00000",
    "00000", "42P16", "42P16", "22023", "42703",
]


def modes(binary, path, cases, rows, expanded, rejected):
    # Previous --checked sometimes used a separate expanded derivation.
    # Check those exact rows in both modes, including the old diagnostics.
    ordinary, results = [], []
    for case, row in zip(cases, rows, strict=True):
        i, q, f = case
        if i not in expanded and i not in rejected:
            ordinary.append(case)
            results.append(row)
            continue
        if i in expanded:
            prior = dict(assurance="executable", evidence="checker-acceptance", outputColumns=[],
                         profile="sqlean-expanded-v0", status="checked", typePrecision="family")
        else:
            prior = dict(assurance="executable", evidence="none", profile="sqlean-expanded-v0", status="rejected",
                         diagnostic=dict(code="expanded.rejected", message="invalid type declaration for 'i'"))
        for text in (q, f):
            for level, expected in [("checked", prior), ("contract", row)]:
                proc = subprocess.run([binary, "--assurance", level, "--schema", path], input=text,
                                      capture_output=True, text=True, timeout=30)
                require(proc.returncode == EXIT_CODES[expected["status"]] and not proc.stderr and
                        json.loads(proc.stdout) == expected, ("direct mode", i, level, proc))
    direct(binary, path, ordinary, results)


def grammar(binary, path, baseline):
    from check_definition_lookup_cli import TABLES, reviewed
    from check_standalone_placement_cli import GENERATED, generated
    from check_table_declaration_actions_cli import legacy_control

    rows = [(i, p["mode"], p["sql"]) for i, p in enumerate(probes() + probes(True)) if HEAD.match(p["sql"])]
    require(len(rows) == 310 and digest(rows) == "7efba21e8a68149bdd318725b59ccef04053cc98dd5e2db30f4a65be516129d5",
            "changed grammar witnesses")
    selected = []
    for i, mode, sql in rows:
        report = typed(binary, mode, sql, "--schema", path)
        for stmt in report.get("statements", []):
            if i == GENERATED and not baseline:
                generated(stmt["static"])
            else:
                require("tableRegistration" not in stmt["static"], ("unexpected generated registration", i))
            if "createTable" in stmt["ast"]:
                row = stmt["static"]
                if i in TABLES and not baseline:
                    row = reviewed(i, row)
                selected.append((i, stmt["canonical"], legacy_control(row)))
    # The standalone witness now includes the same-schema condition for
    # an explicitly qualified identity sequence. Its registration is unchanged.
    pin = ("942e21ed838ce663a9649b6a44af45c155a661727168c651c5eb62a562716e97" if baseline else
           "39492a8ae0f70b2b7b8fa46b49e80089e3656cedbdb6718c18279f1fc1315646")
    require(len(selected) == 246 and digest(selected) == pin, "changed generated table declarations")


def replay(args, db, path):
    sources = upstream()
    forms, rows = paired(args.binary, path, EMPTY, sources)
    cases = list(zip(UPSTREAM, sources, forms, strict=True))
    require(digest(cases) == PAIRS, "unreviewed source or canonical statement")
    require((forms, rows) == paired(args.binary, path, {"tables": []}, sources), "empty variable drift")
    if args.baseline:
        require(digest(rows) == BEFORE and all(
            r["status"] == "unsupported" and code(r) == "ddl_shape" for r in rows), "prior registration results")
        modes(args.binary, path, cases, rows, EXPANDED, set())
    else:
        require(digest([r["tableRegistration"] for r in rows]) == RESULT, "changed registrations")
        direct(args.binary, path, cases, rows)
    native = [native_pair(db, None if args.baseline else row, q, f)
              for (_, q, f), row in zip(cases, rows, strict=True)]
    counts = Counter(r[2] for r in native)
    persistence = Counter(r[1] for r in native)
    require(digest(native) == NATIVE and counts == {"p": 339, "r": 235} and
            persistence == {"p": 521, "t": 51, "u": 2}, (digest(native), counts, persistence))
    print("PostgreSQL 16.15 registrations", len(cases), "upstream pairs", counts, persistence)
    grammar(args.binary, path, args.baseline)
    print("Verified 246 table declarations in 310 generated inputs.")


def commit_actions(db, cases, rows):
    # Only run the three pinned, fixture-owned TEMP declarations. Check
    # that dropping the table removes its sequence and primary index too.
    from psycopg import sql
    for i, name, remaining in [(82, "Case", None), (83, "t", 0), (84, "t", 1)]:
        _, source, form = cases[i]
        reg = rows[i]["tableRegistration"]
        require(reg["table"]["name"] == name and len(reg["relations"]) == 3, (i, reg))
        target = sql.Identifier(name)
        for text in (source, form):
            with db.transaction():
                db.execute(text, prepare=True)
                db.execute(sql.SQL("INSERT INTO {} DEFAULT VALUES").format(target))
                require(db.execute(sql.SQL("SELECT count(*) FROM {}").format(target)).fetchone() == (1,), text)
            if remaining is not None:
                actual = db.execute("SELECT relname FROM pg_class WHERE relnamespace=pg_my_temp_schema()")
                require(sorted(n for n, in actual) == sorted(reg["relations"]), text)
                require(db.execute(sql.SQL("SELECT count(*) FROM {}").format(target)).fetchone() == (remaining,), text)
                db.execute(sql.SQL("DROP TABLE {}").format(target))
            require(db.execute(EMPTY_SCHEMA).fetchone() == (True,), ("retained objects", text))


def initial_table_history(row, state, rule):
    """Check the fresh verdict, then recover the pinned compact prerequisite."""
    from check_table_declaration_actions_cli import prior_report
    prior = prior_report(row)
    table = row["staticContract"]["target"][-1]
    proof = dict(table=table, rule=rule, sqlstate=None if state == "00000" else state)
    require(row["profile"] == "sqlean-pg16-initial-table-rules-v0.1" and row["externalConditions"]
            and row["priorDiagnostic"] == prior["diagnostic"] and code(prior) == "ddl_shape", row)
    if state == "00000":
        # The guarded serial declaration still allocates a sequence when absent.
        proof.update(columns=["i"], sequences=["t_i_seq"], indexOrder=[], references=[])
        require(table == "t" and row["status"] == "valid" and not row.get("catalogUnchanged", False)
                and row["evidence"] == "declarative-derivation" and code(row) is None, row)
    else:
        require(row["status"] == "invalid" and code(row) == "postgresql." + state
                and row["evidence"] == "none" and "outputCatalog" not in row, row)
    require(row["controlTable"] == proof, row)
    return prior


def previous_serial(row, name):
    """Public creation is possible even when the catalog has a namesake."""
    sequence = name + "_i_seq"
    proof = dict(rule="serial", sqlstate=None, table=name, namespace="public", columns=["i"], sequences=[sequence])
    require(row["status"] == "valid" and row["evidence"] == "declarative-derivation"
            and row["profile"] == "sqlean-pg16-table-storage-v0.1" and row["externalConditions"]
            and not row["catalogUnchanged"] and row["contextCommand"] == proof
            and row["priorDiagnostic"]["code"] == "environment_type", name)
    out = row["outputCatalog"]
    table, = out["tables"]
    col, = table["columns"]
    stored, = out["tableStorage"]["stored"]
    seq, = stored["properties"]["sequences"]
    require(table["name"] == name and table["schema"] == "public" and stored["id"] == ["public", name]
            and col["name"] == seq["column"] == "i" and not col["nullable"] and col["type"] == "INTEGER"
            and seq["name"] == sequence and seq["dependency"] == "a"
            and all(["public", n] in out["tableNamespace"]["relations"] for n in (name, sequence)), (name, seq))
    return dict(assurance=row["assurance"], diagnostic=row["priorDiagnostic"], evidence="none",
                profile="sqlean-pg16-table-ddl-v0.1", status="unsupported")


def controls(args, db, path):
    import psycopg

    sources = matrix() + EXTRAS + NEGATIVE
    forms, rows = paired(args.binary, path, EMPTY, sources)
    cases = [(i, q, f) for i, (q, f) in enumerate(zip(sources, forms, strict=True))]
    require(digest(list(zip(sources, forms, strict=True))) ==
            "0d24ef82b6aa41373fb7640d857978c4a49742dcc1e28949fee91e07a5fd0a9e", "unreviewed controls")
    boundary = ("692fc1049f5bfd0871b37d7090a61f66c9135521d13e3c90842aa916ce3cf828" if args.baseline else
                "d6bb2bd8d958dbfe1a506f831536e2a4ca44a0384cebf692943e9b0d8d2fdc1b")
    from check_table_declaration_actions_cli import legacy_control
    rules = {} if args.baseline else {2: "constraint-name", 12: "partition-opclass", 22: "row-field"}
    history = [initial_table_history(r, state, rules[i]) if i in rules else legacy_control(r, state)
               for i, (r, state) in enumerate(zip(rows[88:], STATES, strict=True))]
    if not args.baseline:
        for index, name in [(16, "t"), (18, "pg_class")]:
            require(STATES[index] == "00000", index)
            history[index] = previous_serial(rows[88 + index], name)
    require(digest(history) == boundary, "changed boundary controls")
    if args.baseline:
        require(digest(rows) == "71e2821cda9615cb10476609e49bc4bb7df3aac3f95adffe91d2274ea991ff4e",
                "changed prior controls")
    modes(args.binary, path, cases, rows, {73} if args.baseline else set(), {104, 106} if args.baseline else set())
    # For each strategy the admitted runs are the six non-serial
    # non-key cases and the supported bigint primary key default.
    for (i, q, f), row in zip(cases[:88], rows[:88], strict=True):
        admitted = not args.baseline and (i >= 72 or i % 24 in {0, 3, 6, 7, 15, 18, 21})
        if not admitted:
            require(row["status"] == "unsupported" and code(row) == "ddl_shape" and
                    "tableRegistration" not in row, (q, row))
        native_pair(db, row if admitted else None, q, f)
    if not args.baseline:
        commit_actions(db, cases, rows)
    for (i, q, f), state in zip(cases[88:], STATES, strict=True):
        if i == 105 and not args.baseline:
            from check_standalone_placement_cli import native_pair as placed_pair
            require(state == "00000" and q == "CREATE TABLE public.t(i serial)", (i, q))
            placed_pair(db, rows[i], q, f, "public")
            continue
        for sql in (q, f):
            require(HEAD.match(sql) and ";" not in sql.strip().removesuffix(";"), ("unexpected DDL", sql))
            try:
                with db.transaction(force_rollback=True):
                    db.execute(sql, prepare=True)
                actual = "00000"
            except psycopg.Error as exc:
                actual = exc.sqlstate
            require(state == actual and db.execute(EMPTY_SCHEMA).fetchone() == (True,), (i, sql, actual, state))
    table = dict(name="t_a_seq", columns=[dict(name="a", type="int")])
    for context in [None, {}, dict(tables=[], extra=True), dict(tables=[], rawModeVariables=["x"]),
                    dict(tables=[], tableStorage={}), dict(tables=[], tableNamespace={}),
                    dict(tables=[table]), dict(tables=[dict(table, schema="other")]),
                    dict(tables=[dict(table, exposeUnqualified=False)]), dict(tables=[dict(table, name="t")])]:
        _, reports = paired(args.binary, path, context, EXTRAS[:6])
        require(all(r.get("profile") != PROFILE and "tableRegistration" not in r for r in reports), context)
    print("Validated 72 combinations and 39 controls.")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--binary", type=Path, default=EXE)
    ap.add_argument("--local-bin", type=Path, required=True)
    ap.add_argument("--baseline", action="store_true")
    args = ap.parse_args()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "catalog.json"
        db.execute("CREATE TEMP TABLE warmup(); DROP TABLE warmup")
        controls(args, db, path)
        replay(args, db, path)


if __name__ == "__main__":
    main()
