#!/usr/bin/env python3
"""Replay PostgreSQL 16.15 table declarations with an explicit namespace and physical inventory."""
import argparse
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_create_population_cli import PHYSICAL, compare, relation_sql
from check_create_table_vendored_contract_cli import CASTS, CLASSES, report, verify_inventory
from check_fixture_table_defaults_cli import reviewed
from check_initial_database_transitions_cli import local_cluster
from check_initial_table_inputs_cli import CASES, GUARDS, assumptions
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_table_ddl_cli import PROFILE, SNAPSHOT, START, observed_shape
from table_creation_catalog import NAMESPACE_SQL

REVIEWED = "970c36ece925b5d05b092ad02d173ceffb9c5975fe8179f4e8bdae1158ed7da1"
OBSERVATIONS = "8edf532c792cff67e21b1e64392363ddceebb5b16f12d5ee606f85f0562a7e12"
GENERATED = (
    "a integer, g integer GENERATED ALWAYS AS (a + (1 / 0)) STORED",
    "a integer, g integer GENERATED ALWAYS AS (2147483647 + 1) STORED",
    "a integer, g integer GENERATED ALWAYS AS (g + 1) STORED",
    "a integer, g integer GENERATED ALWAYS AS (a) STORED, h integer GENERATED ALWAYS AS (g + a) STORED",
    "g integer GENERATED ALWAYS AS (8 % 0) STORED",
    "g integer GENERATED ALWAYS AS (50000 * 50000) STORED",
    "g integer GENERATED ALWAYS AS (g + (1/0)) STORED",
    "g integer GENERATED ALWAYS AS (a + (2147483647 + 1)) STORED, a integer",
    "a integer, g integer GENERATED ALWAYS AS (a / 0) STORED",
    "a integer, g integer GENERATED ALWAYS AS ((-2147483648) / (-1)) STORED",
    "a integer, g integer GENERATED ALWAYS AS (a + 0) STORED",
    "g integer GENERATED ALWAYS AS (1/0) STORED, h integer GENERATED ALWAYS AS (h + 1) STORED",
    "g integer GENERATED ALWAYS AS (h) STORED, h integer GENERATED ALWAYS AS (1/0) STORED",
    "g integer GENERATED ALWAYS AS (2147483647+1) STORED, h integer GENERATED ALWAYS AS (1/0) STORED",
)
PARENT = "CREATE TABLE parent(a int, b inet, x int, y inet, "
FOREIGN = ", FOREIGN KEY(y,x) REFERENCES parent(b,a)) PARTITION BY HASH (a)"
TWO_CANDIDATES = PARENT + "UNIQUE(a,b), UNIQUE(b,a)" + FOREIGN
KEYS = (
    PARENT + "UNIQUE(a,b) DEFERRABLE" + FOREIGN,
    TWO_CANDIDATES,
    PARENT + "UNIQUE(a,b)" + FOREIGN,
    PARENT + "UNIQUE(a,b) DEFERRABLE, UNIQUE(b,a)" + FOREIGN,
    PARENT + "UNIQUE(a,b), UNIQUE(b,a) DEFERRABLE" + FOREIGN,
    PARENT + "UNIQUE(a,b) DEFERRABLE, UNIQUE(b,a) DEFERRABLE" + FOREIGN,
    PARENT + "PRIMARY KEY(a)" + FOREIGN,
    "CREATE TABLE parent(a int, b int REFERENCES parent)",
    "CREATE TABLE parent(a int, b int REFERENCES parent(a))",
    "CREATE TABLE parent(a int UNIQUE, b int REFERENCES parent)",
    "CREATE TABLE parent(a int, b int, x int, UNIQUE(a,b), FOREIGN KEY(x) REFERENCES parent(a))",
    "CREATE TABLE parent(a int, b int, UNIQUE(a) DEFERRABLE, FOREIGN KEY(b) REFERENCES parent(a))",
    "CREATE TABLE parent(a int, b int, PRIMARY KEY(a) DEFERRABLE, FOREIGN KEY(b) REFERENCES parent)",
    "CREATE TABLE parent(a int, b int, PRIMARY KEY(a), FOREIGN KEY(b) REFERENCES parent)",
)
EXTRA = (
    "CREATE TABLE t(a text CHECK(char_length(a) > 0))",
    "CREATE TABLE t(a integer CHECK(char_length(a) > 0))",
    "CREATE TABLE t(a int DEFAULT length(3))",
    "CREATE TABLE t(a text DEFAULT unknown_area.unknown_text('a', 3))",
    "CREATE TABLE t(a int CHECK (lower(a) > 2))",
    "CREATE TABLE t(k bool DEFAULT NULL CHECK(k))",
)

BOOLEAN_CASES = (
    "CREATE TABLE flags (ready boolean CHECK(NOT ready))",
    "CREATE TABLE flags (ready boolean, enabled boolean, CHECK(ready AND NOT enabled))",
    "CREATE TABLE flags (ready boolean, enabled boolean, CHECK(ready OR enabled))",
    "CREATE TABLE flags (ready boolean, enabled boolean, CHECK(ready IS TRUE AND enabled IS NOT FALSE))",
    "CREATE TABLE flags (ready boolean, enabled boolean, CHECK(ready IS UNKNOWN OR NOT enabled))",
    "CREATE TABLE flags (ready boolean, enabled boolean, CHECK(ready OR enabled OR NOT ready))",
    "CREATE TABLE flags (value int CHECK(value))",
    "CREATE TABLE flags (value int CHECK(value IS TRUE))",
    "CREATE TABLE flags (value text CHECK(value IS NOT FALSE))",
    "CREATE TABLE flags (value int CHECK(NOT value))",
    "CREATE TABLE flags (value int CHECK(unbound_value))",
    "CREATE TABLE flags (value boolean CHECK(unbound_value IS FALSE))",
    "CREATE TABLE flags (value boolean CHECK(NOT unbound_value))",
)


def sources():
    for sql, _ in CASES + GUARDS:
        yield sql
    for definition in GENERATED:
        yield f"CREATE TABLE gen_expr ({definition})"
    yield from KEYS
    for persistence in ("", "TEMP ", "UNLOGGED "):
        for method in ("LIST", "RANGE", "HASH"):
            for ty in ("json", "bit(3)", "bit varying(5)", "jsonb"):
                yield f"CREATE {persistence}TABLE parent(id {ty}) PARTITION BY {method} (id)"
    yield from EXTRA
    for negate in ("", "NOT "):
        for value in ("TRUE", "FALSE", "UNKNOWN"):
            yield f"CREATE TABLE flags (ready boolean CHECK (ready IS {negate}{value}))"
    yield from BOOLEAN_CASES


def snapshot(conn):
    assumptions(conn)
    verify_inventory(*[[row for row, in conn.execute(sql)] for sql in (CASTS, CLASSES)])
    # Resolve the backend's actual temporary namespace before every rollback.
    conn.execute("CREATE TEMP TABLE warm(); DROP TABLE warm")
    namespace = conn.execute(NAMESPACE_SQL).fetchone()[0]
    storage = conn.execute(PHYSICAL).fetchone()[0]
    extra = [name for name, in conn.execute("SELECT DISTINCT proname FROM pg_proc WHERE oid>=16384")]
    require(storage["builtinNamespace"] and namespace["creationSchema"] == "public" and not extra,
            "the explicit test needs the initial public schema and stock routines")
    storage.update(builtinCasts=True, builtinOpclasses=True, additionalRoutines=extra)
    return dict(tables=[], tableStorage=storage, tableNamespace=namespace)


def observe(conn, sql):
    import psycopg
    with conn.transaction(force_rollback=True):
        try:
            conn.execute(sql)
        except psycopg.Error as exc:
            return (exc.sqlstate, exc.diag.source_function), None
        relations = conn.execute(relation_sql(include_public=True)).fetchone()[0]
        names = conn.execute(NAMESPACE_SQL).fetchone()[0]
        defaults = dict(conn.execute("""
            SELECT a.attname,pg_get_expr(d.adbin,r.oid)
            FROM pg_class r JOIN pg_attribute a ON a.attrelid=r.oid
              JOIN pg_attrdef d ON d.adrelid=r.oid AND d.adnum=a.attnum
            WHERE (r.relnamespace='public'::regnamespace OR r.relnamespace=pg_my_temp_schema())
              AND r.relkind IN ('r','p') AND a.attnum>0 AND a.attgenerated=''
        """).fetchall())
        return ("00000", None), (relations, names, defaults)


def check(result, observation, canonical, multiple, checked):
    (code, _), effect = observation
    if multiple:
        # The supplied state cannot determine which of two eligible
        # immediate indexes PostgreSQL visits first in OID order.
        require(code == "00000" and result["status"] == "unsupported" and "outputCatalog" not in result,
                (canonical, result))
        return
    ok, bad = ("checked", "rejected") if checked else ("valid", "invalid")
    require(result["profile"] == "sqlean-pg16-table-storage-v0.1", (canonical, result))
    if code != "00000":
        require(result["status"] == bad and result["diagnostic"]["code"] == "postgresql." + code and
                result["refutation"] == "table-storage-derivation" and "outputCatalog" not in result,
                (canonical, code, result))
        if result.get("declarationFailure"):
            require(any("pg_cast" in x for x in result["externalConditions"]), result)
        return
    require(result["status"] == ok and not result["catalogUnchanged"], (canonical, result))
    catalog = result["outputCatalog"]
    relations, names, defaults = effect
    compare(catalog, relations, names)
    table, = catalog["tables"]
    written = {c["name"]: c["default"] for c in table["columns"] if "default" in c}
    require(written.keys() == defaults.keys() and catalog["tableStorage"]["builtinCasts"], canonical)
    for name, expression in written.items():
        require(expression == canonical.split(" DEFAULT ", 1)[1].removesuffix(");"), canonical)
        value = expression.split("'")[1]
        expected = f"length('{value}'::text)" if "length" in expression else f"('{value}'::{table['name']}).{name}"
        require(defaults[name] == expected, (canonical, expected, defaults[name]))


def variants(binary, path, state, pairs):
    # These facts remain independent. Missing casts, added candidates,
    # and earlier visible types each defeat the corresponding negative proof.
    tests = (
        (EXTRA[1], "tableStorage", "builtinCasts", None),
        (EXTRA[1], "tableStorage", "additionalRoutines", "char_length"),
        (EXTRA[2], "tableNamespace", "types", ["public", "length"]),
        (EXTRA[3], "tableStorage", "schemas", "unknown_area"),
        ("CREATE TABLE flags(v int DEFAULT ('(1)'::flags).other)", "tableStorage", "additionalRoutines", "other"),
        ("CREATE TABLE flags (value int CHECK(value IS TRUE))", "tableStorage", "builtinCasts", None),
        ("CREATE TABLE parent(id json) PARTITION BY LIST (id)", "tableStorage", "builtinOpclasses", None),
        ("CREATE TEMP TABLE parent(id bit(3)) PARTITION BY HASH (id)", "tableStorage", "builtinCasts", None),
        ("CREATE TABLE flags(v int DEFAULT ('(x)'::flags).v)", "tableNamespace", "types",
         [state["tableStorage"]["tempSchema"], "flags"]),
        ("CREATE TABLE modifier_t(a custom_typmod('label'))", "tableNamespace", "types",
         ["public", "custom_typmod"]),
    )
    by_source = dict(pairs)
    for sql, section, field, value in tests:
        modified = deepcopy(state)
        if value is None:
            del modified[section][field]
        else:
            modified[section][field].append(value)
        path.write_text(json.dumps(modified))
        for text in (sql, by_source[sql]):
            for tier in ("contract", "checked"):
                result = report(binary, text, path, tier)
                require(result["status"] == "unsupported" and "outputCatalog" not in result, (text, field, result))


# The index names in this family are part of the observed output. Derive
# the input order separately from pg_index, without consulting the FK.
ORDERED_KEYS = (
    TWO_CANDIDATES,
    PARENT + "UNIQUE(b,a), UNIQUE(a,b)" + FOREIGN,
    PARENT + "UNIQUE(a), UNIQUE(a,b), UNIQUE(b,a)" + FOREIGN,
    PARENT + "CONSTRAINT z_last UNIQUE(a,b), CONSTRAINT a_first UNIQUE(b,a)" + FOREIGN,
    PARENT + "UNIQUE(a,b) INCLUDE(x), UNIQUE(b,a)" + FOREIGN,
    PARENT + "UNIQUE(b,a), PRIMARY KEY(a,b)" + FOREIGN,
    "CREATE TABLE node(a int, b int, x int, y int, UNIQUE(a,b), UNIQUE(b,a), "
    "FOREIGN KEY(x,y) REFERENCES node(b,a))",
    "CREATE TABLE triple(a int, b int, c int, x int, y int, z int, UNIQUE(c,a,b) DEFERRABLE, "
    "UNIQUE(b,c,a), UNIQUE(a,c,b), FOREIGN KEY(x,y,z) REFERENCES triple(a,b,c))",
    "CREATE TABLE paired(a int, b int, x int, y int, UNIQUE(a,b), UNIQUE(b,a), "
    "UNIQUE(x,y), UNIQUE(y,x), FOREIGN KEY(x,y) REFERENCES paired(a,b), "
    "FOREIGN KEY(a,b) REFERENCES paired(x,y))",
)
ORDER_REVIEWED = "35a1bec7cf3092288e4eabd6cda059ad88adf9fc5a2e9652984e6716d4c8c8dc"
ORDER_INPUT = """
SELECT tab.relname,ns.nspname,idx.relname,i.indexrelid::bigint
FROM pg_index i JOIN pg_class idx ON idx.oid=i.indexrelid
JOIN pg_class tab ON tab.oid=i.indrelid JOIN pg_namespace ns ON ns.oid=tab.relnamespace
WHERE ns.nspname='public' AND i.indisunique AND i.indisvalid
  AND i.indexprs IS NULL AND i.indpred IS NULL
ORDER BY i.indexrelid
"""


def inspect_order(conn, sql):
    with conn.transaction(force_rollback=True):
        conn.execute(sql)
        rows = conn.execute(ORDER_INPUT).fetchall()
        target, = {(schema, table) for table, schema, _, _ in rows}
        entries = [[name, oid] for _, _, name, oid in rows]
        require(len(entries) >= 2 and len(dict(entries)) == len(entries), rows)
        premise = dict(target=list(target), entries=entries)
        relations = conn.execute(relation_sql(include_public=True)).fetchone()[0]
        namespace = conn.execute(NAMESPACE_SQL).fetchone()[0]
        return premise, relations, namespace


def ordered_report(binary, path, state, text, tier, order):
    storage = dict(state["tableStorage"])
    if order is not None:
        storage["indexOidOrder"] = order
    path.write_text(json.dumps(dict(state, tableStorage=storage)))
    return report(binary, text, path, tier)


def ordered_effect(result, tier):
    require(result["status"] == ("checked" if tier == "checked" else "valid") and
            result["profile"] == "sqlean-pg16-table-storage-v0.1" and
            any("tableStorage.indexOidOrder" in item for item in result["externalConditions"]), result)
    out = result["outputCatalog"]
    require("indexOidOrder" not in out["tableStorage"], "stale OID premise in successor")
    return out


def ordered_controls(conn, binary, path, state):
    pairs = reviewed(binary, ORDERED_KEYS, ORDER_REVIEWED)
    for index, forms in enumerate(pairs):
        for text in forms:
            premise, relations, namespace = inspect_order(conn, text)
            entries = premise["entries"]
            if index < 2:
                names = ["parent_a_b_key", "parent_b_a_key"]
                require([k for k, _ in entries] == (names if index == 0 else names[::-1]), (text, entries))
            for tier in ("contract", "checked"):
                def derive(order):
                    return ordered_report(binary, path, state, text, tier, order)
                missing = derive(None)
                require(missing["status"] == "unsupported" and "outputCatalog" not in missing, (text, missing))
                # A reversed JSON array with identical name/OID pairs must
                # select the same index as the native order.
                actual = ordered_effect(derive(premise), tier)
                compare(actual, relations, namespace)
                reversed_input = dict(premise, entries=entries[::-1])
                require(ordered_effect(derive(reversed_input), tier) == actual, text)
                if index != 0:
                    continue
                first, second = entries
                # Swapping the *assigned* OIDs changes the hypothesis.
                # The second SQL definition independently realizes that
                # relative order on PG16.15 with a fresh set of OIDs.
                opposite = dict(premise, entries=[[first[0], second[1]], [second[0], first[1]]])
                changed = ordered_effect(derive(opposite), tier)
                expected = deepcopy(actual)
                stored, = expected["tableStorage"]["stored"]
                fk, = [c["foreignKey"] for c in stored["properties"]["constraints"] if c["kind"] == "f"]
                require(fk["referencedIndex"] == first[0], (text, fk))
                fk["referencedIndex"] = second[0]
                require(changed == expected, "only the selected supporting index should change")
                for stale in (
                        dict(premise, target=["public", "other"]),
                        dict(premise, target=["other", "parent"]),
                        dict(premise, entries=[]),
                        dict(premise, entries=[first]),
                        dict(premise, entries=[first, ["stale", second[1]]]),
                        dict(premise, entries=[first, [first[0], second[1]]]),
                        dict(premise, entries=[first, [second[0], first[1]]]),
                        dict(premise, entries=[first, [second[0], 0]]),
                        dict(premise, entries=[first, [second[0], 16383]]),
                        dict(premise, entries=[first, [second[0], 4294967296]]),
                        dict(premise, entries=entries + [["extra", second[1] + 1]])):
                    unknown = derive(stale)
                    require(unknown["status"] == "unsupported" and "outputCatalog" not in unknown,
                            (stale, unknown))
    require(conn.execute(NAMESPACE_SQL).fetchone()[0] == state["tableNamespace"], "index fixture residue")


# A distinct projection, including NULLs, is sufficient to test a plain
# single-column bound. Each program starts with a registered default leaf.
FALLBACK = "CREATE TABLE fallback PARTITION OF p DEFAULT"
NEEDS_SCAN = "CREATE TABLE needs_scan PARTITION OF p FOR VALUES FROM (12) TO (20)"
BELOW_ZERO = "CREATE TABLE below_zero PARTITION OF p FOR VALUES FROM (MINVALUE) TO (0)"
ABOVE = "CREATE TABLE above PARTITION OF p FOR VALUES FROM (10) TO (MAXVALUE)"
EXPLICIT_LIST = "CREATE TABLE explicit_list PARTITION OF p FOR VALUES IN (3,NULL,5,3)"
REQUIRED = "CREATE TABLE required_key PARTITION OF p FOR VALUES IN (3)"
SCAN_PROGRAMS = (
    (("CREATE TABLE p (k int, label text NOT NULL) PARTITION BY RANGE(k)",
      "CREATE TABLE existing PARTITION OF p FOR VALUES FROM (0) TO (10)", FALLBACK),
     ((NEEDS_SCAN, (), "00000"),
      (NEEDS_SCAN, (None, -2147483648, 10, 11, 20, 2147483647), "00000"),
      (NEEDS_SCAN, (12,), "23514"),
      (NEEDS_SCAN, (None, 19, 19), "23514"),
      (BELOW_ZERO, (None, 10), "00000"),
      (BELOW_ZERO, (-2147483648,), "23514"),
      (ABOVE, (None, -1, -1), "00000"),
      (ABOVE, (2147483647,), "23514"),
      ("CREATE TABLE overlap PARTITION OF p FOR VALUES FROM (5) TO (15)", (12,), "42P17"))),
    (("CREATE TABLE p (label text NOT NULL, k int) PARTITION BY LIST(k)",
      "CREATE TABLE existing PARTITION OF p FOR VALUES IN (1,2)", FALLBACK),
     ((EXPLICIT_LIST, (), "00000"),
      (EXPLICIT_LIST, (0, 4, 4, 6), "00000"),
      (EXPLICIT_LIST, (None,), "23514"),
      (EXPLICIT_LIST, (3, 4), "23514"),
      (EXPLICIT_LIST, (5,), "23514"),
      ("CREATE TABLE just_null PARTITION OF p FOR VALUES IN (NULL)", (0, 8), "00000"),
      ("CREATE TABLE just_null PARTITION OF p FOR VALUES IN (NULL)", (None,), "23514"))),
    (("CREATE TABLE p (label text, k int NOT NULL) PARTITION BY LIST(k)",
      "CREATE TABLE existing PARTITION OF p FOR VALUES IN (1,2)", FALLBACK),
     ((REQUIRED, (), "00000"), (REQUIRED, (3,), "23514"), (REQUIRED, (4,), "00000"))),
)
SCAN_REVIEWED = "05a93e0ed36fda0b88fbe62a875b63e2e0065720c30606fa8d3c515606772f87"


def scan_sources():
    for setup, cases in SCAN_PROGRAMS:
        yield from setup
        yield from (sql for sql, _, _ in cases)


def scan_input(before, keys):
    premise = dict(parent=["public", "p"], partition=["public", "fallback"], column="k", values=keys)
    return dict(before, tableStorage=dict(before["tableStorage"], defaultPartitionKeys=premise))


def scan_variants(base, required):
    for key, value in (("parent", ["public", "other"]), ("partition", ["public", "existing"]),
                       ("column", "label"), ("values", [1]), ("values", [11, 11]),
                       ("values", [-2147483649]), ("values", [2147483648])):
        changed = deepcopy(base)
        changed["tableStorage"]["defaultPartitionKeys"][key] = value
        yield changed
    if required:
        yield scan_input(base, [None])
    else:
        changed = deepcopy(base)
        root, = [t for t in changed["tables"] if t["name"] == "p"]
        root["uniqueKeys"] = [["k"]]
        yield changed
        for name, mutate in (
                ("p", lambda p: p["partition"][1][0].update(operatorClass="int8_ops")),
                ("p", lambda p: p["partition"][1][0].update(expression=["var", "1"])),
                ("fallback", lambda p: p.update(partition=["list", []])),
                ("existing", lambda p: p["bound"].update(upperLimit=-1)),
                ("fallback", lambda p: p.update(options=["fillfactor=80"]))):
            changed = deepcopy(base)
            entry, = [t for t in changed["tableStorage"]["stored"] if t["id"] == ["public", name]]
            mutate(entry["properties"])
            yield changed


def scan_observation(conn, text, rows):
    import psycopg
    with conn.transaction(force_rollback=True):
        for value in rows:
            conn.execute("INSERT INTO p (k,label) VALUES (%s, 'test')", (value,))
        keys = [v for v, in conn.execute("SELECT DISTINCT k FROM ONLY fallback ORDER BY k")]
        require(set(keys) == set(rows), ("row routed outside the default", keys, rows))
        try:
            conn.execute(text)
        except psycopg.Error as exc:
            return keys, exc.sqlstate, exc.diag.source_function, None
        return keys, "00000", None, (conn.execute(relation_sql(include_public=True)).fetchone()[0],
                                    conn.execute(NAMESPACE_SQL).fetchone()[0])


def check_scan(result, code, observed, tier):
    ok, bad = ("checked", "rejected") if tier == "checked" else ("valid", "invalid")
    require(result["profile"] == "sqlean-pg16-table-storage-v0.1", result)
    if code != "42P17":
        require(any("tableStorage.defaultPartitionKeys" in c for c in result["externalConditions"]), result)
    if code == "00000":
        require(result["status"] == ok and "defaultPartitionKeys" not in result["outputCatalog"]["tableStorage"],
                result)
        compare(result["outputCatalog"], *observed)
    else:
        require(result["status"] == bad and result["diagnostic"]["code"] == "postgresql." + code and
                result["refutation"] == "table-storage-derivation" and "outputCatalog" not in result, result)


def scan_controls(conn, binary, path, state):
    forms = dict(reviewed(binary, dict.fromkeys(scan_sources()), SCAN_REVIEWED))
    for setup, cases in SCAN_PROGRAMS:
        for canonical in (False, True):
            with conn.transaction(force_rollback=True):
                before = state
                for query in setup:
                    text = forms[query] if canonical else query
                    path.write_text(json.dumps(before))
                    result = report(binary, text, path)
                    require(result["status"] == "valid", (text, result))
                    before = result["outputCatalog"]
                    conn.execute(text)
                    compare(before, conn.execute(relation_sql(include_public=True)).fetchone()[0],
                            conn.execute(NAMESPACE_SQL).fetchone()[0])
                for query, values, expected in cases:
                    text = forms[query] if canonical else query
                    keys, code, stage, observed = scan_observation(conn, text, values)
                    require(code == expected and (code != "23514" or stage == "check_default_partition_contents"),
                            (text, values, code, stage))
                    supplied = scan_input(before, keys)
                    for tier in ("contract", "checked"):
                        if code != "42P17":
                            path.write_text(json.dumps(before))
                            missing = report(binary, text, path, tier)
                            require(missing["status"] == "unsupported" and "outputCatalog" not in missing,
                                    (text, missing))
                        path.write_text(json.dumps(supplied))
                        check_scan(report(binary, text, path, tier), code, observed, tier)
                        if values or query not in (NEEDS_SCAN, REQUIRED):
                            continue
                        for modified in scan_variants(supplied, query == REQUIRED):
                            path.write_text(json.dumps(modified))
                            refused = report(binary, text, path, tier)
                            require(refused["status"] == "unsupported" and "outputCatalog" not in refused,
                                    (text, refused))
    require(conn.execute(NAMESPACE_SQL).fetchone()[0] == state["tableNamespace"], "partition fixture residue")


# Expected identity defaults are in target-column order. UPDATE uses one
# template no matter how many rows are updated. DELETE has no assignments.
IDENTITY = "CREATE TABLE ids (id integer GENERATED ALWAYS AS IDENTITY, note text)"
FLEX = ("CREATE TABLE flex (note text, gen smallint GENERATED BY DEFAULT AS IDENTITY "
        "(START WITH 4 INCREMENT BY 2), flag boolean)")
BOTH = ("CREATE TABLE dual (a bigint GENERATED ALWAYS AS IDENTITY, "
        "b smallint GENERATED BY DEFAULT AS IDENTITY, content text)")
FURTHER = "CREATE TABLE further (autoid int GENERATED ALWAYS AS IDENTITY, required bigint NOT NULL, spare int, label text)"
IDENTITY_WRITES = (
    (FURTHER, "further", ()),
    # Source, Parse/Describe SQLSTATE, defaults, executed rows or execution SQLSTATE.
    (IDENTITY, "ids", (
        ("INSERT INTO ids VALUES (7,'bad')", "428C9", None, None),
        ("UPDATE ids SET id=7", "428C9", None, None),
        ("INSERT INTO ids (note) VALUES ('ok')", "00000", [["id"]], [(1, "ok")]),
        ("DELETE FROM ids", "00000", [], []),
        ("INSERT INTO ids DEFAULT VALUES", "00000", [["id"]], [(1, None)]),
        ("INSERT INTO ids (note,id) VALUES ('abc', NULL)", "428C9", None, None),
        ("INSERT INTO ids VALUES (DEFAULT,'x'),(DEFAULT,'y')", "00000", [["id"], ["id"]], [(1, "x"), (2, "y")]),
        ("INSERT INTO ids VALUES (DEFAULT,'x'),(3,'y')", "428C9", None, None),
        ("INSERT INTO ids OVERRIDING SYSTEM VALUE VALUES (8,'x'),(DEFAULT,'y')",
         "00000", [[], ["id"]], [(8, "x"), (1, "y")]),
        ("INSERT INTO ids OVERRIDING USER VALUE VALUES (8,'x'),(9,'y')",
         "00000", [["id"], ["id"]], [(1, "x"), (2, "y")]),
        ("INSERT INTO public.ids (id) OVERRIDING USER VALUE VALUES (NULL)", "00000", [["id"]], [(1, None)]),
        ("INSERT INTO ids (id) OVERRIDING SYSTEM VALUE VALUES (NULL)", "00000", [[]], "23502"),
        ("UPDATE ids SET id=DEFAULT", "00000", [["id"]], [(2, None)]),
        ("UPDATE public.ids SET note='changed'", "00000", [[]], [(1, "changed")]),
        ("UPDATE ids SET note='change', id=NULL", "428C9", None, None),
    )),
    (FLEX, "flex", (
        ("INSERT INTO flex VALUES ('only')", "00000", [["gen"]], [("only", 4, None)]),
        ("INSERT INTO flex VALUES ('x',7,true),('y',DEFAULT,false)",
         "00000", [[], ["gen"]], [("x", 7, True), ("y", 4, False)]),
        ("INSERT INTO flex (gen) VALUES (-32768),(32767)", "00000", [[], []],
         [(None, -32768, None), (None, 32767, None)]),
        ("INSERT INTO flex (gen) OVERRIDING USER VALUE VALUES (8),(10)",
         "00000", [["gen"], ["gen"]], [(None, 4, None), (None, 6, None)]),
        ("INSERT INTO flex (gen) VALUES (NULL)", "00000", [[]], "23502"),
        ("UPDATE flex SET gen=42, flag=true", "00000", [[]], [(None, 42, True)]),
        ("UPDATE flex SET gen=DEFAULT", "00000", [["gen"]], [(None, 6, None)]),
        ("DELETE FROM public.flex", "00000", [], []),
    )),
    (BOTH, "dual", (
        ("INSERT INTO dual DEFAULT VALUES", "00000", [["a", "b"]], [(1, 1, None)]),
        ("INSERT INTO dual(b,a) VALUES (12,DEFAULT)", "00000", [["a"]], [(1, 12, None)]),
        ("INSERT INTO dual VALUES (9,8,'x')", "428C9", None, None),
        ("INSERT INTO dual OVERRIDING USER VALUE VALUES (9,8,'x')", "00000", [["a", "b"]], [(1, 1, "x")]),
        ("INSERT INTO dual OVERRIDING SYSTEM VALUE VALUES (9,8,'x')", "00000", [[]], [(9, 8, "x")]),
        ("UPDATE dual SET b=DEFAULT, a=DEFAULT", "00000", [["a", "b"]], [(2, 2, None)]),
    )),
)
IDENTITY_DDL = (
    (IDENTITY, "ALTER TABLE ids DROP COLUMN id", "00000", True),
    (IDENTITY, "DROP TABLE ids", "00000", True),
    (IDENTITY, "ALTER TABLE ids DROP COLUMN note RESTRICT", "00000", True),
    (IDENTITY, "ALTER TABLE ids DROP COLUMN missing", "42703", None),
    (IDENTITY, "ALTER TABLE ids DROP COLUMN IF EXISTS missing", "00000", False),
    (FLEX, "ALTER TABLE flex DROP COLUMN gen", "00000", True),
    (FLEX, "DROP TABLE IF EXISTS flex RESTRICT", "00000", True),
    (BOTH, "ALTER TABLE dual DROP COLUMN a", "00000", True),
    (BOTH, "ALTER TABLE dual DROP COLUMN b", "00000", True),
    (BOTH, "DROP TABLE dual", "00000", True),
    (IDENTITY, "ALTER TABLE ids ALTER COLUMN id SET GENERATED BY DEFAULT", "00000", True),
    (IDENTITY, "ALTER TABLE ids ALTER COLUMN id SET GENERATED ALWAYS", "00000", False),
    (IDENTITY, "ALTER TABLE ids ALTER COLUMN id DROP IDENTITY", "00000", True),
    (IDENTITY, "ALTER TABLE ids ALTER COLUMN note SET GENERATED ALWAYS", "55000", None),
    (IDENTITY, "ALTER TABLE ids ALTER COLUMN note DROP IDENTITY", "55000", None),
    (IDENTITY, "ALTER TABLE ids ALTER COLUMN note DROP IDENTITY IF EXISTS", "00000", False),
    (IDENTITY, "ALTER TABLE ids ALTER COLUMN missing DROP IDENTITY IF EXISTS", "42703", None),
    (IDENTITY, "ALTER TABLE ids ALTER COLUMN missing SET GENERATED BY DEFAULT", "42703", None),
    (IDENTITY, "ALTER TABLE ids ALTER COLUMN id DROP NOT NULL", "42601", None),
    (IDENTITY, "ALTER TABLE ids ALTER COLUMN id SET NOT NULL", "00000", False),
    (IDENTITY, "ALTER TABLE ids ALTER COLUMN id SET DEFAULT 7", "42601", None),
    (IDENTITY, "ALTER TABLE ids ALTER COLUMN id DROP DEFAULT", "42601", None),
    (IDENTITY, "ALTER TABLE ids ALTER COLUMN note DROP NOT NULL", "00000", False),
    (IDENTITY, "ALTER TABLE ids RENAME COLUMN note TO label", "00000", True),
    (IDENTITY, "ALTER TABLE ids RENAME COLUMN id TO fresh", "00000", True),
    (IDENTITY, "ALTER TABLE ids RENAME COLUMN id TO note", "42701", None),
    (IDENTITY, "ALTER TABLE ids RENAME COLUMN missing TO fresh", "42703", None),
    (IDENTITY, "DROP TABLE ids_id_seq", "42809", None),
    (IDENTITY, "DROP TABLE IF EXISTS ids_id_seq", "42809", None),
    (IDENTITY, "DROP TABLE no_such_heap", "42P01", None),
    (IDENTITY, "DROP TABLE IF EXISTS no_such_heap", "00000", False),
    (IDENTITY, "ALTER TABLE no_such_heap DROP COLUMN x", "42P01", None),
    (IDENTITY, "ALTER TABLE ids_id_seq DROP COLUMN x", "42809", None),
    (IDENTITY, "ALTER TABLE ids ALTER COLUMN missing SET NOT NULL", "42703", None),
    (IDENTITY, "ALTER TABLE ids DROP COLUMN xmin", "0A000", None),
    (FLEX, "ALTER TABLE flex ALTER COLUMN gen SET GENERATED ALWAYS", "00000", True),
    (FLEX, "ALTER TABLE flex ALTER COLUMN gen DROP IDENTITY", "00000", True),
    (BOTH, "ALTER TABLE public.dual ALTER COLUMN a DROP IDENTITY", "00000", True),
    (BOTH, "ALTER TABLE dual ALTER COLUMN b DROP IDENTITY", "00000", True),
    (FURTHER, "ALTER TABLE further ALTER COLUMN autoid ADD GENERATED BY DEFAULT AS IDENTITY", "55000", None),
    (FURTHER, "ALTER TABLE further ALTER COLUMN required ADD GENERATED BY DEFAULT AS IDENTITY", "00000", True),
    (FURTHER, "ALTER TABLE further ALTER COLUMN required ADD GENERATED ALWAYS AS IDENTITY", "00000", True),
    (FURTHER, "ALTER TABLE further ALTER COLUMN spare ADD GENERATED ALWAYS AS IDENTITY", "55000", None),
    (FURTHER, "ALTER TABLE further ALTER COLUMN label ADD GENERATED ALWAYS AS IDENTITY", "22023", None),
    (FURTHER, "ALTER TABLE further ALTER COLUMN missing ADD GENERATED BY DEFAULT AS IDENTITY", "42703", None),
    (FURTHER, "ALTER TABLE further ALTER COLUMN required DROP NOT NULL", "00000", True),
    (FURTHER, "ALTER TABLE further ALTER COLUMN required SET NOT NULL", "00000", False),
)
IDENTITY_CHAIN = (
    ("ALTER TABLE ids ALTER COLUMN id SET GENERATED BY DEFAULT", "00000", None, None),
    ("INSERT INTO ids VALUES (7,'bad')", "00000", [[]], [(7, "bad")]),
    ("ALTER TABLE ids RENAME COLUMN id TO fresh", "00000", None, None),
    ("INSERT INTO ids DEFAULT VALUES", "00000", [["fresh"]], [(1, None)]),
    ("ALTER TABLE ids ALTER COLUMN fresh SET GENERATED ALWAYS", "00000", None, None),
    ("INSERT INTO ids VALUES (7,'bad')", "428C9", None, None),
    ("ALTER TABLE ids ALTER COLUMN fresh DROP IDENTITY", "00000", None, None),
    ("ALTER TABLE ids ALTER COLUMN fresh ADD GENERATED ALWAYS AS IDENTITY", "00000", None, None),
    ("INSERT INTO ids DEFAULT VALUES", "00000", [["fresh"]], [(1, None)]),
    ("DROP TABLE ids", "00000", None, None),
)
IDENTITY_DEFERRED = (
    "INSERT INTO ids (id) VALUES ('bad')", "UPDATE ids SET id=7 WHERE false",
    "INSERT INTO ids SELECT 7,'text'", "INSERT INTO ids (note) VALUES ('ok') RETURNING id",
    "INSERT INTO ids (note,note) VALUES ('x','y')", "ALTER TABLE ids DROP COLUMN id CASCADE",
)
IDENTITY_REVIEWED = "02634f34f8fa1139a46e286435e4d15e7b60f29589f9fc7fa42da394b8f40be0"


def identity_forms():
    for ddl, _, writes in IDENTITY_WRITES:
        yield ddl
        yield from (q for q, *_ in writes)
    yield from (q for _, q, *_ in IDENTITY_DDL)
    yield from IDENTITY_DEFERRED
    yield from (q for q, *_ in IDENTITY_CHAIN)


def identity_snapshots(before):
    for field, value in (("dependency", "a"), ("column", "note"), ("name", "other_seq"),
                         ("start", -1), ("increment", 0), ("max", 200), ("type", "bigint")):
        stale = deepcopy(before)
        stale["tableStorage"]["stored"][0]["properties"]["sequences"][0][field] = value
        yield stale
    for field, value in (("column", "absent"), ("generated", ["var", "1"]), ("identity", "x")):
        stale = deepcopy(before)
        stale["tableStorage"]["stored"][0]["properties"]["attributes"][0][field] = value
        yield stale
    stale = deepcopy(before)
    stale["tables"][0]["columns"][0]["nullable"] = True
    yield stale
    stale = deepcopy(before)
    stale["tableNamespace"]["relations"].remove(["public", "ids_id_seq"])
    yield stale
    stale = deepcopy(before)
    stale["tableNamespace"]["types"].remove(["public", "_ids"])
    yield stale
    stale = deepcopy(before)
    stale["tableNamespace"]["relations"].append(["public", "unmodeled_index"])
    yield stale
    stale = deepcopy(before)
    del stale["tableNamespace"]
    yield stale
    yield dict(before, relationAlterState={})


def identity_catalog(conn):
    return (conn.execute(relation_sql(include_public=True)).fetchone()[0],
            conn.execute(NAMESPACE_SQL).fetchone()[0])


def compare_identity(catalog, observed):
    compare(catalog, *observed)
    expected = {tuple(t["id"]): {a["column"]: a["identity"] for a in t["properties"]["attributes"]}
                for t in catalog["tableStorage"]["stored"]}
    actual = {tuple(r["id"]): {a[0]: a[3] for a in r["physical"] if a[3]} for r in observed[0]}
    require(expected == actual, ("physical identity flags differ", expected, actual))


def identity_result(binary, schema, query, tier, code):
    result = report(binary, query, schema, tier)
    ok, bad = ("checked", "rejected") if tier == "checked" else ("valid", "invalid")
    require(result["profile"] == "sqlean-pg16-table-storage-v0.1" and
            result.get("externalConditions") and result["status"] == (ok if code == "00000" else bad),
            (query, result))
    if code != "00000":
        require(result["refutation"] == "table-identity-derivation" and
                result["diagnostic"]["code"] == "postgresql." + code and
                "outputCatalog" not in result and "identityDefaults" not in result, (query, result))
    return result


def identity_guard(binary, path, before, queries):
    path.write_text(json.dumps(before))
    for text in queries:
        for tier in ("contract", "checked"):
            unknown = report(binary, text, path, tier)
            require(unknown["status"] == "unsupported" and "outputCatalog" not in unknown and
                    "identityDefaults" not in unknown, (text, unknown))


def identity_write(conn, table, text, expected, rows):
    import psycopg
    from audit_application_contracts import observe as describe
    with conn.transaction(force_rollback=True):
        result = describe(conn, text, {})
        if expected != "00000":
            require(result == dict(status="prepare_error", sqlstate=expected), (text, result))
            return
        require(result["status"] == "described" and not result["columns"] and not result["parameters"],
                (text, result))
        if text.startswith(("DELETE ", "UPDATE ")):
            conn.execute(f"INSERT INTO {table} DEFAULT VALUES")
        try:
            conn.execute(text)
        except psycopg.Error as exc:
            require(exc.sqlstate == rows, (text, rows, exc.sqlstate))
            return
        actual = conn.execute(f"SELECT * FROM {table} ORDER BY ctid").fetchall()
        require(actual == rows, (text, actual, rows))


def identity_chain(conn, binary, path, before, form):
    # Feed the actual successor of each ALTER to the following statement.
    with conn.transaction(force_rollback=True):
        conn.execute(form(IDENTITY))
        for q, code, defaults, rows in IDENTITY_CHAIN:
            text = form(q)
            path.write_text(json.dumps(before))
            if q.startswith("INSERT"):
                identity_write(conn, "ids", text, code, rows)
            else:
                conn.execute(text)
            answers = [identity_result(binary, path, text, tier, code) for tier in ("contract", "checked")]
            if q.startswith("INSERT"):
                if code == "00000":
                    require(all(a["identityDefaults"] == defaults for a in answers), (text, answers))
            else:
                before = answers[0]["outputCatalog"]
                require(before == answers[1]["outputCatalog"], text)
                compare_identity(before, identity_catalog(conn))
        require(not before["tables"] and not before["tableStorage"]["stored"], before)


def identity_controls(conn, binary, path, state):
    import psycopg
    forms = dict(reviewed(binary, dict.fromkeys(identity_forms()), IDENTITY_REVIEWED))
    for canonical in (False, True):
        def form(q):
            return forms[q] if canonical else q
        for ddl, table, writes in IDENTITY_WRITES:
            path.write_text(json.dumps(state))
            exposed = report(binary, form(ddl), path)
            require(exposed["status"] == "valid", (ddl, exposed))
            before = exposed["outputCatalog"]
            path.write_text(json.dumps(before))
            for q, code, defaults, rows in writes:
                text = form(q)
                # Each new table owns fresh sequences. A savepoint alone
                # would not restore the values consumed by nextval.
                with conn.transaction(force_rollback=True):
                    conn.execute(form(ddl))
                    compare_identity(before, identity_catalog(conn))
                    identity_write(conn, table, text, code, rows)
                for tier in ("contract", "checked"):
                    result = identity_result(binary, path, text, tier, code)
                    if code == "00000":
                        require(result["catalogUnchanged"] and result["identityDefaults"] == defaults and
                                "outputCatalog" not in result, (text, result))
            for setup, query, code, changed in IDENTITY_DDL:
                if setup != ddl:
                    continue
                text = form(query)
                with conn.transaction(force_rollback=True):
                    conn.execute(form(ddl))
                    try:
                        with conn.transaction():
                            conn.execute(text)
                    except psycopg.Error as exc:
                        require(exc.sqlstate == code, (text, exc.sqlstate, code))
                    else:
                        require(code == "00000", text)
                    after = identity_catalog(conn)
                    if code != "00000":
                        compare_identity(before, after)
                    for tier in ("contract", "checked"):
                        result = identity_result(binary, path, text, tier, code)
                        if code == "00000":
                            require(result["catalogUnchanged"] == (not changed), (text, result))
                            require((result["outputCatalog"] != before) == changed, text)
                            compare_identity(result["outputCatalog"], after)
            if ddl == FURTHER:
                withheld = deepcopy(before)
                withheld["tableNamespace"]["createSchemas"].remove("public")
                identity_guard(binary, path, withheld, [
                    form("ALTER TABLE further ALTER COLUMN required ADD GENERATED ALWAYS AS IDENTITY")])
            if ddl == BOTH:
                shuffled = deepcopy(before)
                settings = shuffled["tableStorage"]["stored"][0]["properties"]
                settings["sequences"].reverse()
                settings["attributes"].reverse()
                path.write_text(json.dumps(shuffled))
                for tier in ("contract", "checked"):
                    result = identity_result(binary, path, form("INSERT INTO dual DEFAULT VALUES"), tier, "00000")
                    require(result["identityDefaults"] == [["a", "b"]], result)
            if ddl == IDENTITY:
                identity_chain(conn, binary, path, before, form)
                identity_guard(binary, path, before, map(form, IDENTITY_DEFERRED))
                for modified in identity_snapshots(before):
                    identity_guard(binary, path, modified, [form("DROP TABLE ids"), form("UPDATE ids SET id=7")])
    require(conn.execute(NAMESPACE_SQL).fetchone()[0] == state["tableNamespace"], "identity fixture residue")


INDEX_CONFLICTS = (
    ("ALTER TABLE records RENAME TO rec_pair", "42P07"),
    ("ALTER TABLE records RENAME TO composite_pk", "42P07"),
    ("ALTER TABLE composite RENAME TO rec_pk", "42P07"),
    ("CREATE TABLE rec_pair (id integer)", "42P07"),
    ("CREATE TABLE IF NOT EXISTS rec_pair (id integer)", "00000"),
    ("DROP TABLE IF EXISTS rec_pair", "42809"),
    ("DROP TABLE rec_pk", "42809"),
    ("DROP TABLE IF EXISTS composite_pk", "42809"),
)
INDEX_PAIRS = "530de17d26a639ef407eb44918115b91aaa45c807419c6521294910d608ddb7a"


def index_controls(conn, binary, path):
    """In the standalone DDL profile an index name can block either a lookup or a new relation."""
    import psycopg
    pairs = reviewed(binary, (sql for sql, _ in INDEX_CONFLICTS), INDEX_PAIRS)
    path.write_text(json.dumps(START))
    before = observed_shape(START)
    with conn.transaction(force_rollback=True):
        conn.execute("CREATE SCHEMA ddl_probe; SET LOCAL search_path=ddl_probe,pg_catalog")
        conn.execute('CREATE TABLE records (id INTEGER NOT NULL, label TEXT COLLATE "C" DEFAULT \'base\', '
                     'CONSTRAINT rec_pk PRIMARY KEY(id), CONSTRAINT rec_pair UNIQUE(label, id))')
        conn.execute("CREATE TABLE composite (part1 INT, part2 INT, CONSTRAINT composite_pk PRIMARY KEY(part1, part2))")
        require(conn.execute(SNAPSHOT).fetchone()[0] == before, "initial index snapshot differs")
        for forms, (_, expected) in zip(pairs, INDEX_CONFLICTS, strict=True):
            for sql in forms:
                actual = "00000"
                try:
                    with conn.transaction():
                        conn.execute(sql)
                except psycopg.Error as exc:
                    actual = exc.sqlstate
                require(actual == expected and conn.execute(SNAPSHOT).fetchone()[0] == before, (sql, actual))
                result = report(binary, sql, path)
                require(result["profile"] == PROFILE, (sql, result))
                if actual == "00000":
                    require(result["status"] == "valid" and result["catalogUnchanged"] and
                            observed_shape(result["outputCatalog"]) == before, (sql, result))
                else:
                    require(result["status"] == "invalid" and "outputCatalog" not in result and
                            result["diagnostic"]["code"] == "postgresql." + actual, (sql, result))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    pairs = reviewed(args.binary, sources(), REVIEWED)
    require(len(pairs) == 153 and len(set(pairs)) == len(pairs), "unexpected table declaration population")
    records = []
    with TemporaryDirectory() as directory, local_cluster(args.local_bin) as conn:
        path = Path(directory) / "snapshot.json"
        state = snapshot(conn)
        path.write_text(json.dumps(state))
        for source, canonical in pairs:
            observations = [observe(conn, q) for q in (source, canonical)]
            require(observations[0][0] == observations[1][0], (source, canonical))
            records.append([r[0] for r in observations])
            for sql, observed in zip((source, canonical), observations, strict=True):
                for tier in ("contract", "checked"):
                    result = report(args.binary, sql, path, tier)
                    check(result, observed, canonical, source == TWO_CANDIDATES, tier == "checked")
        require(conn.execute(NAMESPACE_SQL).fetchone()[0] == state["tableNamespace"], "namespace drift")
        require(digest(encoded(records)) == OBSERVATIONS, "changed native first error or SQLSTATE")
        variants(args.binary, path, state, pairs)
        index_controls(conn, args.binary, path)
        ordered_controls(conn, args.binary, path, state)
        scan_controls(conn, args.binary, path, state)
        identity_controls(conn, args.binary, path, state)
    print(f"Supplied PostgreSQL 16.15 table storage checked in both spellings and assurance tiers, "
          f"including one ambiguous supporting index. Native outcomes {dict(Counter(r[0][0] for r in records))}. "
          f"Also checked {len(INDEX_CONFLICTS)} paired standalone DDL index-name cases "
          f"and {len(ORDERED_KEYS)} paired supporting-index order cases, "
          f"plus {sum(len(cases) for _, cases in SCAN_PROGRAMS)} default partition projections and "
          f"{sum(len(writes) for _, _, writes in IDENTITY_WRITES) + len(IDENTITY_DDL)} identity actions, "
          f"with a {len(IDENTITY_CHAIN)}-statement successor chain.")


if __name__ == "__main__":
    main()
