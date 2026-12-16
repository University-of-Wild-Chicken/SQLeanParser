#!/usr/bin/env python3
"""Execute vendored CREATE TABLE ddl_shape cases on an isolated PostgreSQL 16.15 catalog."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES
from check_create_population_cli import (INITIAL, compare, compare_properties, connection,
                                         expression_nodes, observe, pg, prefix_expr)
from check_postgresql_raw_actions_cli import digest
from check_vendored_postgresql_cli import collect

ROOT = Path(__file__).resolve().parents[1]
BASELINE = ROOT / 'fixtures/statement_families/create-table-contract-baseline.tsv'
COLLATIONS = """SELECT json_agg(json_build_array(nspname,collname) ORDER BY nspname,collname)
  FROM (SELECT DISTINCT nspname,collname FROM pg_collation JOIN pg_namespace ON pg_namespace.oid=collnamespace
        WHERE collencoding IN (-1,pg_char_to_encoding(current_setting('server_encoding')))) c"""
FIXTURES = {
    "primaryKey": "CREATE TABLE pgss_a (id integer PRIMARY KEY);",
    "int4Partition": "CREATE TABLE btree_part (id int4) PARTITION BY RANGE (id);",
    "missingType": "CREATE TEMP TABLE try (\n   name citext PRIMARY KEY\n);",
    "literalDefault": "CREATE TABLE T(pk INT NOT NULL PRIMARY KEY, c_int INT DEFAULT 1);",
    "checkExpression": "create table loct1 (a int check (a in (1)), b text);",
}


def report(binary, sql, schema_path=None, tier='contract'):
    args = [binary, '--assurance', tier]
    if schema_path is not None:
        args.extend(['--schema', schema_path])
    result = subprocess.run(args, input=sql, text=True, capture_output=True, timeout=90)
    assert result.stdout.strip(), (sql, result.stderr)
    record = json.loads(result.stdout)
    assert result.returncode == EXIT_CODES[record['status']], (sql, record)
    return record


def outcome(record):
    return {'status': record['status'], 'code': record.get('diagnostic', {}).get('code')}


def baseline_outcomes():
    with BASELINE.open() as stream:
        rows = list(csv.DictReader((line for line in stream if not line.startswith('#')), delimiter='\t'))
    outcomes = {r['sourceSha256']: (r['nativeSqlstate'], r['staticStatus']) for r in rows}
    assert len(outcomes) == len(rows) == 2638
    assert Counter(status for _, status in outcomes.values()) == {'valid': 840, 'invalid': 1509, 'unsupported': 289}
    return outcomes


def preserved_case(row, baseline):
    expected = baseline.get(row['sourceSha256'])
    if expected is None:
        return True
    state, status = expected
    if state != row['nativeSqlstate']:
        return False
    if status == 'unsupported':
        return True
    return row['withCatalog'] == {'status': status, 'code': None if status == 'valid' else 'postgresql.' + state}


def native_states(db, sources):
    # The helper catches PostgreSQL execution errors; the ROLLBACK after each
    # source also removes successful DDL. Do not replay surrounding fixture setup.
    commands = [INITIAL.removeprefix('BEGIN;')]
    for sql in sources:
        encoded = sql.encode().hex()
        commands.append("BEGIN; SET LOCAL statement_timeout='10s'; SELECT pg_temp.observe_create("
                        f"convert_from(decode('{encoded}','hex'),'UTF8')); ROLLBACK;")
    run = subprocess.run([*db, '-XqAt', '-v', 'ON_ERROR_STOP=1'], input='\n'.join(commands),
                         text=True, capture_output=True, timeout=300, check=True)
    states = run.stdout.splitlines()
    assert len(states) == len(sources) and all(len(s) == 5 and s != '57014' for s in states)
    return dict(zip(sources, states, strict=True))


# Binary compatibility can supply a default operator class for a
# different type, and implicit casts can introduce a matching routine.
# Pin both complete inventories, including cast context and method.
CASTS = """SELECT json_build_array(oid::int,castsource::int,casttarget::int,castfunc::int,castcontext,castmethod)
FROM pg_cast ORDER BY oid"""
CLASSES = """SELECT json_build_array(c.oid::int,m.amname,c.opcnamespace::int,c.opcname,
                             c.opcfamily::int,c.opcintype::int,c.opcdefault,c.opckeytype::int)
FROM pg_opclass c JOIN pg_am m ON m.oid=c.opcmethod ORDER BY c.oid"""


def verify_inventory(casts, classes):
    def signature(rows):
        return hashlib.sha256(json.dumps(rows, separators=(",", ":")).encode()).hexdigest()
    assert len(casts) == 229 and signature(casts) == "8db27b0dba7b0784ed0f17b1918cff3d12f5bd510b715f4fbded2a5b7a34313f"
    assert len(classes) == 177 and signature(classes) == "f0feca0ee0a3aeb18c0e7a4c4e4926759747bdf31c4f200f81d1de04d60ca627"


def storage_facts(db):
    # The vendored gate uses one sterile cluster. No tested command commits
    # schema changes. Only namespace-independent facts are cached here.
    metadata = pg(db, """
        SELECT json_build_object(
          'lz4', (SELECT setting LIKE '%--with-lz4%' FROM pg_config WHERE name='CONFIGURE'),
          'builtinOpclasses', NOT EXISTS (SELECT FROM pg_opclass
            WHERE opcnamespace<>'pg_catalog'::regnamespace OR oid>=16384),
          'additionalRoutines', (SELECT coalesce(json_agg(DISTINCT proname ORDER BY proname), '[]')
            FROM pg_proc WHERE oid>=16384),
          'protectedHeaps', (SELECT json_agg(relname ORDER BY relname) FROM pg_class
            WHERE relnamespace='pg_catalog'::regnamespace AND relkind='r' AND oid<16384
              AND NOT current_setting('allow_system_table_mods')::boolean));
        SELECT json_agg(json_build_object('id', CASE WHEN collname IN ('C','POSIX','default')
            THEN collname::text ELSE 'custom:pg_catalog.' || collname END,
            'schema','pg_catalog','name',collname,'deterministic',collisdeterministic,
            'encoding',CASE WHEN collencoding <> -1 THEN pg_encoding_to_char(collencoding) END,
            'exposeUnqualified',pg_collation_is_visible(oid)) ORDER BY collname)
        FROM pg_collation WHERE collnamespace='pg_catalog'::regnamespace
          AND collencoding IN (-1,6) AND collname IN
          ('C','POSIX','default','en-x-icu','sv-x-icu','tr-x-icu','en_US');
        """)
    verify_inventory([json.loads(line) for line in pg(db, CASTS)],
                     [json.loads(line) for line in pg(db, CLASSES)])
    facts, entries = map(json.loads, metadata)
    facts["builtinCasts"] = True
    # No user routine is committed. The observation helper in pg_temp is
    # invisible to unqualified function lookup and exists only in its own backend.
    assert facts['additionalRoutines'] == []
    facts['collations'] = json.loads(pg(db, COLLATIONS)[0])
    assert facts['lz4'] and facts['builtinOpclasses'] and 'pg_description' in facts['protectedHeaps']
    assert len(entries) == 7 and all(e['deterministic'] and e['exposeUnqualified'] for e in entries)
    return facts, dict(encoding='UTF8', entries=entries)


def extend_catalog(db, state):
    if not hasattr(extend_catalog, "snapshot"):
        extend_catalog.snapshot = storage_facts(db)
    facts, entries = extend_catalog.snapshot
    state["tableStorage"].update(facts)
    state["collations"] = entries


def observe_with_catalog(db, sql, schema_path):
    # pg_temp_N is backend-local. Each observe() starts a fresh psql backend,
    # so bind the certificate to the inventory read in that very transaction.
    state, native, relations, namespace = observe(db, sql, include_public=True)
    extend_catalog(db, state)
    schema_path.write_text(json.dumps(state))
    return native, relations, namespace


def declaration_controls(db, binary, path):
    """Removing a required inventory or introducing a candidate must reopen the lookup."""
    from copy import deepcopy

    cases = (
        ("CREATE TABLE probe (a integer) PARTITION BY LIST(lower(a))", "42883",
         ("builtinCasts","additionalRoutines"), (("tableStorage", "additionalRoutines", "lower"),
                                                 ("tableNamespace", "types", ["ddl", "lower"]))),
        ("CREATE TABLE probe (a json) PARTITION BY HASH (a)", "42704",
         ("builtinCasts","builtinOpclasses"), ()),
        ("CREATE TABLE probe (a int DEFAULT now())", "42804", ("builtinCasts",), ()),
        ("CREATE TABLE probe (a text DEFAULT occupied_zone.foo('x', 2))", "3F000",
         (), (("tableStorage", "schemas", "occupied_zone"),)),
        ("CREATE TABLE probe (a unknown_modifier('label'))", "42704",
         (), (("tableNamespace", "types", ["ddl", "unknown_modifier"]),)),
        ("CREATE TABLE probe (a int, g bool GENERATED ALWAYS AS (tableoid = 'missing_target'::regclass) STORED)",
         "42P01", (), (("tableNamespace", "relations", ["ddl", "missing_target"]),)),
        ("CREATE TABLE probe (a int) PARTITION BY RANGE (no_op(a))", "42883",
         ("additionalRoutines",), (("tableStorage", "additionalRoutines", "no_op"),
                                   ("tableNamespace", "types", ["ddl", "no_op"]))),
        ("CREATE TABLE probe (a int, b int GENERATED ALWAYS AS (no_op(a)) STORED)", "42883",
         ("additionalRoutines",), (("tableStorage", "additionalRoutines", "no_op"),)),
        ("CREATE TABLE probe (a text[] COLLATE new_locale) PARTITION BY HASH (a)", "42704",
         ("collations",), (("tableStorage", "collations", ["ddl", "new_locale"]),)),
        ("CREATE TABLE probe (a int) PARTITION BY HASH (a new_int_ops)", "42704",
         ("builtinOpclasses",), ()),
        ("CREATE TABLE probe (a absent_type) PARTITION BY LIST (a)", "42704",
         (), (("tableNamespace", "types", ["ddl", "absent_type"]),)),
        ("CREATE TABLE probe (a int DEFAULT ('(7)'::absent_type).f)", "42704",
         (), (("tableNamespace", "types", ["ddl", "absent_type"]),)),
        ("CREATE TABLE probe (a int GENERATED ALWAYS AS (a * 3) STORED)", "42P17",
         (), (("tableNamespace", "relations", ["ddl", "probe"]),)),
    )
    checks = Counter()
    for sql, expected, removed, added in cases:
        canonical = subprocess.run([binary, "--postgres"], input=sql, text=True, capture_output=True,
                                   check=True).stdout
        for form in (sql, canonical):
            state, _, _ = observe_with_catalog(db, form, path)
            assert state == expected, (form, state)
            original = json.loads(path.read_text())
            variants = []
            for key in removed:
                modified = deepcopy(original)
                del modified["tableStorage"][key]
                variants.append(modified)
            for section, key, value in added:
                modified = deepcopy(original)
                modified[section][key].append(value)
                variants.append(modified)
            for tier, bad in (("contract", "invalid"), ("checked", "rejected")):
                path.write_text(json.dumps(original))
                result = report(binary, form, path, tier)
                assert result["status"] == bad and result["diagnostic"]["code"] == "postgresql." + state, result
                assert result["declarationFailure"] and result["externalConditions"]
                checks[bad] += 1
                for variant in variants:
                    path.write_text(json.dumps(variant))
                    result = report(binary, form, path, tier)
                    assert result["status"] == "unsupported", (form, result)
                    checks["unsupported"] += 1
    return checks


def partition_controls(db, binary, path):
    """Vary the method independently of persistence and check the selected operator class."""
    types = ("smallint", "bigint", "boolean", "real", "double precision", "numeric", "numeric(3,-2)",
             "char(3)", "varchar(4)", "date", "time", "time with time zone", "timestamp",
             "timestamp with time zone", "interval", "interval day to second", "bytea", "uuid",
             "jsonb", "bit(3)", "bit varying(5)", "int[]", "text[]", "json")
    outcomes = Counter()
    for modifier in ("", "TEMP ", "UNLOGGED "):
        for method in ("LIST", "RANGE", "HASH"):
            for ty in types:
                sql = f"CREATE {modifier}TABLE parent(id {ty}) PARTITION BY {method} (id)"
                state, relations, _ = observe_with_catalog(db, sql, path)
                result = report(binary, sql, path)
                if ty == "json" or (method == "HASH" and ty.startswith("bit")):
                    assert state == "42704" and result["status"] == "invalid", (sql, state, result)
                    assert result["diagnostic"]["code"] == "postgresql.42704" and result["declarationFailure"]
                    outcomes["invalid/42704"] += 1
                    continue
                assert state == "00000" and result["status"] == "valid", (sql, state, result)
                relation, = relations
                stored, = result["outputCatalog"]["tableStorage"]["stored"]
                assert stored["id"] == relation["id"] and stored["persistence"] == relation["persistence"]
                compare_properties(stored["properties"], relation)
                outcomes["matched"] += 1
    assert outcomes == {"matched": 201, "invalid/42704": 15}
    return outcomes


# The three additional unindexed parents use ON COMMIT. Bind the original
# SQL before checking their transaction-end behavior in a fresh session.
TEMP_PARENTS = {
    "8ff89d37d8fb8fd07259ea51380333818a463a4b41fe76775a24b31f3c5979ef": "delete",
    "4bf61fcd27a97959fc0211fe68d3f6b6cd4b43639e42a42dd6fa2d01889aa942": "delete",
    "338fac7815e980867ad945502976f3becf1f9bdabb89fb027f4b1395a3a5cfbb": "drop",
}


def signature(rows):
    terms = sorted(r["sourceSha256"] + r["nativeSqlstate"] for r in rows)
    return hashlib.sha256("".join(terms).encode()).hexdigest()


def key_sources(results, baseline):
    """Select the new cohorts from the frozen input and native outcome, independent of the checker."""
    previously_open = [r for r in results if baseline.get(r["sourceSha256"], (None, None))[1] == "unsupported"]
    groups = {}
    for name, pattern, size, digest in (
        ("inetKeys", r"\binet\b.*\bprimary\s+key\b", 7,
         "884931922b5d0066a97bc5cd0dab68df5e5fb39f76a13a033025ed635ee74d27"),
        ("partitionSelfFK", r"\breferences\b.*\bpartition\s+by\b", 3,
         "b8cb7aab2fdee08a00e004fe0122508a5fedcea044d6c8d13a364e2f529f8037"),
        ("partitionExpressions", r"\bpartition\s+by\b.*\b(?:lower|abs|ltrim|length|substr|not)\b", 10,
         "d4cb038fcae6dcd93b276aa93a52b396c437dcea4269e27bb686bc2282e95233"),
        ("rangeType", r"\bint4range\b.*\bpartition\s+by\b", 1,
         "43ea364d5b1ff53be56a8f7bebf4ca44447f62c8d272e968ecb10f23ba030152"),
    ):
        rows = [r for r in previously_open if re.search(pattern, r["sql"], re.I | re.S)
                and (name == "inetKeys" or r["nativeSqlstate"] == "00000")]
        assert len(rows) == size and signature(rows) == digest, (name, len(rows), signature(rows))
        groups[name] = rows
    # File and line identify the review set. The digest also binds every
    # original SQL byte and its native outcome independently of coverage.
    for name, files, digest in (
        ("checkExpressions", {
            "alter_table": (1335, 2399, 2559, 2573), "brin": (101,), "brin_bloom": (96,),
            "brin_multi": (113,), "constraints": (71, 185, 241), "create_table": (200, 514),
            "create_table_like": (131, 149), "inherit": (991,),
        }, "e8f3b0528e407c433dcb4e964b624b3ebf5997aa4eee1190cd7f7cccd1b9977a"),
        ("generatedExpressions", {
            "generated": (181, 234, 316, 320, 399, 403, 424, 530), "publication": (408,),
        }, "a750e631664970ab3cddcc68147431acd87ebb4fc546eefd260a3563e1775703"),
    ):
        locations = {(f"src/test/regress/sql/{file}.sql", line) for file, lines in files.items() for line in lines}
        rows = [r for r in previously_open if tuple(r["source"]) in locations]
        assert len(rows) == len(locations) and signature(rows) == digest, (name, len(rows), signature(rows))
        groups[name] = rows
    # The 55 remaining declarations at the December 15 declarations
    # checkpoint. Bind the review set by source locations and SQLSTATE.
    files = {
        "contrib/amcheck/sql/check_heap.sql": (95,),
        "src/test/modules/commit_ts/sql/commit_timestamp.sql": (5,),
        "src/test/modules/test_ddl_deparse/sql/alter_table.sql": (65,),
        "src/test/modules/unsafe_tests/sql/alter_system_table.sql": (15, 55),
        "src/test/regress/sql/alter_table.sql": (1431, 1554, 2201, 2630),
        "src/test/regress/sql/bit.sql": (228,),
        "src/test/regress/sql/brin_multi.sql": (1,),
        "src/test/regress/sql/collate.icu.utf8.sql": (19, 47, 106, 146),
        "src/test/regress/sql/collate.linux.utf8.sql": (21, 148),
        "src/test/regress/sql/compression.sql": (11, 86, 136),
        "src/test/regress/sql/constraints.sql": (18, 49, 136, 150),
        "src/test/regress/sql/copy.sql": (274, 297),
        "src/test/regress/sql/copy2.sql": (519,),
        "src/test/regress/sql/create_index.sql": (851,),
        "src/test/regress/sql/create_table.sql": (26, 27, 29, 118, 250, 339),
        "src/test/regress/sql/expressions.sql": (66,),
        "src/test/regress/sql/functional_deps.sql": (108, 120),
        "src/test/regress/sql/generated.sql": (39, 253),
        "src/test/regress/sql/index_including.sql": (105,),
        "src/test/regress/sql/index_including_gist.sql": (85,),
        "src/test/regress/sql/indexing.sql": (546,),
        "src/test/regress/sql/inherit.sql": (215, 216, 218),
        "src/test/regress/sql/insert_conflict.sql": (414,),
        "src/test/regress/sql/merge.sql": (456, 1406),
        "src/test/regress/sql/partition_prune.sql": (46,),
        "src/test/regress/sql/privileges.sql": (977,),
        "src/test/regress/sql/rangetypes.sql": (409,),
        "src/test/regress/sql/triggers.sql": (292,),
        "src/test/regress/sql/updatable_views.sql": (153,),
        "src/test/regress/sql/uuid.sql": (3, 8),
    }
    locations = {(path, line) for path, lines in files.items() for line in lines}
    rows = [r for r in previously_open if tuple(r['source']) in locations]
    assert len(rows) == len(locations) == 55 and signature(rows) == (
        'dd3f4e605fa1be1fbaa2bcf2b9902ae2315b316bf0c3451d0a3a5097d5e4f27a')
    groups["storageDeclarations"] = rows
    # Replay every native rejection left open by the frozen baseline,
    # independent of the current rule and of how the text was spelled.
    negatives = [r for r in previously_open if r["nativeSqlstate"] != "00000"]
    assert len(negatives) == 104
    groups["rejectedDeclarations"] = negatives
    return groups


def check_stored_defaults(db, catalog, relations):
    # Re-create just the default-bearing columns from the certificate and
    # compare the unplanned pg_attrdef trees. A volatile default is never run.
    table, = catalog['tables']
    relation, = relations
    source, = catalog['tableStorage']['stored']
    serial = {s['column'] for s in source['properties']['sequences']}
    defaults, trees = [], []
    for col, physical in zip(table['columns'], relation['physical'], strict=True):
        name = col['name']
        if name in serial or physical[4]:
            continue
        assert ('default' in col) == (physical[-1] is not None), (col,physical)
        if 'default' not in col:
            continue
        defaults.append(f"c{len(defaults)} {col['type']} DEFAULT {col['default']}")
        trees.append(physical[-1])
    if defaults:
        query = 'CREATE TEMP TABLE rebuilt (' + ', '.join(defaults) + ')'
        _, state, rebuilt, _ = observe(db, query)
        assert state == '00000', (query, state)
        def normalized(nodes):
            return [re.sub(r':location -?[0-9]+', ':location -1', t) for t in nodes]
        assert normalized(trees) == normalized(p[-1] for p in rebuilt[0]['physical']), query


def check_key_sources(db, binary, path, groups):
    counts = {}
    for name, rows in groups.items():
        checks = Counter()
        for row in rows:
            sql, expected = row["sql"], row["nativeSqlstate"]
            canonical = subprocess.run([binary, "--postgres"], input=sql, text=True,
                                       capture_output=True, check=True).stdout
            for form in (sql, canonical):
                state, relations, namespace = observe_with_catalog(db, form, path)
                assert state == expected, (form, state, expected)
                for tier, good, bad in (("contract", "valid", "invalid"), ("checked", "checked", "rejected")):
                    result = report(binary, form, path, tier)
                    if tier == "contract":
                        assert outcome(result) == row["withCatalog"], (form, result)
                    if state == "00000":
                        assert result["status"] == good, (form, result)
                        catalog = result["outputCatalog"]
                        compare(catalog, relations, namespace)
                        if name == "partitionSelfFK":
                            check_partition_indexes(relations)
                            check_partition_defaults(catalog, relations)
                        if name == "checkExpressions":
                            assert any(c["kind"] == "c" for c in relations[0]["constraints"])
                            if relations[0]["partition"]:
                                check_partition_defaults(catalog, relations)
                        if name == "storageDeclarations" and tier == "contract":
                            check_stored_defaults(db, catalog, relations)
                        if name == "generatedExpressions":
                            assert any(col[4] == "s" for col in relations[0]["physical"])
                    else:
                        if name not in ("storageDeclarations", "rejectedDeclarations"):
                            assert state in ("42804", "42P16")
                        assert result["status"] == bad, (form, result)
                        assert result["diagnostic"]["code"] == "postgresql." + state, (form, result)
                    checks[f"{tier}/{state}"] += 1
        counts[name] = dict(inputs=len(rows), decisionsSha256=signature(rows), comparisons=checks)
    return counts


def check_partition_defaults(catalog, relations):
    table, = catalog["tables"]
    native, = relations
    for col, physical in zip(table["columns"], native["physical"], strict=True):
        raw = physical[-1]
        if raw is None:
            assert "default" not in col
            continue
        cast = expression_nodes(raw)
        if cast["tag"] == "CONST":
            assert cast[":consttype"] == "23" and prefix_expr(cast, None) == ["int", col["default"]]
            continue
        assert cast["tag"] == "FUNCEXPR" and cast[":funcid"] == "481" and cast[":funcresulttype"] == "20"
        arg, = cast[":args"]
        assert arg["tag"] == "CONST" and arg[":consttype"] == "23"
        assert prefix_expr(arg, None) == ["int", col["default"]]


def key_controls(db, binary, path):
    """Separate the order of the index from both sides of REFERENCES."""
    parent = "CREATE TABLE parent(a int, b inet, x int, y inet, "
    pair = "FOREIGN KEY(y,x) REFERENCES parent(b,a)) PARTITION BY HASH (a)"
    swapped = "FOREIGN KEY(x,y) REFERENCES parent(b,a)) PARTITION BY HASH "
    cases = (
        (parent + "PRIMARY KEY(a,b), " + pair, "00000", True),
        (parent + "UNIQUE(a,b) INCLUDE(x), " + pair, "00000", True),
        (parent + "PRIMARY KEY(a,b), " + swapped + "(a)", "42804", True),
        # Failure to cover the partition key precedes FK installation.
        (parent + "PRIMARY KEY(a,b), " + swapped + "(x)", "0A000", True),
        # A deferrable key is ineligible. Multiple permutations would
        # require proof of the actual index selected by PostgreSQL.
        (parent + "UNIQUE(a,b) DEFERRABLE, " + pair, "55000", True),
        (parent + "UNIQUE(a,b), UNIQUE(b,a), " + pair, "00000", False),
        ("CREATE TABLE parent(a text) PARTITION BY LIST(pg_catalog.ltrim(a, 'AB'))", "00000", True),
        ("CREATE TABLE parent(a int) PARTITION BY LIST(lower(a))", "42883", True),
        ("CREATE TABLE parent(a text) PARTITION BY LIST(substr(a,1,2147483648))", "42883", True),
        ("CREATE TABLE parent(a int) PARTITION BY LIST((NOT a))", "42804", True),
    )
    counts = Counter()
    for sql, expected, decided in cases:
        canonical = subprocess.run([binary, "--postgres"], input=sql, text=True,
                                   capture_output=True, check=True).stdout
        for form in (sql, canonical):
            state, relations, namespace = observe_with_catalog(db, form, path)
            assert state == expected, (form, state, expected)
            for tier, good, bad in (("contract", "valid", "invalid"), ("checked", "checked", "rejected")):
                result = report(binary, form, path, tier)
                if not decided:
                    assert result["status"] == "unsupported", (form, result)
                elif state == "00000":
                    assert result["status"] == good, (form, result)
                    compare(result["outputCatalog"], relations, namespace)
                else:
                    assert result["status"] == bad and result["diagnostic"]["code"] == "postgresql." + state, (
                        form, result)
                counts[f"{result['status']}/{state}"] += 1
    return counts


def check_new_tables(db, binary, path, results, baseline, groups):
    # Check the complete receipt, including actual opclass, collation, attnum
    # and persistence for every newly certified partitioned parent.
    compared = 0
    unindexed, indexed, ordinary, temporary = [], [], [], set()
    added = ("partitionExpressions", "rangeType", "checkExpressions", "generatedExpressions", "storageDeclarations")
    new_keys = {r["sourceSha256"] for group in added for r in groups[group]}
    for row in results:
        if (baseline.get(row['sourceSha256']) != ('00000', 'unsupported')
                or row['withCatalog']['status'] != 'valid'):
            continue
        sql = row['sql']
        native, relations, namespace = observe_with_catalog(db, sql, path)
        assert native == '00000', (sql, native)
        result = report(binary, sql, path, 'checked')
        assert result['status'] == 'checked', (sql, result)
        compare(result['outputCatalog'], relations, namespace)
        if relations[0]["id"][0] == "public":
            table, = result["outputCatalog"]["tables"]
            assert table["schema"] == "public" and table["exposeUnqualified"] is False
        if not any(relation['partition'] is not None for relation in relations):
            canonical = subprocess.run([binary, "--postgres"], input=sql, text=True,
                                       capture_output=True, check=True).stdout
            state, rendered, after = observe_with_catalog(db, canonical, path)
            certificate = report(binary, canonical, path)
            assert state == '00000' and certificate['status'] == 'valid', (canonical, state, certificate)
            compare(certificate['outputCatalog'], rendered, after)
            ordinary.append(row['sourceSha256'])
            continue
        if row['sourceSha256'] in TEMP_PARENTS:
            action = TEMP_PARENTS[row['sourceSha256']]
            temporary.add(row['sourceSha256'])
            canonical = subprocess.run([binary, "--postgres"], input=sql, text=True,
                                       capture_output=True, check=True).stdout
            for form in (sql, canonical):
                state, rendered, after = observe_with_catalog(db, form, path)
                relation, = rendered
                assert state == '00000' and relation['persistence'] == 't'
                assert relation['partition'] is not None and not relation['constraints']
                certificate = report(binary, form, path)
                assert certificate['status'] == 'valid'
                compare(certificate['outputCatalog'], rendered, after)
                entry, = certificate['outputCatalog']['tableStorage']['stored']
                assert entry['onCommit'] == action
                name = relation['id'][1]
                assert name in ('temp_parted_oncommit', 'temp_parted_oncommit_test')
                exists = pg(db, INITIAL + form + f"; COMMIT; SELECT to_regclass('pg_temp.{name}') IS NOT NULL;")
                assert exists == ['f' if action == 'drop' else 't'], (form, exists)
        elif any(c['kind'] in ('p', 'u') for r in relations for c in r['constraints']):
            check_partition_indexes(relations)
            indexed.append(row['sourceSha256'])
        elif row['sourceSha256'] not in new_keys:
            unindexed.append(row['sourceSha256'])
        compared += 1
    # Keep the 48 previously admitted parents identifiable independently
    # of how many new partitioned indexes the current rules admit.
    assert hashlib.sha256(''.join(sorted(unindexed)).encode()).hexdigest() == (
        '83fd97614546bfec6602190df43373cf67cbf6930718cbc4931c76c95f47e81e')
    assert temporary == TEMP_PARENTS.keys(), "lost temporary partitioned parent"
    assert indexed, "no partitioned unique indexes certified"
    return compared, sorted(ordinary)


def check_partition_indexes(relations):
    table, = relations
    keys = table["partition"]["attrs"]
    assert keys and 0 not in keys and table["constraints"], table
    indexes = {c["name"]: c for c in table["constraints"] if c["kind"] in ("p", "u")}
    assert indexes
    for constraint in table["constraints"]:
        if constraint["kind"] == "c":
            assert not constraint["noInherit"]
            continue
        assert constraint["method"] == "btree" and constraint["indexKind"] == "I", constraint
        if constraint["kind"] == "f":
            assert not constraint["noInherit"] and constraint["referencedTable"] == table["id"]
            supporting = indexes[constraint["referencedIndex"]]
            assert not supporting["deferrable"] and supporting["indexAttributes"] == constraint["indexAttributes"]
            continue
        assert constraint["kind"] in ("p", "u"), constraint
        # INCLUDE columns follow the uniqueness attributes in pg_index.
        members = constraint["indexAttributes"][:constraint["keyCount"]]
        assert members == constraint["keys"] and set(keys) <= set(members), (keys, constraint)


def partition_index_sources(db, binary, path, results, baseline, self_references):
    # Select a frozen cohort from the original registry, independently of
    # current outcomes. The digest covers the exact SQL and native SQLSTATE.
    cohort = [r for r in results if baseline.get(r["sourceSha256"], (None, None))[1] == "unsupported"
              and re.search(r"\bpartition\s+by\b", r["sql"], re.I)
              and re.search(r"\b(unique|primary\s+key)\b", r["sql"], re.I)]

    assert len(cohort) == 52 and signature(cohort) == (
        "933192b0cf3bc34c8c725c642478c5cd45c4360b24a6220f9c1fc65f4b169d80")
    decided = [r for r in cohort if r["withCatalog"]["status"] != "unsupported"]
    previous = [r for r in decided if r not in self_references]
    assert len(previous) == 49 and signature(previous) == (
        "dcca681e02d68668e9c5944448c162ef9b6e952a2965a8d4666604420b13f0a0")
    assert len(decided) == len(cohort) and all(r in decided for r in self_references)
    counts = Counter()
    for row in cohort:
        canonical = subprocess.run([binary, "--postgres"], input=row["sql"], text=True,
                                   capture_output=True, check=True).stdout
        state, relations, namespace = observe_with_catalog(db, canonical, path)
        assert state == row["nativeSqlstate"], (canonical, state)
        result = report(binary, canonical, path)
        assert outcome(result) == row["withCatalog"], (canonical, row["withCatalog"], result)
        if result["status"] == "valid":
            check_partition_indexes(relations)
            compare(result["outputCatalog"], relations, namespace)
        counts[result["status"] + "/" + state] += 1
    return {"inputs": len(cohort), "decided": len(decided), "decisionsSha256": signature(decided),
            "canonicalComparisons": counts}


def partition_index_controls(db, binary, path):
    """Exercise the containment rule across methods, key order and INCLUDE."""
    counts = Counter()
    for method in ("LIST", "RANGE", "HASH"):
        columns = "b" if method == "LIST" else "b, a"
        cases = (
            ("PRIMARY KEY (a, b)", columns, "00000"),
            ("UNIQUE (b, a) DEFERRABLE INITIALLY DEFERRED", columns, "00000"),
            ("CONSTRAINT uq UNIQUE (a, b) INCLUDE (c)", columns, "00000"),
            ("UNIQUE NULLS NOT DISTINCT (a, b)", columns, "00000"),
            ("PRIMARY KEY (a)", columns, "0A000"),
            ("UNIQUE (a) INCLUDE (b)", columns, "0A000"),
            ("PRIMARY KEY (b, a), UNIQUE (a)", columns, "0A000"),
            ("UNIQUE (a, b)", "(a + b)", "0A000"),
            ("PRIMARY KEY (a), FOREIGN KEY (c) REFERENCES absent", columns, "0A000"),
            ("PRIMARY KEY (a, b), FOREIGN KEY (c) REFERENCES absent", columns, "42P01"),
        )
        for declaration, partition, expected in cases:
            sql = (f"CREATE TABLE parent(a int, b int, c text, {declaration}) "
                   f"PARTITION BY {method} ({partition})")
            canonical = subprocess.run([binary, "--postgres"], input=sql, text=True,
                                       capture_output=True, check=True).stdout
            for form in (sql, canonical):
                state, relations, namespace = observe_with_catalog(db, form, path)
                assert state == expected, (form, state, expected)
                if state == "00000":
                    check_partition_indexes(relations)
                for tier, good, bad in (("contract", "valid", "invalid"), ("checked", "checked", "rejected")):
                    result = report(binary, form, path, tier)
                    if state == "00000":
                        assert result["status"] == good, (form, result)
                        compare(result["outputCatalog"], relations, namespace)
                    else:
                        assert result["status"] == bad and result["diagnostic"]["code"] == "postgresql." + state, (
                            form, result)
                    counts[f"{tier}/{state}"] += 1
    return counts


def fixture_details(db, binary, schema_path, results):
    by_sql = {row['sql']: row for row in results}
    observations = {}
    for label, sql in FIXTURES.items():
        row = by_sql[sql]
        native, relations, namespace = observe_with_catalog(db, sql, schema_path)
        assert native == row['nativeSqlstate']
        evidence = {'source': row['source'], 'sql': sql, 'nativeSqlstate': native,
                    'static': row['withCatalog']}
        for tier in ('contract', 'checked'):
            result = report(binary, sql, schema_path, tier)
            if label in ('primaryKey', 'literalDefault', 'int4Partition'):
                assert result['status'] == ('valid' if tier == 'contract' else 'checked'), (sql, result)
                compare(result['outputCatalog'], relations, namespace)
                if label == 'int4Partition':
                    # Follow the actual key's attribute number and operator class from pg_partitioned_table.
                    key = pg(db, INITIAL + sql + """
                        SELECT a.attname, a.atttypid, opc.opcname, opc.opcintype, am.amname
                        FROM pg_partitioned_table p
                        JOIN pg_attribute a ON (a.attrelid, a.attnum) = (p.partrelid, p.partattrs[0])
                        JOIN pg_opclass opc ON opc.oid = p.partclass[0]
                        JOIN pg_am am ON am.oid = opc.opcmethod
                        WHERE p.partrelid = 'ddl.btree_part'::regclass AND p.partstrat = 'r'; ROLLBACK;""")
                    assert key == ['id|23|int4_ops|23|btree'], key
                    evidence['partitionKey'] = dict(column='id', typeOid=23, operatorClass='int4_ops',
                                                    operatorClassInputOid=23, accessMethod='btree')
                if label == 'literalDefault':
                    dest = result['outputCatalog']['tables'][0]
                    field = next(c for c in dest['columns'] if c['name'] == 'c_int')
                    observed = pg(db, INITIAL + sql +
                                  "SELECT pg_get_expr(adbin,adrelid) FROM pg_attrdef"
                                  " WHERE adrelid='t'::regclass; ROLLBACK;")
                    assert observed == [field['default']] == ['1'], (field, observed)
                    evidence['columnDefault'] = observed[0]
            elif label == 'missingType':
                assert result['status'] == ('invalid' if tier == 'contract' else 'rejected')
                assert result['diagnostic']['code'] == 'postgresql.42704' and native == '42704'
            elif label == 'checkExpression':
                assert native == '00000'
                actual = pg(db, INITIAL + sql + 'SELECT pg_get_constraintdef(oid) FROM pg_constraint'
                            " WHERE conrelid='loct1'::regclass; ROLLBACK;")
                assert actual == ['CHECK ((a = 1))'], actual
                assert result['status'] == ('valid' if tier == 'contract' else 'checked'), (sql, result)
                compare(result['outputCatalog'], relations, namespace)
                evidence['constraint'] = actual[0]
        observations[label] = evidence
    return observations


def check_column_predicates(db, binary, schema_path):
    predicates = ("v = 3", "v <> 3", "v < 3", "v <= 3", "v > 3", "v >= 3",
                  "2 < v", "v IN (2)", "v IS NULL", "v IS NOT NULL")
    for predicate in predicates:
        sql = f"CREATE TABLE predicate_test (v integer, CONSTRAINT keep CHECK ({predicate}))"
        canonical = subprocess.run([binary, '--postgres'], input=sql, text=True,
                                   capture_output=True, check=True).stdout
        for form in (sql, canonical):
            native, relations, namespace = observe_with_catalog(db, form, schema_path)
            assert native == '00000', (form, native)
            for tier, expected in [('checked', 'checked'), ('contract', 'valid')]:
                result = report(binary, form, schema_path, tier)
                assert result['status'] == expected, (form, result)
                compare(result['outputCatalog'], relations, namespace)
    return 4 * len(predicates)


def expression_cases():
    for op in ("=", "<>", "<", "<=", ">", ">="):
        for ty, term in (("bigint", "a " + op + " 7"),
                         ("text", "a " + op + " 'ok'"),
                         ("text", "pg_catalog.length(a) " + op + " 2")):
            yield f"CREATE TABLE t(a {ty} CHECK ({term}))", "00000"
    yield "CREATE TABLE t(bits varbit(3) DEFAULT B'0010')", "00000"
    # Duplicate exclusion attributes get distinct index labels before
    # PostgreSQL derives the name of the backing index and constraint.
    yield "CREATE TABLE t(a int4range, b int, EXCLUDE USING gist (a WITH =, a WITH &&) INCLUDE (b))", "00000"
    yield "CREATE TABLE t(a int, EXCLUDE USING btree (a WITH =, a WITH =))", "00000"
    yield "CREATE TABLE t(a int, b int CHECK (a > 2), CHECK (a < 9))", "00000"
    yield "CREATE TABLE t(a int, b int, CHECK (b > 0 AND a < 7 AND b IS NOT NULL))", "00000"
    yield ("CREATE TABLE t(a text[], b int[], c text[], CHECK(cardinality(c) = cardinality(a)), "
           "CHECK(cardinality(a) = cardinality(b)))"), "00000"
    yield "CREATE TABLE t(a int, CHECK (a > 0) NO INHERIT) PARTITION BY HASH(a)", "42P16"
    yield "CREATE TABLE t(a int, CHECK (length(a) > 0))", "42883"
    yield "CREATE TABLE t(a int, b int[], CHECK (cardinality(a) = cardinality(b)))", "42883"
    yield "CREATE TABLE t(a text, b text, c text GENERATED ALWAYS AS (b || '-' || a) STORED)", "00000"
    yield "CREATE TABLE t(a int, b int GENERATED ALWAYS AS (nullif(a, -1)) STORED)", "00000"
    yield "CREATE TABLE t(a int, b int GENERATED ALWAYS AS (a+2) STORED) PARTITION BY HASH(a)", "00000"
    yield "CREATE TABLE t(a bigint, b bigint GENERATED ALWAYS AS (a * 3) STORED) PARTITION BY RANGE(b)", "42P17"
    yield ("CREATE TABLE t(a int, b int GENERATED ALWAYS AS (nullif(c, 1)) STORED, "
           "c int GENERATED ALWAYS AS (a + 1) STORED)"), "42P17"


def expression_controls(db, binary, path):
    # Resolve stock identities in the same server that emits pg_node_tree.
    assert pg(db, """SELECT oid,proname,provolatile,proargtypes::text,prorettype FROM pg_proc
        WHERE oid IN (65,177,1258,1276,1317,3179) ORDER BY oid""") == [
        "65|int4eq|i|23 23|16", "177|int4pl|i|23 23|23", "1258|textcat|i|25 25|25",
        "1276|int84mul|i|20 23|20", "1317|length|i|25|23", "3179|cardinality|i|2277|23"]
    assert pg(db, """SELECT oid,oprcode::oid,oprleft,oprright,oprresult FROM pg_operator
        WHERE oid IN (96,551,654,690) ORDER BY oid""") == [
        "96|65|23|23|16", "551|177|23|23|23", "654|1258|25|25|25", "690|1276|20|23|20"]
    assert pg(db, """SELECT amname,opcname,opcintype,opcdefault FROM pg_opclass c
        JOIN pg_am am ON c.opcmethod=am.oid WHERE opcname='date_ops'
        AND amname IN ('btree','hash') ORDER BY amname""") == [
        "btree|date_ops|1082|t", "hash|date_ops|1082|t"]
    counts = Counter()
    for sql, expected in expression_cases():
        canonical = subprocess.run([binary, "--postgres"], input=sql, text=True,
                                   capture_output=True, check=True).stdout
        for form in (sql, canonical):
            state, relations, namespace = observe_with_catalog(db, form, path)
            assert state == expected, (form, state, expected)
            for tier, good, bad in (("contract", "valid", "invalid"), ("checked", "checked", "rejected")):
                result = report(binary, form, path, tier)
                if state == "00000":
                    assert result["status"] == good, (form, result)
                    compare(result["outputCatalog"], relations, namespace)
                else:
                    assert result["status"] == bad and result["diagnostic"]["code"] == "postgresql." + state, (
                        form, result)
                counts[f"{result['status']}/{state}"] += 1
    return counts



def check_generated_expressions(db, binary, schema_path):
    declarations = (
        "a integer, g integer GENERATED ALWAYS AS (a * 2) STORED",
        "g integer GENERATED ALWAYS AS ((a + 2) * (a - 3)) STORED, a integer",
        "a integer, h integer GENERATED ALWAYS AS (a / 0) STORED",
        "a integer, g integer GENERATED ALWAYS AS (a % -7) STORED",
        "a integer, g integer GENERATED ALWAYS AS (a + ((-9 / 2) % 3)) STORED",
        "g integer GENERATED ALWAYS AS (55) STORED",
        "g integer GENERATED ALWAYS AS (NULL) STORED",
        "a integer, g integer GENERATED ALWAYS AS (a) STORED",
        "a integer, b integer GENERATED ALWAYS AS (a + 1) STORED, c integer GENERATED ALWAYS AS (a - 1) STORED",
    )
    refusals = (
        ("a integer, g integer GENERATED ALWAYS AS (a + (1 / 0)) STORED", "22012"),
        ("a integer, g integer GENERATED ALWAYS AS (2147483647 + 1) STORED", "22003"),
        ("a integer, g integer GENERATED ALWAYS AS (g + 1) STORED", "42P17"),
        ("a integer, g integer GENERATED ALWAYS AS (a) STORED, h integer GENERATED ALWAYS AS (g + a) STORED", "42P17"),
    )
    for definition, expected in [(d, "00000") for d in declarations] + list(refusals):
        sql = f"CREATE TABLE gen_expr ({definition})"
        canonical = subprocess.run([binary, '--postgres'], input=sql, text=True,
                                   capture_output=True, check=True).stdout
        for form in (sql, canonical):
            state, relations, namespace = observe_with_catalog(db, form, schema_path)
            assert state == expected, (form, state)
            for tier, positive in [('checked', 'checked'), ('contract', 'valid')]:
                result = report(binary, form, schema_path, tier)
                if expected == "00000":
                    assert result['status'] == positive, (form, result)
                    compare(result['outputCatalog'], relations, namespace)
                else:
                    assert result['status'] == ('rejected' if tier == 'checked' else 'invalid'), (form, result)
                    assert result['diagnostic']['code'] == 'postgresql.' + expected, (form, result)
    return {"comparedCatalogs": 4 * len(declarations), "checkedRefusals": 4 * len(refusals)}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--local-bin', type=Path, required=True)
    parser.add_argument('--binary', type=Path, default=ROOT / '.lake/build/bin/sqlean')
    parser.add_argument('--vendored-report', type=Path, required=True,
                        help='JSON produced by check_vendored_postgresql_cli.py with the pinned native raw parser')
    parser.add_argument('--report-json', type=Path)
    parser.add_argument('--jobs', type=int, default=8)
    args = parser.parse_args()
    binary = args.binary.resolve()
    binary_digest = digest(binary)
    vendored_digest = digest(args.vendored_report)
    corpus = json.loads(args.vendored_report.read_text())
    commit, files, sources, _ = collect()
    assert corpus['sourceCommit'] == commit and corpus['files'] == files
    accepted = [row for row in corpus['rows'] if row['native'] == 'accepted']
    assert len(accepted) == 37385 and corpus['nativeVersion'].split('|')[0] == '160015'
    rows = [row for row in accepted if row['nativeNodeOrState'] == 'CreateStmt']
    assert len(rows) == len({r['sql'] for r in rows}) == 3514
    assert all([list(span) for span in sources[r['sql']]] == r['locations'] for r in rows)
    baseline = baseline_outcomes()
    with connection(args) as db, TemporaryDirectory() as tmp:
        version = pg(db, "SELECT current_setting('server_version_num')")[0]
        assert version == '160015'
        pg(db, 'CREATE SCHEMA ddl')
        state, _, _, _ = observe(db, 'CREATE TABLE probe ()', include_public=True)
        extend_catalog(db, state)
        namespace = state['tableNamespace']
        assert 'public' in namespace['createSchemas'] and 'public' not in namespace['searchPath']
        schema_path = Path(tmp) / 'catalog.json'
        schema_path.write_text(json.dumps(state))
        def inspect(row):
            sql = row['sql']
            source_id = hashlib.sha256(sql.encode('utf-8')).hexdigest()
            empty = outcome(report(binary, sql))
            result = {'source': row['locations'][0][:2], 'sourceSha256': source_id, 'sql': sql, 'emptyCatalog': empty}
            if source_id in baseline or empty == {'status': 'unsupported', 'code': 'ddl_shape'}:
                result['withCatalog'] = outcome(report(binary, sql, schema_path))
            return result
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            records = list(pool.map(inspect, rows))
        selected = [r for r in records if 'withCatalog' in r]
        missing = baseline.keys() - {r['sourceSha256'] for r in selected}
        assert not missing, sorted(missing)
        native = native_states(db, [r['sql'] for r in selected])
        counts = Counter()
        mismatch = []
        for row in selected:
            state = row['nativeSqlstate'] = native[row['sql']]
            disposition = row['withCatalog']
            if disposition['status'] == 'unsupported':
                key = 'unsupportedNativeValid' if state == '00000' else 'unsupportedNativeInvalid'
            elif disposition == {'status': 'valid', 'code': None} and state == '00000':
                key = 'certifiedNativeValid'
            elif disposition == {'status': 'invalid', 'code': 'postgresql.' + state} and state != '00000':
                key = 'matchingNativeRejection'
            else:
                key = 'mismatch'
                mismatch.append(row)
            counts[key] += 1
            row['disposition'] = key
        regressions = [row for row in selected if not preserved_case(row, baseline)]
        assert not regressions, [(r['source'], r['sql'], baseline[r['sourceSha256']],
                                  r['nativeSqlstate'], r['withCatalog']) for r in regressions[:10]]
        example_catalog = Path(tmp) / "example-catalog.json"
        observations = fixture_details(db, binary, example_catalog, selected)
        declaration_checks = declaration_controls(db, binary, example_catalog)
        partition_matrix = partition_controls(db, binary, example_catalog)
        index_controls = partition_index_controls(db, binary, example_catalog)
        groups = key_sources(selected, baseline)
        key_checks = check_key_sources(db, binary, example_catalog, groups)
        key_cases = key_controls(db, binary, example_catalog)
        partitions, ordinary = check_new_tables(db, binary, example_catalog, selected, baseline, groups)
        index_sources = partition_index_sources(db, binary, example_catalog, selected, baseline, groups["partitionSelfFK"])
        predicate_checks = check_column_predicates(db, binary, example_catalog)
        expression_checks = expression_controls(db, binary, example_catalog)
        generated_checks = check_generated_expressions(db, binary, example_catalog)
        empty_ddl_shape = sum(r['emptyCatalog'] == {'status': 'unsupported', 'code': 'ddl_shape'} for r in records)
        out = {'sourceCommit': commit, 'serverVersion': version, 'binarySha256': binary_digest,
               'vendoredReportSha256': vendored_digest, 'inputCatalogSha256': digest(schema_path),
               'scenario': 'fresh ddl schema, ddl/pg_catalog search path, no fixture setup, rollback after each input',
               'allNativeAccepted': len(accepted), 'nativeCreateStmt': len(rows), 'emptyCatalogDdlShape': empty_ddl_shape,
               'catalogInputs': len(selected), 'baselineSha256': digest(BASELINE), 'baselineInputs': len(baseline),
               'preservedDecisions': sum(status != 'unsupported' for _, status in baseline.values()),
               'allCreateEmptyCatalog': dict(Counter(r['emptyCatalog']['code'] or r['emptyCatalog']['status'] for r in records)),
               'dispositions': counts, 'nativeCatalogExamples': observations, 'columnPredicateComparisons': predicate_checks,
               'newPartitionCatalogComparisons': partitions, 'partitionControls': partition_matrix,
               'newOrdinaryCatalogComparisons': ordinary,
               'partitionIndexControls': index_controls, 'partitionIndexSources': index_sources,
               'storageKeySources': key_checks, 'storageKeyControls': key_cases,
               'storageExpressionControls': expression_checks,
               'generatedIntegerExpressions': generated_checks, 'declarationControls': declaration_checks,
               'rows': selected}
    assert digest(binary) == binary_digest and digest(args.vendored_report) == vendored_digest
    if args.report_json:
        args.report_json.write_text(json.dumps(out, separators=(',', ':')) + '\n')
    print(f"{len(accepted)} native-accepted sources, {len(rows)} CreateStmt, {empty_ddl_shape} ddl_shape with empty catalog. "
          f"Preserved {out['preservedDecisions']} prior decisions across {len(baseline)} frozen sources. "
          f"Catalog-bound outcomes {dict(counts)}; {len(observations)} native catalog examples.")
    assert not mismatch, mismatch[:10]
    assert counts == {"certifiedNativeValid": 1025, "matchingNativeRejection": 1613}, counts


if __name__ == '__main__':
    main()
