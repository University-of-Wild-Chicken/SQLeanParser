#!/usr/bin/env python3
"""Verify extended CREATE TABLE declarations against PostgreSQL 16.15, including both catalog outcomes."""
import argparse
from contextlib import contextmanager, nullcontext
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, digest, direct, paired
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_table_shape_obligations_cli import GENERATED as ISOLATED, generated
from check_standalone_placement_cli import GENERATED as PLACEMENT, generated as placed
from check_postgresql_production_pairs_cli import EMPTY, probes
from check_table_production_pairs_cli import (
    DECLARATIONS, PARENT_REFUTED, REFUTED, NAMESPACE_SQL, PHYSICAL, RANGES, compare, compare_heap, family, heaps,
)

PAIR_DIGEST = "2ea05d8e971a615d2d6a9ab830f4cc0653e4a5aacf1482efb6ac9b71ffd307db"
CONTROL_DIGEST = "a3d02ed02ffb8d41234a02c0ae8cea3c3b1a32c98e04938b9291e0b7cb5f726f"
START = ["CREATE SCHEMA ddl", "SET LOCAL search_path=public, ddl",
         "CREATE TEMP TABLE warmup()", "DROP TABLE warmup"]
COMPOSITE = "CREATE TYPE ddl.witness_1 AS (witness_1 int,abort int,between int)"
TABLE = "CREATE TABLE ddl.witness_1(witness_1 int)"
TEMP = "CREATE TEMP TABLE witness_1(witness_1 int)"
LIST = TABLE + " PARTITION BY LIST(witness_1)"
SETUP = {
    "vacant": [],
    "pub": ["CREATE TABLE public.witness_1(witness_1 int)"],
    "simple": [TABLE],
    "other": ["CREATE TABLE ddl.witness_1(x int)"],
    "zero": ["CREATE TABLE ddl.witness_1()"],
    "type": [COMPOSITE],
    "xtype": ["CREATE TYPE ddl.witness_1 AS (different int)"],
    "qtype": ["CREATE SCHEMA witness_1", "CREATE TYPE witness_1.witness_1 AS (witness_1 int)"],
    "list": [LIST],
    "range": [TABLE + " PARTITION BY RANGE(witness_1)"],
    "temp": [TEMP],
    "temps": [TABLE, TEMP],
    "tempP": [TEMP + " PARTITION BY LIST(witness_1)"],
    "deny": ["CREATE ROLE reader NOLOGIN", "REVOKE TEMP ON DATABASE postgres FROM PUBLIC",
             "SET LOCAL ROLE reader"],
    "implicit_temp": [COMPOSITE, "SET LOCAL search_path=pg_temp, public, ddl"],
    "located_type": [COMPOSITE],
    "located_list": [LIST],
}

CONTROLS = [
    "CREATE TABLE IF NOT EXISTS witness_1 (CHECK (DEFAULT))",
    "CREATE TABLE IF NOT EXISTS witness_1 OF witness_1 (witness_1, witness_1)",
    "CREATE TABLE IF NOT EXISTS witness_1 () INHERITS (witness_1, witness_1)",
    "CREATE TABLE IF NOT EXISTS witness_1 PARTITION OF witness_1 FOR VALUES IN (DEFAULT)",
    "CREATE TABLE changed (LIKE witness_1 INCLUDING ALL)",
    "CREATE TABLE changed (LIKE witness_1, spare integer)",
    "CREATE TABLE changed (LIKE witness_1, CHECK (DEFAULT))",
    "CREATE TABLE changed PARTITION OF witness_1 DEFAULT",
    "CREATE TABLE changed PARTITION OF witness_1 FOR VALUES FROM (DEFAULT) TO (DEFAULT)",
    "CREATE TABLE changed PARTITION OF witness_1 FOR VALUES IN (DEFAULT)",
    "CREATE TABLE changed PARTITION OF witness_1 (missing) DEFAULT",
    "CREATE TEMP TABLE changed PARTITION OF witness_1 DEFAULT",
    "CREATE TABLE changed OF witness_1 (abort WITH OPTIONS)",
    "CREATE TABLE changed OF witness_1 (abort NULL)",
    "CREATE TABLE changed OF witness_1 (missing)",
    "CREATE TABLE changed OF witness_1 (abort,abort)",
    "CREATE TABLE changed OF witness_1 (abort, CHECK (DEFAULT))",
    "CREATE TABLE changed () INHERITS (witness_1,witness_1)",
    "CREATE UNLOGGED TABLE changed PARTITION OF witness_1 DEFAULT",
    "CREATE TABLE changed (LIKE missing, CHECK(DEFAULT))",
    "CREATE TABLE changed OF missing (absent,absent)",
    "CREATE TABLE changed PARTITION OF missing FOR VALUES IN (DEFAULT)",
    "CREATE TABLE changed () WITH (fake_option)",
    "CREATE TABLE changed OF witness_1 ON COMMIT DELETE ROWS",
]
OUTCOMES = {
    "vacant": "6309e3b8430d2b3d5b17d3ef42ee5a3f3462f5ceb02c4a637cab190f1d58d6b5",
    "pub": "6d4a411e35337a9854498970c0df693b2e1adaf0ecfc13896eaebfc8a671a6a1",
    "simple": "a498fd386f0015b826b5fceb5a40d7486f6e40708518f6c47d65358535462554",
    "other": "933582af1519994d534e153118a55e0ed8f621211dd81ea507d678cca9b54a07",
    "zero": "1f4fd4a3dcbe08459dc15b6c53c91dbb9b135f939ceec4d11f45be91755f1ee3",
    "type": "66e551e182280518b661b7ccd9204122b82fa8b5c0e53d350c034e39ca0e34c3",
    "xtype": "41eb23edbd17acd94d8584d3f4ab1fececcaedbbebcd5ad04f1cb4082a0d8216",
    "qtype": "feb5c1261cdf69dff40e290a14f13325bff68da12f23337b3cb3e77aa31bcba0",
    "list": "7521236339d68f6b936ed48e4cf7aad9d45934b3264a043d6f0a1e30ccf1a75b",
    "range": "225d6ebb5440e654d8781ec135abe9dacf5be2ecd83fde30e57ed0fb11b1e752",
    "temp": "219b025c3858adebf185f2eb73415aa2cf0c35c21701c19e72f3bb71ba5f4e89",
    "temps": "219b025c3858adebf185f2eb73415aa2cf0c35c21701c19e72f3bb71ba5f4e89",
    "tempP": "219b025c3858adebf185f2eb73415aa2cf0c35c21701c19e72f3bb71ba5f4e89",
    "deny": "ab9c64e6bfcec74395635ae69615c243b3b2a7dd32b3279d120f8857117b4299",
    "implicit_temp": "2af74e49b35b2bafc42da3b3d567b72f86581656f48909c9066777cf3000b32a",
    "located_type": "1752f4a768a560c0fa344188a23bc8818c187c6f6498c0d8922a486c338ec981",
    "located_list": "cadcc67ceda7e7986a701dc6d3fa1ec329405c8020890a310adb77f5f52b5f59",
}
CONTROL_STATES = {
    "pub": "3b5a8f59ea98ddcfca4ac2ffbacb94df5e35f981261883ce054a73d94181f035",
    "simple": "fb6673d0c1b8e845d72bd051ed9295f981ae8f517715e933575549259539d0da",
    "type": "8315c49441e1386493af1a3652bf8adcfe7ba966dbb66fa341947da453f99440",
    "list": "f2eabaeef0de5e9088e28956bc5bc1933d7455c92590b04d17901e268870880d",
    "range": "391ff11a4a4e0a471bc9f0bd1b3ce3e2c42e4804798021c9502cd3ac87ce5847",
    "implicit_temp": "06f6c3053bc8da10843c921cc9e6557b0a08c4363249957957dccc3a4164fca1",
}

# Include the explicitly qualified schema even off the search path.
NAMES = NAMESPACE_SQL.replace("nspname=ANY(current_schemas(true))",
                              "(nspname=ANY(current_schemas(true)) OR nspname='witness_1')")
TYPES = """SELECT n.nspname,t.typname,
      (SELECT json_agg(json_build_array(a.attname,k.typname) ORDER BY a.attnum)
         FROM pg_attribute a JOIN pg_type k ON a.atttypid=k.oid
        WHERE a.attrelid=r.oid AND a.attnum>0),
      has_type_privilege(t.oid,'USAGE')
    FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace JOIN pg_class r ON r.oid=t.typrelid
    WHERE r.relkind='c' AND t.typname='witness_1' AND n.nspname IN ('ddl','witness_1')"""
PLACED = """SELECT nspname,relname,amname,spcname
    FROM pg_class c JOIN pg_namespace n ON c.relnamespace=n.oid
    JOIN pg_am a ON c.relam=a.oid LEFT JOIN pg_tablespace s ON c.reltablespace=s.oid
    WHERE c.relkind='r' AND (amname<>'heap' OR spcname IS NOT NULL)
      AND (nspname IN ('public','ddl') OR n.oid=pg_my_temp_schema())
    ORDER BY nspname,relname"""


@contextmanager
def custom_placement(db):
    from psycopg import sql
    # CREATE TABLESPACE is not transactional. The server is a private
    # local_cluster and this temporary directory is owned by the fixture.
    with TemporaryDirectory() as directory:
        db.execute(sql.SQL("CREATE TABLESPACE witness_1 LOCATION {}").format(sql.Literal(directory)))
        try:
            with db.transaction(force_rollback=True):
                db.execute("CREATE ACCESS METHOD witness_1 TYPE TABLE HANDLER pg_catalog.heap_tableam_handler")
                yield
        finally:
            db.execute("DROP TABLESPACE witness_1")


def placements(db):
    return [[[schema, rel], [am, space]] for schema, rel, am, space in db.execute(PLACED)]


def inventory(db, placed):
    namespace, = db.execute(NAMES).fetchone()
    storage, = db.execute(PHYSICAL).fetchone()
    require(storage["builtinNamespace"] and storage["tempSchema"] and
            db.execute("SHOW default_table_access_method").fetchone() == ("heap",), "unexpected session")
    tables, sources = [], []
    actual = heaps(db)
    for h in actual:
        schema, name = h["id"]
        require(name == "witness_1" and h["kind"] in ("r", "p") and
                all(t == "integer" and nullable for _, t, nullable in h["columns"]), h)
        visible = next(ns for ns in namespace["searchPath"] if [ns, name] in namespace["relations"])
        columns = [dict(name=col, type=ty, nullable=nullable) for col, ty, nullable in h["columns"]]
        tables.append(dict(schema=schema, name=name, exposeUnqualified=schema == visible,
                           namedKeys={}, primaryKey=[], uniqueKeys=[], columns=columns))
        props = dict(bound=None, partition=None, attributes=[], constraints=[], sequences=[], options=[])
        if h["partition"]:
            props["partition"] = [h["partition"]["strategy"],
                                  [dict(attnum=1, operatorClass="int4_ops", collation=None, expression=[])]]
            if h["persistence"] == "p":
                storage["partitionTrees"].append(h["id"])
        elif h["persistence"] == "p":
            storage["simpleParents"].append(h["id"])
        storage["stored"].append(dict(id=h["id"], persistence=h["persistence"],
                                      onCommit=None, ofType=None, parents=[], properties=props))
        sources.append(h["id"])
    for schema, name, fields, usable in db.execute(TYPES):
        storage["compositeTypes"].append(dict(id=[schema, name], fields=fields, usable=usable))
        sources.append([schema, name])
    # These fixed fixtures have no indexes, comments, defaults or special
    # attributes. Check the physical projection before offering LIKE copies.
    storage["copySources"] = sources
    if placed:
        methods = db.execute("""SELECT amname FROM pg_am WHERE amname='witness_1' AND amtype='t'
                             AND amhandler='pg_catalog.heap_tableam_handler'::regproc""").fetchall()
        spaces = db.execute("""SELECT spcname FROM pg_tablespace WHERE spcname='witness_1'
                            AND has_tablespace_privilege(oid,'CREATE')""").fetchall()
        require(methods == spaces == [("witness_1",)] and not placements(db), (methods, spaces))
        storage["placement"] = dict(heapMethods=["witness_1"], writableSpaces=["witness_1"], targets=[])
    state = dict(tables=tables, tableNamespace=namespace, tableStorage=storage)
    compare_heap(state, actual, namespace)
    return state


def observe(db, text):
    import psycopg
    with db.transaction(force_rollback=True):
        try:
            db.execute(text, prepare=True)
        except psycopg.Error as exc:
            return exc.sqlstate, None, []
        rows = heaps(db)
        for r in rows:
            del r["relOid"], r["rowType"]
        return "00000", (rows, db.execute(NAMES).fetchone()[0]), placements(db)


def rows(binary, path, snapshot, items):
    forms, reports = paired(binary, path, snapshot, [q for _, q, _ in items])
    require(forms == [f for _, _, f in items], "canonical table spelling changed")
    return reports


def review(binary, path):
    raw = probes() + probes(True)
    ids = [i for a, b in RANGES for i in range(a, b+1)
           if family(raw[i]["sql"]) == "create" and i not in (1265, 1266, 1267, 1283, 1284, 1285)]
    inputs = [raw[i]["sql"] for i in ids]
    forms, reports = paired(binary, path, EMPTY, inputs)
    cases = list(zip(ids, inputs, forms, strict=True))
    require(len(cases) == 142 and digest(cases) == PAIR_DIGEST, "unreviewed table creation pair")
    forms, tests = paired(binary, path, EMPTY, CONTROLS)
    controls = list(zip(range(len(CONTROLS)), CONTROLS, forms, strict=True))
    require(digest(controls) == CONTROL_DIGEST, "unreviewed table creation control")
    expected = [{"field": "tableNamespace", "type": "TableNamespace.State"},
                {"field": "tableStorage", "type": "DDLContract.TableStorage.State"}]
    for (i, text, _), report in zip(cases + controls, reports + tests, strict=True):
        if i == PLACEMENT:
            placed(report)
            continue
        if i in ISOLATED:
            generated(i, report)
            continue
        from check_definition_lookup_cli import TABLES, refusal, reviewed
        from check_table_declaration_actions_cli import legacy_control
        if i in TABLES:
            report = reviewed(i, report)
        elif i not in ids and i in (0, 1, 2, 3):
            report = refusal(report, "table", ("42601", "42704", "42P01", "42P01")[i])
        report = legacy_control(report)
        parent = i in PARENT_REFUTED if i in ids else i in (7, 10, 11, 18)
        if parent:
            require(code(report) == "ddl.parent_table" and
                    report["staticContract"]["missingParent"] == ["witness_1"], (i, report))
        elif i in ids:
            require(code(report) == REFUTED.get(i, "ddl_shape"), (i, report))
        details = report["staticContract"]
        pending = code(report) == "ddl_shape"
        require(report["profile"] == "sqlean-pg16-table-ddl-v0.1" and report["evidence"] == "none" and
                report.get("refutation") == (None if pending else "table-parent" if parent else "table-declaration") and
                report["status"] == details["status"] == ("unsupported" if pending else "invalid") and
                details["kind"] == "table-prerequisites" and details["stage"] == "catalog-check" and
                details["resolution"] == ("registration" if pending else "parent-refutation" if parent else "declaration-refutation") and
                details["target"] and details["conditions"] and details["obligations"] == expected and
                details["guarded"] == ("IF NOT EXISTS" in text) and
                (not details["guarded"] or pending), (i, report))
        origin = "partition" if "PARTITION OF" in text else "typed" if " OF " in text else "ordinary"
        require(details["origin"] == origin and (origin == "ordinary" or len(details["sources"]) == 1) and
                details["requiresTemporary"] == ("TEMP" in text or "ON COMMIT" in text), (i, details))
    sample = [ids.index(group[0]) for group in DECLARATIONS.values()] + [ids.index(i) for i in (311, 313, 1251, 1260, PLACEMENT)]
    direct(binary, path, [cases[i] for i in sample], [reports[i] for i in sample])
    for malformed in [dict(EMPTY, extra=True), dict(EMPTY, rawModeVariables=["x"]), dict(EMPTY, tableStorage={})]:
        result, = rows(binary, path, malformed, cases[4:5])
        require("staticContract" not in result and "refutation" not in result, ("unexpected fallback", result))
    return cases, controls


def replay(db, binary, path, label, snapshot, items, expected):
    reports = rows(binary, path, snapshot, items)
    statuses = []
    for (i, text, form), report in zip(items, reports, strict=True):
        actual = observe(db, text)
        require(actual == observe(db, form), ("different native outcomes", label, i))
        state, after, targets = actual
        statuses.append(state)
        case = (label, i, text)
        compare(report, (state, after), case, "create", snapshot)
        if after is not None:
            updated = report["outputCatalog"]
            storage = updated["tableStorage"]
            require(storage["copySources"] == snapshot["tableStorage"]["copySources"] and
                    storage.get("placement", {}).get("targets", []) == targets, ("storage", case, targets))
            for table in updated["tables"]:
                first = next(ns for ns in after[1]["searchPath"] if [ns, table["name"]] in after[1]["relations"])
                require(table["exposeUnqualified"] == (first == table["schema"]), ("visibility", case, table))
            if not report["catalogUnchanged"]:
                action = "drop" if "ON COMMIT DROP" in text else "delete" if "ON COMMIT DELETE ROWS" in text else None
                require(storage["stored"][-1]["onCommit"] == action, ("commit behavior", case))
    require(digest(statuses) == expected, ("table SQLSTATE drift", label, digest(statuses)))
    return statuses


def incomplete(binary, path, snapshot, cases, label):
    checks = {"simple": [("copySources", 1594)],
              "located_type": [("placement", 1262), ("placement", 1268)],
              "list": [("partitionTrees", 313)]}
    for field, case in checks.get(label, []):
        state = deepcopy(snapshot)
        if field == "partitionTrees":
            state["tableStorage"][field] = []
        else:
            state["tableStorage"].pop(field)
        result, = rows(binary, path, state, [next(row for row in cases if row[0] == case)])
        require(result["status"] == "unsupported" and "outputCatalog" not in result,
                ("missing metadata", field, case, result.get("diagnostic")))
    if label in ("simple", "located_type"):
        state = deepcopy(snapshot)
        if label == "simple":
            state["tableStorage"]["copySources"].append(["public", "missing"])
        else:
            state["tableStorage"]["placement"]["heapMethods"].append("unregistered")
        result, = rows(binary, path, state, [next(row for row in cases if row[0] == 1251)])
        require(result["status"] == "unsupported" and "outputCatalog" not in result,
                ("inconsistent storage metadata", label, result.get("diagnostic")))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--exe", type=Path, default=EXE)
    args = parser.parse_args()
    binary = args.exe.resolve()
    accepted, rejected = set(), set()
    with TemporaryDirectory() as work:
        path = Path(work) / "schema.json"
        cases, controls = review(binary, path)
        with local_cluster(args.local_bin) as db:
            for label, steps in SETUP.items():
                placed = label.startswith("located_")
                session = custom_placement(db) if placed else nullcontext()
                with session, db.transaction(force_rollback=True):
                    for sql in START + steps:
                        db.execute(sql)
                    snapshot = inventory(db, placed)
                    states = replay(db, binary, path, label, snapshot, cases, OUTCOMES[label])
                    for (i, _, _), status in zip(cases, states, strict=True):
                        if i in PARENT_REFUTED and status == "00000":
                            require(any(t["name"] == "witness_1" for t in snapshot["tables"]), (label, i))
                        (accepted if status == "00000" else rejected).add(i)
                    if label in CONTROL_STATES:
                        replay(db, binary, path, label, snapshot, controls, CONTROL_STATES[label])
                    incomplete(binary, path, snapshot, cases, label)
                    require(snapshot == inventory(db, placed), ("catalog changed", label))
    ids = {i for i, _, _ in cases}
    require(accepted == ids - set(REFUTED) and rejected == ids,
            ("each deferred pair requires both outcomes", ids - accepted, ids - rejected))
    total = len(cases) * len(SETUP) + len(controls) * len(CONTROL_STATES)
    print(f"CREATE TABLE passed {len(cases)} pairs, {len(REFUTED)} declaration failures, "
          f"{len(PARENT_REFUTED)} empty-list parent failures, "
          f"{len(accepted)} context-sensitive pairs, {total} PostgreSQL 16.15 comparisons")


if __name__ == "__main__":
    main()
