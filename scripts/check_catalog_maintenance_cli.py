#!/usr/bin/env python3
"""Replay catalog maintenance and a quoted SQL ANALYZE body on isolated PostgreSQL 16.15 clusters."""
from contextlib import contextmanager, nullcontext

from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from transition_replay import changed_inputs, replay, verdict

INDICES = [
    2364, 2365, 2533, 2534, 2539, 3372, 14832, 14833, 14834, 14835, 14837, 14838, 14839, 14840, 14841,
    14842, 14849, 14861, 14862, 14869, 14870, 14871, 14872, 14873, 14874, 14875, 14876, 14883, 14884,
    14885, 14902, 14903, 14913, 14914, 14915, 14916, 14917, 14918, 24931, 24932, 25026, 25027, 25028,
    25029, 25030, 25031, 25032, 25033, 25034, 25035, 25057, 25058
]

GENERATED_STATES = {
    51: "00000", 120: "00000", 374: "3F000", 470: "0A000", 471: "0A000",
    472: "0A000", 4232: "3F000", 4234: "00000", 4820: "00000",
}
GENERATED = list(GENERATED_STATES)
ERRORS = {
    "0A000": [14832, 14833, 14849, 14861, 14862, 14902, 14903],
    "3F000": [14884, 14885],
    "42704": [14834, 14835, 14837, 14838, 14839, 14840, 14841, 14842],
}
PINS = (
    "d9cd75a4e97aa394799dfc4036e9abaa485713db53cb1e24901b62b9eeb96709",
    "f73e9e742dff864ae29eb76683871579fcabbb2d48615a2515e379cba6785852",
    "ded2dddc3a276b604fad9fda7421d46521609f01e185bd3065c528bb52cef3f4",
    "1c1bd10ab37c9af214ef2db58c39cae6cfc8f56b6be08437b7e62985fecdfeda",
)
CATALOG = "5ce4e14047fd6b04b9f16b04d619b54555f2d12244fc5e3ece536ca70cba53b7"


def changed():
    return changed_inputs(INDICES, ERRORS)


def previous(row):
    if row["profile"] == "sqlean-pg16-index-maintenance-v0.1":
        diagnostic = dict(code="index_maintenance.state",
                          message="Both object ownership and index metadata are required")
    else:
        diagnostic = dict(code="maintenance.catalog",
                          message="Named maintenance targets require a relation and ownership inventory")
    result = dict(assurance="declarative", diagnostic=diagnostic, evidence="none",
                  profile=row["profile"], status="unsupported")
    if "staticContract" in row:
        result["staticContract"] = row["staticContract"]
    return dict(sorted(result.items()))


def catalog_request(row, expected):
    state = row["catalogMaintenance"]["sqlstate"] or "00000"
    require(verdict(state) == expected == (row["status"], row.get("diagnostic", {}).get("code")) and
            row["externalConditions"], (row, expected))
    return previous(row)


def body_request(row):
    work = row["catalogMaintenance"]
    require(row["status"] == "valid" and row["stage"] == work["stage"] == "sql-body" and
            work["action"] == "analyze" and work["target"] == "pg_am" and work["heap"]["oid"] == 2601 and
            work["sqlstate"] is None and row["externalConditions"] and
            row["staticContract"]["rule"] == "analyze" and
            row["staticContract"]["freshRegistration"] ==
            dict(status="valid", languageOid=14, argumentOids=[], resultOid=2278), row)
    return previous(row)


def inventory(db):
    rows = db.execute("""
        SELECT ns.nspname, h.oid, h.relname, h.relisshared, i.indexrelid, c.relname, i.indisclustered,
               i.indisvalid, i.indisready, i.indislive, i.indpred IS NULL
               AND pg_index_has_property(i.indexrelid, 'clusterable')
        FROM pg_class h JOIN pg_namespace ns ON ns.oid=h.relnamespace
        LEFT JOIN pg_index i ON h.oid=i.indrelid LEFT JOIN pg_class c ON c.oid=i.indexrelid
        WHERE (ns.nspname='pg_catalog' AND h.relkind='r')
           OR (ns.nspname='pg_toast' AND h.relname IN ('pg_toast_826','pg_toast_1260'))
        ORDER BY ns.nspname, h.relname COLLATE "C", i.indexrelid
    """).fetchall()
    # Exclude marker changes from the topology comparison. Observe them separately.
    require(digest([(*r[:6], False, *r[7:]) for r in rows]) == CATALOG, "changed pg_class or pg_index")
    markers = db.execute("SELECT indexrelid FROM pg_index WHERE indisclustered").fetchall()
    require(len(markers) <= 1 and markers == [(r[4],) for r in rows if r[6]], markers)
    heaps, indexes = {}, {}
    for ns, oid, name, shared, index, key, *_ in rows:
        heap = heaps.setdefault((ns, name), dict(schema=ns, oid=oid, name=name, shared=shared, indexes=[]))
        item = dict(oid=index, name=key)
        heap["indexes"].append(item)
        indexes[ns, key] = heap, item
    return heaps, indexes, markers[0][0] if markers else None


def ref_key(ref):
    return ref["schema"] or "pg_catalog", ref["name"]


def expected(ast, heaps, indexes):
    if "routine" in ast:
        (cmd,) = ast["routine"]["definition"]["body"]["quotedCommands"]["commands"]
        m = cmd["maintenance"]["cmd"]
    else:
        m = ast.get("maintenance", {}).get("command")
    if m:
        key = ref_key(m["targets"][0]["relation"])
        opts = {o["name"] for o in m["options"]}
        action = ("analyze" if not m["vacuum"] else "vacuum full" if "full" in opts else
                  "vacuum analyze" if "analyze" in opts else "vacuum")
        return action, "table", key[1], heaps[key], None
    (action, cmd), = ast["indexMaintenance"]["command"].items()
    if action == "cluster":
        if cmd["relation"] is None:
            return action, "all", None, None, None
        ref, index = cmd["relation"]
        key = ref_key(ref)
        heap = heaps[key]
        item = next((i for i in heap["indexes"] if i["name"] == index), None)
        return action, "table", key[1], heap, item
    (kind, target), = cmd["target"].items()
    if kind == "database":
        return action, "system" if target["system"] else kind, target["name"] or "postgres", None, None
    if kind == "schema":
        return action, kind, target["name"], None, None
    key = ref_key(target["ref"])
    for opt in cmd["options"]:
        if opt["name"] == "tablespace" and opt["value"]["text"]["value"] not in ("pg_global", "pg_default"):
            return action, kind, key[1], None, None
    heap, index = indexes[key] if kind == "index" else (heaps[key], None)
    return action, kind, key[1], heap, index


@contextmanager
def private(bins):
    with local_cluster(bins) as db:
        yield db, bins


def observe(cluster, ast, sql):
    import psycopg
    db, bins = cluster
    # A table-level CLUSTER sets a persistent pg_index marker. Give each
    # spelling its own disposable cluster. All other work preserves the
    # logical identities and marker set, checked independently after each run.
    cmd = ast.get("indexMaintenance", {}).get("command", {})
    separate = cmd.get("cluster", {}).get("relation") is not None
    with (local_cluster(bins) if separate else nullcontext(db)) as conn:
        heaps, indexes, before = inventory(conn)
        require(before is None and conn.autocommit, "unexpected prior marker or transaction")
        action, scope, target, heap, item = expected(ast, heaps, indexes)
        state = "00000"
        try:
            if "routine" in ast:
                with conn.transaction(force_rollback=True):
                    conn.execute(sql)
                    result = conn.execute("SELECT do_analyze() IS NULL").fetchone()
                    require(result == (True,), ("ANALYZE invocation", result))
            else:
                conn.execute(sql)
        except psycopg.Error as exc:
            state = exc.sqlstate
        current, _, after = inventory(conn)
        require(current == heaps, "catalog identities changed")
        return dict(state=state, action=action, scope=scope, target=target, heap=heap, index=item,
                    clusteredBefore=before, clusteredAfter=after)


def inspect(row, native):
    plan = dict(row["catalogMaintenance"])
    if "stage" in plan:
        body_request(row)
        del plan["stage"]
    state = plan.pop("sqlstate")
    require(dict(plan, state=state or "00000") == native, (row, native))


def controls(args, cluster, path):
    db, _ = cluster
    heaps, indexes, marker = inventory(db)
    require(len(heaps) == 66 and len(indexes) == 126 and marker is None, "unexpected catalog size")
    if args.baseline:
        return
    keys = list(heaps) + list(indexes)
    sql = [f"REINDEX TABLE {ns}.{name}" for ns, name in heaps]
    sql += [f"REINDEX INDEX {ns}.{name}" for ns, name in indexes]
    for key, doc in zip(keys, typed(args.binary, path, sql, {"tables": []}), strict=True):
        row = doc["static"]
        target = row["catalogMaintenance"]
        parent, index = (heaps[key], None) if key in heaps else indexes[key]
        require(row["status"] == "valid" and target["heap"] == parent and target["index"] == index, key)
    examples = [
        ("CLUSTER pg_authid USING pg_authid_oid_index", "0A000"),
        ("CLUSTER pg_authid", "42704"),
        ("CLUSTER pg_class USING pg_type_oid_index", "42809"),
        ("CLUSTER pg_class", "42704"),
        ("CLUSTER pg_class USING nonexistent", "42704"),
        ("CLUSTER pg_namespace USING pg_namespace_nspname_index", "00000"),
        ("REINDEX (TABLESPACE pg_default) TABLE pg_class", "0A000"),
        ("REINDEX (TABLESPACE pg_global) INDEX pg_type_oid_index", "0A000"),
        ("REINDEX TABLE pg_toast.pg_toast_1260", "00000"),
        ("REINDEX SCHEMA public", "00000"),
    ]
    for (q, code), doc in zip(examples, typed(args.binary, path, [q for q, _ in examples], {"tables": []}), strict=True):
        row = doc["static"]
        native = observe(cluster, doc["ast"], q)
        require(native["state"] == code and verdict(code) ==
                (row["status"], row.get("diagnostic", {}).get("code")), q)
        inspect(row, native)
    body = "CREATE FUNCTION f() RETURNS void LANGUAGE SQL AS 'ANALYZE pg_class'"
    unmodeled = [
        body.replace("void", "int"),
        body.replace("void", "void STABLE"),
        body.replace("pg_class", "unresolved_target"),
        body.replace("pg_class", "pg_class(oid)"),
        body.replace("pg_class", "pg_class; ANALYZE pg_am"),
    ]
    for doc in typed(args.binary, path, unmodeled, {"tables": []}):
        row = doc["static"]
        require(row["status"] == "unsupported" and "catalogMaintenance" not in row, row)
    for context in [dict(tables=[], unrelated=True), dict(tables=[dict(name="t", columns=[])])]:
        for doc in typed(args.binary, path, ["ANALYZE pg_am", "REINDEX TABLE pg_class", body], context):
            require("catalogMaintenance" not in doc["static"], doc)


if __name__ == "__main__":
    replay(__doc__, INDICES, GENERATED, PINS, previous, changed(), observe, inspect, controls, cluster=private)
