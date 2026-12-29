#!/usr/bin/env python3
"""Check compact query-destination prerequisites against closed PostgreSQL 16.15 catalogs."""
import argparse
import json
import subprocess
from collections import Counter, defaultdict
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import check_table_production_pairs_cli as tables
import check_materialization_transitions_cli as transitions
import check_prepared_projection_cli as prepared
from check_address_production_pairs_cli import digest
from check_assurance_cli import EXE, EXIT_CODES
from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_table_creation_prerequisites_cli import custom_placement
from check_view_definitions_cli import DETAILS

MAT = [
    56,
    67,
    113,
    290,
    301,
    1997,
    1998,
    1999,
    2007,
    2008,
    2009,
    2011,
    2020,
    2021,
    2022,
    2024,
    2025,
    2026,
    2028,
    2032,
    2034,
    2035,
    4873,
    4874,
]
QUERY = [*range(1990, 1997), *range(2000, 2007), *range(2012, 2019), 2029, 2030, 2031]
EXEC = [365, 366, 4899, 4900, *range(4909, 4929)]
TEMP = [*range(5470, 5476), *range(5478, 5489, 2)]
PLAN = [4862, 4863, 4882, 4883, 4897, 4898, 18244, 18245]
REFRESH = [113, 2032, 2034, 2035]
IDS = MAT + QUERY + EXEC + TEMP + PLAN
REVIEWED = "ad39971c4f7089c6048c8666a2817ee575c2b10558333750b120b8ea17d784db"
STATES = {
    "empty": "da259b6eccc660dc106be224b1c95cae6cbf8fd4f93281179cad946250da1d37",
    "public": "3f4fb05b85426164d72d383302337c9ff749b0aee6e90e83935007c2120ed4c6",
}
INVALID = {
    2011: "aliases",
    2028: "aliases",
    2013: "heap-flag",
    2030: "heap-flag",
    2015: "on-commit",
    2016: "on-commit",
    2017: "on-commit",
}
WARMUP = "CREATE TEMP TABLE activate_session(); DROP TABLE activate_session"
REGISTRY = dict(
    statements=[
        dict(sql="PREPARE witness_1 AS SELECT", outputColumns=[], outputCollations=[], parameterTypes=[])
    ]
)
ENTRY = dict(schema="public", name="witness_1")


def replay(binary, path, pairs, env, checks=()):
    left = typed(binary, path, [q for _, q, _ in pairs], env)
    right = typed(binary, path, [c for _, _, c in pairs], env)
    for (i, q, c), a, b in zip(pairs, left, right, strict=True):
        require(
            a["ast"] == b["ast"] and a["static"] == b["static"] and a["canonical"] == b["canonical"] == c,
            ("destination rendering", i),
        )
    direct(
        binary,
        path,
        [pair for pair in pairs if pair[0] in checks],
        [r["static"] for (i, _, _), r in zip(pairs, left, strict=True) if i in checks],
    )
    return [r["static"] for r in left]


def compact(binary, path):
    from check_schema_materialization_cli import DESTINATIONS, original
    source = probes() + probes(True)
    require(len(set(IDS)) == len(IDS) == 92 and all(source[i]["mode"] == "default" for i in IDS), IDS)
    texts = [source[i]["sql"] for i in IDS]
    pairs = [
        (i, q, r["canonical"])
        for i, q, r in zip(IDS, texts, typed(binary, path, texts, dict(tables=[])), strict=True)
    ]
    require(digest(pairs) == REVIEWED, ("unreviewed destination pairs", digest(pairs)))
    rows = replay(
        binary, path, pairs, dict(tables=[]), [56, 113, 2011, 2013, 2016, 365, 4899, 5470, 4862, 4873]
    )
    require(rows == replay(binary, path, pairs, dict(tables=[], rawModeVariables=[])), "compact spellings")
    for (i, q, c), row in zip(pairs, rows, strict=True):
        if i in DESTINATIONS:
            row = original(i, row)
        if i in transitions.EMPTY_PROJECTIONS:
            row = transitions.empty_projection(row)
        if i in prepared.GENERATED:
            cert = row["preparedProjection"]
            require(row["status"] == "valid" and cert["sqlstate"] is None and cert["parameters"] == [] and
                    cert["projection"] == "SELECT 1 AS c1" and cert["run"] == (i not in [4899, 4900]), (i, row))
            row = prepared.previous(row)
        obj = row["staticContract"]
        code = (
            "materialization.catalog"
            if i in MAT
            else "query_materialization.coverage"
            if i in QUERY
            else "execute_into.coverage"
            if i in EXEC
            else "namespace_alias"
            if i in TEMP
            else "explain.creation_namespace"
        )
        operation = (
            "refresh"
            if i in REFRESH
            else "execute"
            if i in EXEC
            else "select-into"
            if i in TEMP
            else "create-materialized-view"
            if "MATERIALIZED" in q
            else "create-table"
        )
        mode = "plan" if i in PLAN + [4899, 4900] else "analyze" if q.startswith("EXPLAIN") else "create"
        status = "invalid" if i in INVALID or i in REFRESH else "unsupported"
        require(
            row["status"] == obj["status"] == status
            and row["evidence"] == "none"
            and obj["kind"] == "destination-prerequisites"
            and obj["stage"] == "catalog-check"
            and obj["operation"] == operation
            and obj["mode"] == mode
            and obj["conditions"]
            and obj["target"] == ["witness_1"]
            and obj["resolution"] == ("closed-relations" if i in REFRESH else INVALID.get(i, "registration"))
            and not any(k.startswith("output") for k in row),
            (i, row),
        )
        if i in REFRESH:
            require(
                row["diagnostic"]["code"] == obj["obstruction"] == "destination.missing_relation"
                and row["refutation"] == "closed-destination-relation"
                and obj["missingRelation"] == ["witness_1"]
                and not obj["obligations"],
                (i, row),
            )
        elif i in INVALID:
            require(
                row["diagnostic"]["code"] == "destination." + INVALID[i]
                and row["refutation"] == "query-destination"
                and not obj["obligations"],
                (i, row),
            )
        else:
            fields = (
                ["tableNamespace", "viewDefinitions"]
                if i in TEMP
                else ["materializationState"]
                + (["executeIntoState"] if i in QUERY + EXEC else [])
                + (["preparedState"] if i in EXEC else [])
            )
            require(
                row["diagnostic"]["code"] == code
                and [x["field"] for x in obj["obligations"]] == fields
                and all(x["type"] for x in obj["obligations"]),
                (i, row),
            )
        if i in REFRESH:
            require(obj["concurrently"] == ("CONCURRENTLY" in q), (i, obj))
        else:
            persistence = "temporary" if "TEMP" in q else "unlogged" if "UNLOGGED" in q else "permanent"
            require(
                obj["guarded"] == ("IF NOT EXISTS" in q)
                and obj["persistence"] == persistence
                and obj["aliases"] == (["witness_1"] if i in (2011, 2028) else [])
                and obj["accessMethod"] == ("witness_1" if "USING" in q else None)
                and obj["tablespace"] == ("witness_1" if "TABLESPACE" in q else None),
                (i, obj),
            )
        require(obj["withData"] == ("WITH NO DATA" not in q), (i, obj))
        if i in EXEC:
            require(obj["prepared"] == "witness_1" and obj["argumentCount"] == int("DEFAULT" in q), (i, obj))
    return pairs


def temp_env(db, before):
    ns = before["tableNamespace"]
    (temp,) = db.execute("SELECT nspname FROM pg_namespace WHERE oid=pg_my_temp_schema()").fetchone()
    require(temp in ns["namespaces"] and temp in ns["createSchemas"], "wrong temporary schema")
    return dict(tables=before["tables"], tableNamespace=ns, viewDefinitions=dict(DETAILS, temporarySchema=temp))


def refresh_env(db, env, indexed):
    db.execute("CREATE MATERIALIZED VIEW witness_1 AS SELECT 1 AS i")
    if indexed:
        db.execute("CREATE UNIQUE INDEX witness_index ON witness_1(i)")
    indexes = (
        [
            dict(
                unique=True,
                immediate=True,
                valid=True,
                btree=True,
                hasPredicate=False,
                attributes=[1],
                keyCount=1,
                nullsNotDistinct=False,
                simpleEquality=True,
            )
        ]
        if indexed
        else []
    )
    seen = db.execute(
        """SELECT indisunique,indimmediate,indisvalid,amname,indpred IS NOT NULL,
        indkey::text,indnkeyatts,indnullsnotdistinct,opcname
        FROM pg_index JOIN pg_class ON indexrelid=oid JOIN pg_am ON relam=pg_am.oid
        JOIN pg_opclass ON indclass[0]=pg_opclass.oid WHERE indrelid='public.witness_1'::regclass"""
    ).fetchall()
    require(
        seen == [(True, True, True, "btree", False, "1", 1, False, "int4_ops")] * int(indexed)
        and db.execute("TABLE public.witness_1").fetchall() == [(1,)],
        seen,
    )
    state = env["materializationState"]
    state["types"] = [ENTRY, dict(schema="public", name="_witness_1")]
    state["stores"] = [
        dict(
            id=ENTRY,
            owner=state["actor"],
            readers=[],
            columns=[dict(name="i", type="INTEGER", nullable=True, collation=None)],
            rows=[["1"]],
            definition="SELECT 1 AS i",
            aliases=[],
            populated=True,
            indexes=indexes,
        )
    ]


def compare(case, row, observation, env):
    i, q = case
    code, result = observation
    if code != "00000":
        legacy = {
            "materialization.schema": "3F000",
            "materialization.concurrent": "55000",
            "materialization.permission": "42501",
        }
        if row.get("diagnostic", {}).get("code") in legacy:
            require(
                row["status"] == "invalid"
                and legacy[row["diagnostic"]["code"]] == code
                and not any(k.startswith("output") for k in row),
                (case, row),
            )
            return
        tables.compare(row, observation, case, "destination", env)
        return
    require(
        row["status"] == "valid" and row["evidence"] == "declarative-derivation" and row["externalConditions"],
        (case, row.get("diagnostic")),
    )
    if q.startswith("EXPLAIN"):
        typ = "json" if "JSON" in q else "text"
        require(
            row["outputColumns"] == [dict(name="QUERY PLAN", type=typ, nullable=False)],
            (case, row["outputColumns"]),
        )
    if i in PLAN + [4899, 4900, -1, -3, -5, -9]:
        require(
            row["catalogUnchanged"]
            and "outputMaterializationState" not in row
            and "outputTablePlacement" not in row
            and len(result) == len(env["materializationState"]["stores"]),
            case,
        )
    elif i in TEMP:
        temp = env["viewDefinitions"]["temporarySchema"]
        (dst,) = [t for t in row["outputCatalog"]["tables"] if t["schema"] == temp]
        (stored,) = [r for r in result if r[0] == temp]
        require(
            not row["catalogUnchanged"]
            and row["relationPersistence"] == stored[2] == "t"
            and stored[1] == "r"
            and stored[8:] == [0, None, 1]
            and not dst["columns"]
            and dst["name"] == "witness_1"
            and [temp, "witness_1"] in row["outputTableNamespace"]["relations"],
            case,
        )
    elif i in REFRESH:
        (item,) = row["outputMaterializationState"]["stores"]
        (entry,) = result
        require(
            item["id"] == ENTRY
            and entry[1:3] == ["m", "p"]
            and item["populated"] == entry[4] == (i != 2035)
            and item["rows"] == [["1"]] * entry[-1]
            and item["indexes"] == env["materializationState"]["stores"][0]["indexes"],
            (case, item, entry),
        )
    elif i in (2012, 2018, 2029, 2031):
        (entry,) = result
        (relation,) = row["outputMaterializationState"]["stores"]
        require(
            relation["id"] == ENTRY
            and entry[1] == ("r" if i < 2029 else "m")
            and relation["rows"] == [[]] * entry[-1]
            and row["outputTablePlacement"]
            == dict(
                schema="public",
                name="witness_1",
                persistence="p",
                accessMethod=entry[5],
                tablespace=entry[6],
                options=[],
                onCommit=None,
            ),
            (case, entry),
        )
    else:
        tables.compare(row, observation, case, "destination", env)


# A guarded destination can skip its physical checks. EXPLAIN reaches
# those checks only under ANALYZE. SELECT INTO uses the physical
# inventory when planned, and a separate namespace for direct creation.
CONTROLS = [
    "EXPLAIN SELECT INTO TEMP witness_1",
    "EXPLAIN ANALYZE SELECT INTO TEMP witness_1",
    "EXPLAIN CREATE TABLE witness_1 WITH (unrecognized) AS SELECT",
    "EXPLAIN ANALYZE CREATE TABLE witness_1 WITH (unrecognized) AS SELECT",
    "EXPLAIN CREATE TABLE witness_1 ON COMMIT DROP AS SELECT",
    "EXPLAIN ANALYZE CREATE TABLE witness_1 ON COMMIT DROP AS SELECT",
    "CREATE TABLE IF NOT EXISTS witness_1 ON COMMIT DROP AS SELECT",
    "CREATE TABLE IF NOT EXISTS witness_1 WITH(unrecognized) AS SELECT",
    "EXPLAIN CREATE TABLE witness_1 (a) AS SELECT",
    "EXPLAIN ANALYZE CREATE TABLE witness_1 (a) AS SELECT",
    "CREATE TABLE IF NOT EXISTS witness_1 (a) AS SELECT",
]
CONTROL_DIGEST = "e93d4b1c0daef7812bf9068c85f5fad14f01904fe22c930252e3b282f43b709d"


def controls(binary, path, db):
    left = typed(binary, path, CONTROLS, dict(tables=[]))
    pairs = [(-i, q, r["canonical"]) for i, (q, r) in enumerate(zip(CONTROLS, left, strict=True), 1)]
    require(digest(pairs) == CONTROL_DIGEST, "changed destination controls")
    for (i, q, c), row in zip(
        pairs, replay(binary, path, pairs, dict(tables=[]), [-1, -2, -3, -4, -5, -10]), strict=True
    ):
        if i == -11:
            row = transitions.confirm(row, "42601")
        if i in (-1, -2, -7, -8, -9):
            from check_schema_materialization_cli import check_decision
            row = check_decision(row, {-7: "42P16", -8: "22023"}.get(i, "00000"))
        report = row["staticContract"]
        why = {-4: "heap-flag", -6: "on-commit", -10: "aliases"}.get(i, "registration")
        if i in (-3, -5):
            # Planning an unexecuted CTAS leaves the registration obligations intact.
            require(
                row["status"] == "valid" and row["controlQuery"] == dict(rule="plan-only", sqlstate=None)
                and row["profile"] == "sqlean-pg16-control-query-utility-v0.1"
                and row["evidence"] == "declarative-derivation" and row["externalConditions"]
                and row["priorDiagnostic"]["code"] == "query_materialization.coverage"
                and row["catalogUnchanged"] is True and row["explainedDestination"] is None
                and row["outputColumns"] == [dict(name="QUERY PLAN", type="text", nullable=False)]
                and row["outputCollations"] == ["default"] and report["mode"] == "plan"
                and report["operation"] == "create-table" and report["resolution"] == why
                and report["status"] == "unsupported"
                and [o["field"] for o in report["obligations"]] == ["materializationState", "executeIntoState"],
                (i, row),
            )
            continue
        require(
            report["resolution"] == why
            and row["status"] == ("unsupported" if why == "registration" else "invalid"),
            (i, row),
        )
        if i in (-1, -2):
            require(
                report["operation"] == "select-into"
                and [o["field"] for o in report["obligations"]] == ["materializationState", "executeIntoState"],
                (i, report),
            )
    for occupied in [False, True]:
        with db.transaction(force_rollback=True):
            db.execute(WARMUP)
            if occupied:
                db.execute("CREATE TABLE public.witness_1(witness_1 int)")
            env = tables.destinations(db, tables.inventory(db))
            for (i, q, c), row in zip(pairs, replay(binary, path, pairs, env), strict=True):
                result = tables.observe(db, "destination", q)
                require(result == tables.observe(db, "destination", c), ("control rendering", i))
                compare((i, q), row, result, env)
                if i in (-7, -8, -11):
                    require(
                        (result[0] == "00000") == occupied and (not occupied or row["catalogUnchanged"]),
                        (i, result),
                    )
                if i in (-1, -3, -5, -9) and not occupied:
                    require(result == ("00000", []), (i, result))


def redundant_registry(binary, path, pairs):
    # Combining a snapshot embedded in the schema with a separate file is ambiguous.
    registry = path.with_name("prepared.json")
    registry.write_text(json.dumps(REGISTRY))
    for i, q, c in pairs:
        if i not in (365, 4899):
            continue
        for tier, text, status in [("contract", q, "invalid"), ("checked", c, "rejected")]:
            result = subprocess.run(
                [binary, "--assurance", tier, "--schema", path, "--prepared-state", registry],
                input=text,
                text=True,
                capture_output=True,
                timeout=30,
            )
            row = json.loads(result.stdout)
            require(
                result.returncode == EXIT_CODES[status]
                and not result.stderr
                and row["status"] == status
                and row["diagnostic"]["code"] == "prepared_registry"
                and "outputMaterializationState" not in row,
                (i, row),
            )


def registered(binary, path, db, pairs):
    observed = defaultdict(set)
    count = Counter()

    def run(ids, env, checks=()):
        cases = [p for p in pairs if p[0] in ids]
        rows = replay(binary, path, cases, env, checks)
        states = {}
        for (i, q, c), row in zip(cases, rows, strict=True):
            outcome = tables.observe(db, "destination", q)
            require(outcome == tables.observe(db, "destination", c), ("native rendering", i))
            compare((i, q), row, outcome, env)
            states[i] = outcome[0]
            observed[i].add(outcome[0])
            count[outcome[0]] += 1
        return states

    for label in ["empty", "public"]:
        with db.transaction(force_rollback=True):
            db.execute(WARMUP)
            if label == "public":
                db.execute("CREATE TABLE public.witness_1(witness_1 int)")
            initial = tables.inventory(db)
            env = tables.destinations(db, initial)
            states = run(MAT + QUERY + EXEC + PLAN, env, [2015, 4862])
            states.update(run(TEMP, temp_env(db, initial), [5470]))
            require(digest([(i, states[i]) for i in IDS]) == STATES[label], (label, states))
    with db.transaction(force_rollback=True):
        db.execute(WARMUP)
        db.execute("CREATE TEMP TABLE witness_1()")
        (ns,) = db.execute(tables.NAMESPACE_SQL).fetchone()
        env = temp_env(db, dict(tables=[], tableNamespace=ns))
        env["tables"] = [
            dict(
                name="witness_1",
                schema=env["viewDefinitions"]["temporarySchema"],
                columns=[],
                exposeUnqualified=True,
            )
        ]
        require(set(run(TEMP, env).values()) == {"42P07"}, "temporary destination collisions")
    with db.transaction(force_rollback=True):
        db.execute(WARMUP)
        db.execute("SET LOCAL search_path=missing")
        (ns,) = db.execute(tables.NAMESPACE_SQL).fetchone()
        env = tables.destinations(db, dict(tables=[], tableNamespace=ns))
        require(
            ns["creationSchema"] is None
            and set(run(PLAN + [i for i in MAT if i not in REFRESH], env).values()) == {"3F000"},
            "absent creation schema includes plan-only and guarded commands",
        )
    with db.transaction(force_rollback=True):
        db.execute("CREATE ROLE guest; REVOKE TEMP ON DATABASE postgres FROM PUBLIC; SET LOCAL ROLE guest")
        (ns,) = db.execute(tables.NAMESPACE_SQL).fetchone()
        env = tables.destinations(db, dict(tables=[], tableNamespace=ns))
        site = env["executeIntoState"]
        require(site["temporarySchema"] is None and not site["temporaryPrivilege"], "unexpected TEMP grant")
        run(QUERY + [56, 2011, 2028], env)
    with custom_placement(db):
        db.execute(WARMUP)
        env = tables.destinations(db, tables.inventory(db))
        require(
            db.execute("SELECT amhandler::text FROM pg_am WHERE amname='witness_1'").fetchone()
            == ("heap_tableam_handler",),
            "custom handler",
        )
        for row in replay(binary, path, [p for p in pairs if p[0] in (2012, 2029)], env):
            require(row["status"] == "unsupported", "unregistered handler")
        env["executeIntoState"]["heapMethods"] = ["witness_1"]
        require(
            set(run([2012, 2018, 2029, 2031], env, [2012, 2031]).values()) == {"00000"}, "registered placement"
        )
        for bad in [["witness_1", "witness_1"], ["btree"], ["absent"]]:
            env["executeIntoState"]["heapMethods"] = bad
            (row,) = replay(binary, path, [p for p in pairs if p[0] == 2012], env)
            require(row["status"] != "valid" and "outputTablePlacement" not in row, (bad, row))
    for indexed in [False, True]:
        with db.transaction(force_rollback=True):
            db.execute(WARMUP)
            env = tables.destinations(db, tables.inventory(db))
            refresh_env(db, env, indexed)
            states = run(REFRESH, env, [2032])
            require(states[2032] == ("00000" if indexed else "55000"), "concurrent refresh index")
    with db.transaction(force_rollback=True):
        db.execute(WARMUP)
        env = tables.destinations(db, tables.inventory(db))
        try:
            db.execute(REGISTRY["statements"][0]["sql"])
            require(
                db.execute("SELECT name,parameter_types::text FROM pg_prepared_statements").fetchall()
                == [("witness_1", "{}")],
                "prepared snapshot",
            )
            env["preparedState"] = deepcopy(REGISTRY)
            require(set(run(EXEC, env, [365, 4899, 4916]).values()) == {"00000"}, "registered prepared SELECT")
            redundant_registry(binary, path, pairs)
            env["executeIntoState"]["otherPrepared"] = ["witness_1"]
            (row,) = replay(binary, path, [p for p in pairs if p[0] == 365], env)
            require(row["status"] == "invalid" and row["diagnostic"]["code"] == "execute_into.catalog", row)
            env["executeIntoState"]["otherPrepared"] = []
            env["preparedState"]["statements"][0]["outputColumns"] = [{}]
            (row,) = replay(binary, path, [p for p in pairs if p[0] == 365], env)
            require(row["status"] == "invalid" and row["diagnostic"]["code"] == "prepared_registry", row)
        finally:
            db.execute("DEALLOCATE witness_1")
    for i in IDS:
        require(
            ("00000" in observed[i]) == (i not in INVALID) and bool(observed[i] - {"00000"}), (i, observed[i])
        )
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    with TemporaryDirectory() as root:
        path = Path(root) / "catalog.json"
        pairs = compact(args.binary, path)
        with local_cluster(args.local_bin) as db:
            counts = registered(args.binary, path, db, pairs)
            controls(args.binary, path, db)
    print(
        "Passed 92 query-destination pairs with seven structural exclusions, four absent targets "
        "and 85 full-catalog success/error comparisons.",
        dict(counts),
    )


if __name__ == "__main__":
    main()
