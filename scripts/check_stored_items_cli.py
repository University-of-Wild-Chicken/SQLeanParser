#!/usr/bin/env python3
"""Index keys, predicates, INCLUDE and statistics on a private PostgreSQL 16.15 server."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import NAMESPACE, code, digest, direct, paired, relation_names
from check_index_definitions_cli import INSPECT, PROFILE as INDEX_PROFILE
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import EMPTY, probes
from check_statistics_cli import CATALOG, PROFILE as STATS_PROFILE

INDEX = (3394, 3400, 3401, 3402, 3405, *range(3411, 3416), 3417, 3418, *range(3425, 3432),
         *range(3434, 3476), *range(3477, 3493), *range(3494, 3503), 3504, 3505, 3507, 3508, 18217)
STATS = (43, 78, 261, 315, 473, 474, 1903, 1904, 1906, 1907, 1908, *range(1910, 1958),
         *range(1959, 1975), *range(1976, 1990), 18212)
REVIEWED = ("14b4153a977a457ef185ecb9ed7e0d7ee24ad64ab09505d1e8886b1da1c614c4",
            "521e9690fd25f006265baa9940d8992cf03c3b24f96237e747571e1f76381e88")
# Competing failures distinguish range lookup, expression transformation,
# tablespace/options, ownership, existing names and plain attribute checks.
CONTROLS = [
    "CREATE INDEX ON witness_1(witness_1) INCLUDE ((DEFAULT))",
    "CREATE INDEX ON witness_1(no_col) INCLUDE ((DEFAULT))",
    "CREATE INDEX ON witness_1(witness_1) INCLUDE ((DEFAULT)) TABLESPACE absent",
    "CREATE INDEX ON witness_1((DEFAULT)) TABLESPACE absent",
    "CREATE INDEX ON witness_1((DEFAULT::absent)) TABLESPACE absent",
    "CREATE INDEX ON witness_1(witness_1) WITH (foo) TABLESPACE absent",
    "CREATE INDEX ON witness_1(no_col) WITH (foo)",
    "CREATE INDEX ON witness_1(witness_1) INCLUDE (x, (DEFAULT))",
    "CREATE INDEX ON witness_1(witness_1) INCLUDE ((DEFAULT), x)",
    "CREATE INDEX ON witness_1(no_col) INCLUDE ((DEFAULT)) WHERE DEFAULT",
    "CREATE INDEX ON witness_1(CURRENT_DATE) INCLUDE ((DEFAULT))",
    "CREATE INDEX ON witness_1((DEFAULT)) WHERE missing",
    "CREATE INDEX ON witness_1((missing)) WHERE DEFAULT",
    "CREATE INDEX ON witness_1((DEFAULT)) WHERE n",
    "CREATE INDEX ON witness_1((DEFAULT)) WITH (foo)",
    "CREATE INDEX ON witness_1((missing)) WITH (foo)",
    "CREATE INDEX ON witness_1(witness_1) WITH (foo)",
    "CREATE INDEX ON witness_1(witness_1) WITH (fillfactor)",
    "CREATE INDEX IF NOT EXISTS witness_1 ON witness_1(CURRENT_DATE)",
    "CREATE INDEX IF NOT EXISTS witness_1 ON witness_1(witness_1) INCLUDE ((DEFAULT))",
    "CREATE INDEX IF NOT EXISTS witness_1 ON witness_1(witness_1) WITH (foo)",
    "CREATE INDEX ON witness_1(CURRENT_DATE,absent)",
    "CREATE INDEX ON witness_1((n+1),absent)",
    "CREATE INDEX ON witness_1((n+1)) INCLUDE ((DEFAULT))",
    "CREATE INDEX ON witness_1(witness_1) INCLUDE ((n))",
    "CREATE INDEX ON witness_1(witness_1) INCLUDE ((n)) WITH (foo)",
    "CREATE INDEX ON witness_1(witness_1) INCLUDE (n DESC)",
    "CREATE INDEX ON witness_1(witness_1) INCLUDE (x DESC)",
    "CREATE INDEX ON witness_1(witness_1) INCLUDE (n COLLATE absent)",
    "CREATE INDEX ON witness_1(witness_1) WHERE count(*)>0",
    "CREATE INDEX ON witness_1(witness_1) WHERE CURRENT_DATE IS NULL",
    "CREATE INDEX ON witness_1((n+1)) WHERE CURRENT_DATE IS NULL",
    "CREATE INDEX ON witness_1((DEFAULT::int)) WHERE n",
    "CREATE INDEX ON witness_1(missing) WITH (fillfactor=0)",
    "CREATE INDEX ON witness_1(witness_1 COLLATE absent absent(foo))",
    "CREATE INDEX ON witness_1(witness_1 COLLATE \"C\" absent(foo))",
    "CREATE INDEX ON witness_1(witness_1 int4_ops(foo)) INCLUDE ((DEFAULT))",
    "CREATE INDEX ON witness_1(missing) WHERE CURRENT_DATE IS NULL",
    "CREATE INDEX ON witness_1(n) WITH (foo) WHERE CURRENT_DATE IS NULL",
    "CREATE INDEX ON witness_1(n) TABLESPACE absent WHERE CURRENT_DATE IS NULL",
    "CREATE INDEX ON witness_1(n) WITH (foo) WHERE count(*)>0",
    "CREATE INDEX ON witness_1(n) WITH (foo) WHERE n",
    "CREATE INDEX ON witness_1(n) INCLUDE ((DEFAULT)) WHERE CURRENT_DATE IS NULL",
    "CREATE INDEX ON witness_1(witness_1 int4_ops(foo),missing)",
    "CREATE STATISTICS witness_1 ON (DEFAULT) FROM witness_1",
    "CREATE STATISTICS IF NOT EXISTS witness_1 ON (DEFAULT) FROM witness_1",
    "CREATE STATISTICS IF NOT EXISTS witness_1 ON no_col FROM witness_1",
    "CREATE STATISTICS IF NOT EXISTS witness_1 ON (no_col) FROM witness_1",
    "CREATE STATISTICS ON (n), (DEFAULT) FROM witness_1",
    "CREATE STATISTICS ON no_col, (DEFAULT) FROM witness_1",
    "CREATE STATISTICS ON (no_col), (DEFAULT) FROM witness_1",
    "CREATE STATISTICS ON (DEFAULT), (no_col) FROM witness_1",
    "CREATE STATISTICS ext.bad ON no_col FROM witness_1",
    "CREATE STATISTICS ON witness_1, n FROM witness_1",
    "CREATE STATISTICS ON witness_1, (n + 1) FROM witness_1",
    "CREATE STATISTICS ON (DEFAULT::absent) FROM witness_1",
    "CREATE STATISTICS ON (DEFAULT::int) FROM witness_1",
    "CREATE STATISTICS ON (CURRENT_DATE) FROM witness_1",
    "CREATE STATISTICS ON (CURRENT_TIMESTAMP) FROM witness_1",
    "CREATE STATISTICS ON (CURRENT_DATE), CURRENT_DATE FROM witness_1",
    "ALTER STATISTICS IF EXISTS ext.bad SET STATISTICS -1",
    "CREATE STATISTICS IF NOT EXISTS witness_1 ON no_col, (n + 1) FROM witness_1",
    "CREATE STATISTICS IF NOT EXISTS witness_1 ON no_col, (CURRENT_TIMESTAMP) FROM witness_1",
    "CREATE STATISTICS IF NOT EXISTS witness_1 ON no_col, (DEFAULT) FROM witness_1",
    "CREATE STATISTICS IF NOT EXISTS witness_1 ON no_col, (no_col) FROM witness_1",
    "CREATE STATISTICS IF NOT EXISTS witness_1 ON no_col, ((SELECT 1)) FROM witness_1",
    "CREATE STATISTICS IF NOT EXISTS witness_1 ON (count(*)) FROM witness_1",
    "CREATE STATISTICS IF NOT EXISTS witness_1 ON (row_number() over ()) FROM witness_1",
    "CREATE STATISTICS ON CURRENT_TIME FROM witness_1",
    "CREATE STATISTICS ON (n + 1), (n + 1) FROM witness_1",
    "CREATE STATISTICS ON (LOCALTIME), (LOCALTIMESTAMP) FROM witness_1",
    "CREATE STATISTICS ON CURRENT_USER FROM witness_1",
    "CREATE STATISTICS ON (CURRENT_TIMESTAMP(3)) FROM witness_1",
    "CREATE STATISTICS ON (CURRENT_TIME(3)) FROM witness_1",
]
CONTROL_SPLIT = 44
REVIEWED_CONTROLS = "81184280460a515fcd1e3f199783525ffd53cf3e3beb8a55b44e00375b534571"
TABLE = "CREATE TABLE witness_1(witness_1 int,n int)"
SETUP = {
    "absent": [],
    "matched": [TABLE],
    "missing": ["CREATE TABLE witness_1(n int)"],
    "occupied": [TABLE, "CREATE SCHEMA witness_1",
                 "CREATE STATISTICS public.witness_1 ON witness_1,n FROM witness_1",
                 "CREATE STATISTICS witness_1.witness_1 ON witness_1,n FROM witness_1"],
    "reader": [TABLE, "CREATE ROLE ordinary NOLOGIN", "SET LOCAL ROLE ordinary"],
}
OUTCOMES = {
    "absent": "7b864e1b1c012768f5f0f773464174059c4506b065a02de3c63654fb28840d92",
    "matched": "3c45cc17996b4eb609f58be36e85f0e6acd1bdc2285e220b8e302813dc479075",
    "missing": "5392ffab8ea7c2db8e9ef8d0353d429abfe5c7c22bcc92061db8ccc8912fdf27",
    "occupied": "7432886acd7e6c2cef098b4fb0c00d90ab090bbdddc55f2fb76eb06ac2ed08ca",
    "reader": "de83adac491ad74997dfd20bd91a7b2656a6030a2fdfa9ea9dffdbbe0ddeae9f"
}
STAT_ROWS = CATALOG.replace("'items'", "'witness_1'").replace(
    "'public.items'::regclass", "to_regclass('public.witness_1')")
INDEX_ROWS = INSPECT.replace("i.relname={name}", "t.relname='witness_1'")
SPACES = """SELECT json_build_object('database',current_database(),'databaseSpace','pg_default',
  'effectiveSpace','pg_default','spaces',(SELECT json_agg(json_build_object('name',spcname,
  'canCreate',has_tablespace_privilege(oid,'CREATE')) ORDER BY oid) FROM pg_tablespace))"""


def names(db, ns, database):
    spellings = ["witness_1", "absent"]
    data = dict(database=database, namespaces=ns["schemas"], usableSchemas=ns["usableSchemas"],
                closedNames=spellings)
    for field, relation, attribute in (("routines", "pg_proc", "proname"), ("types", "pg_type", "typname"),
                                       ("relations", "pg_class", "relname"), ("collations", "pg_collation", "collname")):
        data[field] = [n for n, in db.execute(
            f"SELECT DISTINCT {attribute} FROM {relation} WHERE {attribute}=ANY(%s) ORDER BY 1", (spellings,))]
    data["btreeClasses"] = [list(row) for row in db.execute(
        """SELECT n.nspname,c.opcname FROM pg_opclass c JOIN pg_namespace n ON n.oid=c.opcnamespace
           JOIN pg_am a ON a.oid=c.opcmethod WHERE a.amname='btree' AND c.opcname=ANY(%s) ORDER BY 1,2""",
        (spellings,))]
    return data


def inventory(db):
    layout = db.execute(SPACES).fetchone()[0]
    table = db.execute("""SELECT relname,nspname,pg_get_userbyid(relowner),pg_table_is_visible(c.oid),
        ARRAY(SELECT attname FROM pg_attribute WHERE attrelid=c.oid AND attnum>0 ORDER BY attnum)
        FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace
        WHERE c.oid=to_regclass('public.witness_1')""").fetchone()
    tables, objects = [], []
    if table:
        name, schema, owner, visible, cols = table
        tables.append(dict(name=name, schema=schema, exposeUnqualified=visible,
                           columns=[dict(name=n, type="int", nullable=True) for n in cols]))
        objects.append(dict(id=dict(kind="table", name=name, schema=schema), owner=owner, columns=cols))
    ns = db.execute(NAMESPACE).fetchone()[0]
    who, roles = db.execute("SELECT session_user, ARRAY(SELECT rolname FROM pg_roles ORDER BY oid)").fetchone()
    acl = dict(database=layout["database"], currentUser=ns["actor"], sessionUser=who, roles=roles,
               namespaces=ns["schemas"], searchPath=ns["searchPath"], usableSchemas=ns["usableSchemas"],
               objects=objects, acl=[])
    stats = dict(creationSchema=ns["creationSchema"], createSchemas=ns["createSchemas"],
                 entries=db.execute(STAT_ROWS).fetchone()[0])
    more = names(db, ns, layout["database"])
    return (dict(tables=tables, indexLayout=layout, indexState=dict(indexes=[], otherRelations=[]), storedNames=more),
            dict(tables=tables, privilegeState=acl, statisticsState=stats, storedNames=more))


def observe(db, sql, stats):
    import psycopg
    with db.transaction(force_rollback=True):
        try:
            db.execute(sql, prepare=True)
        except psycopg.Error as exc:
            return exc.sqlstate, None
        data = db.execute(STAT_ROWS).fetchone()[0] if stats else db.execute(INDEX_ROWS).fetchall()
        return "00000", data


def check_output(row, after, stats, env):
    if stats:
        output = row["outputStatisticsState"]
        # The quote around the lowercase column in the arithmetic control
        # is the only deparser difference in this reviewed corpus.
        entries = [dict(e, expressions=['(n + 1)' if x == '("n" + 1)' else x for x in e["expressions"]])
                   for e in output["entries"]]
        output = dict(output, entries=sorted(entries, key=lambda e: (e["schema"], e["name"])))
        require(output == dict(env["statisticsState"], entries=after), ("statistics", output, after))
    else:
        require(row["indexCreated"] == bool(after) and len(after) <= 1, ("index creation", row, after))
        if after:
            [(entry, expr, predicate)] = after
            require(entry == row["requestedIndex"] and row["indexPredicate"] == predicate and
                    row["indexExpressions"] == ([] if expr is None else [expr]), ("index", row, after))


def checked(binary, path, env, cases):
    forms, rows = paired(binary, path, env, [source for _, source, _ in cases])
    require(forms == [form for _, _, form in cases], "canonical drift across catalogs")
    return rows


def native(db, binary, path, env, cases, label, stats):
    rows = checked(binary, path, env, cases)
    if label == "matched":
        subset = ((0, 2, 17, 28, -1, -17, -6, -7) if stats else (0, 1, 4, -1, -18, -8, -24))
        direct(binary, path, [cases[i] for i in subset], [rows[i] for i in subset])
    states = []
    for (i, source, form), row in zip(cases, rows, strict=True):
        observed = observe(db, source, stats)
        require(observed == observe(db, form, stats), ("different native outcome", label, i))
        state, after = observed
        states.append(state)
        expected = ("valid", None) if state == "00000" else ("invalid", "postgresql." + state)
        require((row["status"], code(row)) == expected and row["profile"] == (STATS_PROFILE if stats else INDEX_PROFILE),
                (label, i, source, expected, row))
        if state == "00000":
            check_output(row, after, stats, env)
        else:
            require(row["evidence"] == "none" and "outputStatisticsState" not in row and "requestedIndex" not in row, row)
    if label == "absent":
        count = len(STATS if stats else INDEX)
        fresh = checked(binary, path, None, cases[:count])
        for initial, state in zip(fresh, states[:count], strict=True):
            expected = ("valid", None) if state == "00000" else ("invalid", "postgresql." + state)
            require(initial["profile"] == "sqlean-pg16-initial-catalog-v0.1" and
                    (initial["status"], code(initial)) == expected, ("no supplied schema", initial))
            if state == "00000":
                require(initial["catalogUnchanged"] and initial["skipped"], initial)
    return states


def review(binary, path):
    source = probes() + probes(True)
    groups = []
    for ids, expected in zip((INDEX, STATS), REVIEWED, strict=True):
        inputs = [source[i]["sql"] for i in ids]
        forms, _ = paired(binary, path, EMPTY, inputs)
        group = list(zip(ids, inputs, forms, strict=True))
        require(digest(group) == expected, "unreviewed production pair")
        groups.append(group)
    forms, _ = paired(binary, path, EMPTY, CONTROLS)
    controls = list(zip(range(len(CONTROLS)), CONTROLS, forms, strict=True))
    require(digest(controls) == REVIEWED_CONTROLS, "unreviewed control")
    return groups, (controls[:CONTROL_SPLIT], controls[CONTROL_SPLIT:])


def compact(binary, path, groups):
    from check_maintenance_lookup_cli import inspect, previous
    from transition_replay import verdict

    for stats, cases in enumerate(groups):
        missing = "statistics.catalog" if stats else "index_definition.context"
        fields = (["privilegeState", "statisticsState"] if stats else ["indexState", "indexLayout"])
        absent = checked(binary, path, EMPTY, cases)
        blocked = [i for i, r in enumerate(absent) if code(r) == "stored.missing_table"]
        require(len(blocked) == (9 if stats else 14), ("missing table count", stats, blocked))
        for i in blocked:
            r = absent[i]
            proof = r["staticContract"]
            require(r["status"] == "invalid" and r["refutation"] == "closed-table-binding"
                    and proof["table"] == "witness_1" and proof["obstruction"] == code(r)
                    and proof["resolution"] == "closed-tables" and proof["obligations"] == [], r)
        direct(binary, path, [cases[i] for i in blocked], [absent[i] for i in blocked])
        table = dict(name="witness_1", columns=[dict(name="witness_1", type="integer")])
        rows = checked(binary, path, dict(EMPTY, tables=[table]), cases)
        for i, (before, after) in enumerate(zip(absent, rows, strict=True)):
            if i in blocked:
                require(code(after) == missing and after["status"] == "unsupported", cases[i])
            elif stats and cases[i][1].startswith("ALTER STATISTICS "):
                index = cases[i][0]
                state = "00000" if index in {261, 1987, 1988, 1989} else "3F000" if index == 1984 else "42704"
                inspect(before, dict(kind="statistics", state=state))
                require((before["status"], code(before)) == verdict(state) and after == previous(before),
                        ("statistics inventory", cases[i], before, after))
            else:
                require(after == before, ("unrelated target change", cases[i]))
        expected = ({"stored.default_marker": 65, "stored.dimensions": 8, missing: 17} if stats else
                    {"stored.default_marker": 70, "stored.immutability": 3, "stored.storage_option": 2,
                     "stored.include_expression": 2, missing: 14})
        require(Counter(code(r) for r in rows) == Counter(expected),
                ("compact coverage", stats, Counter(code(r) for r in rows)))
        sample = [next(i for i, r in enumerate(rows) if code(r) == tag) for tag in expected]
        direct(binary, path, [cases[i] for i in sample], [rows[i] for i in sample])
        for row in rows:
            contract = row["staticContract"]
            marker = code(row) == "stored.default_marker"
            bad = code(row) != missing
            refutation = "stored-expression" if marker else "stored-definition"
            require(row["status"] == contract["status"] == ("invalid" if bad else "unsupported") and
                    row["evidence"] == "none" and contract["markerExcludesTyping"] == marker and
                    row.get("refutation") == (refutation if bad else None) and
                    contract["resolution"] == ("catalog-independent-refutation" if bad else "registration") and
                    contract["kind"] == "stored-expression" and contract["stage"] == "catalog-check" and
                    contract["action"] == ("statistics" if stats else "index") and contract["conditions"] and
                    [o["field"] for o in contract["obligations"]] == fields, row)


def boundaries(db, binary, path, label, groups, controls, envs):
    snapshot = relation_names(db)
    for stats, cases in enumerate(groups):
        env = envs[stats]
        marked = [case for case in controls[stats] if case[0] in (0, 3, 4, 44, 45, 55)]
        calls = [case for case in cases if case[0] in (3425, 3426, 3427, 3434, 1917)]
        if label == "absent":
            rows = checked(binary, path, snapshot, marked + calls)
            require(all(code(r) == "postgresql.42P01" and r.get("refutation") == "stored-relation" for r in rows),
                    ("complete empty namespace", rows))
            direct(binary, path, marked[:1], rows[:1])
            continue
        rows = checked(binary, path, snapshot, marked + calls)
        require(all(code(r) == "stored.default_marker" for r in rows[:len(marked)]) and
                all(r["status"] == "unsupported" for r in rows[len(marked):]), ("visible source", rows))
        # Removing the closed projection must leave user names undecided.
        base = {k: v for k, v in env.items() if k != "storedNames"}
        deferred = calls + [case for case in marked if case[0] in (4, 55)]
        for partial in [base, dict(env, storedNames=dict(env["storedNames"], closedNames=[], types=[], relations=[]))]:
            rows = checked(binary, path, partial, deferred)
            for (i, _, _), row in zip(deferred, rows, strict=True):
                # Schema lookup can close before the operator class lookup.
                if i == 3427 and "storedNames" in partial:
                    require(code(row) == "postgresql.3F000", ("missing schema", row))
                else:
                    require(row["status"] == "unsupported", ("open names", row))
        # A claimed occurrence is insufficient to bind a routine.
        present = dict(env, storedNames=dict(env["storedNames"], routines=["witness_1"]))
        rows = checked(binary, path, present, [calls[-1]])
        require(rows[0]["status"] == "unsupported", ("routine overload", rows))
        if not stats:
            # A successful built-in class binding contradicts an explicitly empty projection.
            conflict = dict(env, storedNames=dict(env["storedNames"], closedNames=["witness_1", "absent", "int4_ops"]))
            class_case = [case for case in controls[stats] if case[0] == 36]
            row, = checked(binary, path, conflict, class_case)
            require(code(row) == "index_definition.environment", ("contradictory btree class", row))
        for malformed in [dict(env, storedNames={}),
                          dict(env, storedNames=dict(env["storedNames"], closedNames=["witness_1", "pg_class"])),
                          dict(env, storedNames=dict(env["storedNames"], closedNames=["witness_1", "C"])),
                          dict(env, storedNames=dict(env["storedNames"], database="elsewhere")),
                          dict(env, storedNames=dict(env["storedNames"], relations=[]))]:
            row, = checked(binary, path, malformed, marked[:1])
            require(row["status"] == "invalid" and code(row) ==
                    ("statistics.catalog" if stats else "index_definition.environment"), ("metadata", row))
        for compact_env in [dict(EMPTY, extra=True), dict(EMPTY, rawModeVariables=["x"]),
                            dict(EMPTY, tableNamespace=dict(snapshot["tableNamespace"], searchPath=["absent"]))]:
            row, = checked(binary, path, compact_env, marked[:1])
            require(row.get("refutation") not in ("stored-relation", "stored-expression", "stored-definition")
                    and row.get("staticContract", {}).get("kind") != "stored-expression", ("unsafe fallback", row))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--exe", type=Path, default=EXE)
    args = parser.parse_args()
    binary = args.exe.resolve()
    with TemporaryDirectory() as directory:
        path = Path(directory) / "schema.json"
        groups, controls = review(binary, path)
        compact(binary, path, groups)
        total = 0
        with local_cluster(args.local_bin) as db:
            for label, steps in SETUP.items():
                with db.transaction(force_rollback=True):
                    for step in steps:
                        db.execute(step)
                    envs = inventory(db)
                    if label in ("absent", "matched"):
                        boundaries(db, binary, path, label, groups, controls, envs)
                    states = []
                    # Index definitions require an owner in this profile.
                    for stats in ([1] if label == "reader" else [0, 1]):
                        cases = groups[stats] + controls[stats]
                        states.extend(native(db, binary, path, envs[stats], cases, label, stats))
                        require(inventory(db) == envs, ("catalog drift", label))
                    require(digest(states) == OUTCOMES[label], ("native outcomes", label, Counter(states)))
                    total += len(states)
        print(f"Stored expressions passed {len(INDEX)} index pairs, {len(STATS)} statistics pairs, "
              f"{len(CONTROLS)} controls, {total} PostgreSQL 16.15 pair/context checks")


if __name__ == "__main__":
    main()
