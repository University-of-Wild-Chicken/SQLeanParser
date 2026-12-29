#!/usr/bin/env python3
"""Validate overload lookup and graph deletion on an isolated PostgreSQL 16.15 cluster."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg
from psycopg import sql

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, compare_typed, direct, paired
from check_domain_production_pairs_cli import digest
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY, corpus

INDICES = [
    8833, 8846, 8849, 8855, 8856, 8869, 8871, 8873, 8875, 8876, 8877, 8878, 8879, 8880, 8891, 8897, 8902,
    8905, 8914, 8920, 8921, 8922, 8923, 8932, 8933, 8935, 8953, 8954, 8955, 8959, 8960, 8961, 8963, 8964,
    8968, 8969, 8971, 8975, 8976, 8978, 9151, 9155, 9156, 9157, 9158, 9161, 9375, 10498, 29240, 29248,
    29252, 29254, 29275, 29288, 29292, 29296, 29307, 29309, 29310, 29311, 29312, 29313, 29314, 29315,
    29320, 29331, 29338, 29353, 29358, 29359, 29360, 29361, 29362, 29363, 29364, 29365, 29371, 29393,
    29395, 29485, 29487, 29488, 29501,
]
PAIRS = "cfedb8cc4a530a30da74e1225af6df3bc3150fcf35630858af9bb13cd0aaa6e7"
TREES = "e641d532afd7b7f06ad46c49fec25e7bd7707d72ed7fa45ce4cacbc94ced2e37"
PRIOR = "255acf7d45edf74f2dcb43993456da0d4b1e0a649ac2b5254b0d206d05f24081"
PROFILE = "sqlean-pg16-routine-drop-catalog-v0.1"
TYPES = {"int4": 23, "int8": 20, "float8": 701, "text": 25, "_int4": 1007,
         "anyarray": 2277, "internal": 2281, "anyelement": 2283, "anyrange": 3831,
         "anycompatiblemultirange": 4538, "anycompatible": 5077, "anycompatiblearray": 5078,
         "anycompatiblerange": 5080}


def changed():
    texts = corpus()
    return {texts[i]: ("valid", None) for i in INDICES}


def requests(cmd):
    def arg(a):
        ref = a["type"]["named"]["type"]
        base = ref["base"]["name"]
        name = base["named"]["identifier"] if isinstance(base, dict) else "int4" if base == "int" else base
        return "_" + name if ref["bounds"] else name

    targets = [cmd["first"], *cmd["rest"]]
    return [dict(kind="p" if cmd["kind"] == "procedure" else "f", name=t["path"][0],
                 inputTypes=[arg(a) for a in t["arguments"] or [] if a["mode"] != "output"],
                 signatureOmitted=t["arguments"] is None) for t in targets]


def domains(rows):
    return list(dict.fromkeys(t for r in rows for t in r["inputTypes"] if t not in TYPES))


def inspect(cmd, row):
    plan = row["routineDropAction"]
    targets = requests(cmd)
    require(row["status"] == "valid" and row["evidence"] == "declarative-derivation"
            and row["profile"] == PROFILE and row["outputColumns"] == []
            and not {"diagnostic", "catalogUnchanged", "outputRoutineDropState"} & row.keys()
            and len(row["externalConditions"]) == 3, row)
    require(plan["schema"] == "public" and plan["remove"] == targets
            and plan["domainsOverInt4"] == domains(targets), plan)
    graph = plan["routineDropState"]
    objects = graph["names"]["owners"]["objects"]
    typeids = {o["name"]: o["oid"] for o in objects if o["catalog"] == "pg_type"}
    require(typeids == {**TYPES, **{n: 16384 + i for i, n in enumerate(domains(targets))}}, typeids)
    ids = []
    for item, obj in zip(targets, [o for o in objects if o["catalog"] == "pg_proc"], strict=True):
        require(obj["name"] == item["name"] and obj["kind"] == item["kind"]
                and obj["args"] == [typeids[t] for t in item["inputTypes"]]
                and obj["owner"] == "sqlean_test" and obj["schema"] == "public", obj)
        ids.append(obj["oid"])
    require(graph["closed"] == [dict(catalog="pg_proc", oid=i, subId=0) for i in ids] and not graph["pinned"], graph)
    return graph


def previous(row):
    extra = {"staticContract": row["staticContract"]} if "staticContract" in row else {}
    message = ("Supply routine identities, ownership and deletion dependencies" if extra else
               "Supply PostgreSQL routine and dependency addresses")
    return dict(assurance="declarative", diagnostic=dict(code="routine_drop.catalog", message=message),
                evidence="none", profile=PROFILE, **extra, status="unsupported")


def generated(i, item):
    """Check the production probes before specializing their older registry requests."""
    row = item["static"]
    cmd = item["ast"]["routineRemoval"]["command"]
    repeated = {3549, 3550, 4077, 4080, 4083, 4086, 4089}
    pinned_names = {3559, 3567, 3568, 3572, 3573}
    if i in repeated | pinned_names:
        from check_role_routine_lookup_cli import EXPECTED, restore
        row = restore(row, EXPECTED[i])
        require(row["status"] == "unsupported" and code(row) == "routine_drop.catalog", (i, row))
        return row
    inspect(cmd, row)
    return previous(row)


def install(db, targets):
    for name in domains(targets):
        db.execute(sql.SQL("CREATE DOMAIN public.{} AS int").format(sql.Identifier(name)))
    for r in targets:
        names = r["inputTypes"]
        args = sql.SQL(",").join(sql.Identifier("pg_catalog" if n in TYPES else "public", n) for n in names)
        name = sql.Identifier("public", r["name"])
        if names == ["internal"]:
            # Exact signature of the built-in. Only exercise catalog lookup and deletion.
            statement = sql.SQL("CREATE FUNCTION {}({}) RETURNS int LANGUAGE internal AS 'int4recv'")
        elif r["kind"] == "p":
            statement = sql.SQL("CREATE PROCEDURE {}({}) LANGUAGE SQL AS 'SELECT 1'")
        else:
            statement = sql.SQL("CREATE FUNCTION {}({}) RETURNS int LANGUAGE SQL AS 'SELECT 1'")
        db.execute(statement.format(name, args))


def observe(db, text, targets):
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL search_path=pg_catalog,public")
        if targets:
            install(db, targets)
        installed = list(db.execute("""
          SELECT p.proname, p.prokind, p.proowner=current_user::regrole,
                 ARRAY(SELECT t.typname::text FROM unnest(p.proargtypes) WITH ORDINALITY a(id,i)
                       JOIN pg_type t ON t.oid=a.id ORDER BY a.i)
          FROM pg_proc p WHERE p.pronamespace='public'::regnamespace ORDER BY p.oid"""))
        require(installed == [(r["name"], r["kind"], True, r["inputTypes"]) for r in targets], installed)
        deps = list(db.execute("""
          SELECT p.proname,d.refclassid::regclass::text,
                 CASE WHEN d.refclassid='pg_type'::regclass THEN d.refobjid::regtype::text
                      ELSE d.refobjid::regnamespace::text END,d.deptype
          FROM pg_proc p JOIN pg_depend d ON d.classid='pg_proc'::regclass AND d.objid=p.oid
          WHERE p.pronamespace='public'::regnamespace"""))
        expected = [(r["name"], "pg_namespace", "public", "n") for r in targets]
        expected += [(r["name"], "pg_type", t, "n") for r in targets for t in set(r["inputTypes"]) if t not in TYPES]
        require(sorted(deps) == sorted(expected), (text, deps))
        try:
            db.execute(text, prepare=True)
        except psycopg.Error as exc:
            return exc.sqlstate
        require(db.execute("SELECT count(*) FROM pg_proc WHERE pronamespace='public'::regnamespace").fetchone()
                == (0,), text)
        return "00000"


def replay(args, path, db):
    texts = corpus()
    source = [texts[i] for i in INDICES]
    forms, rows = paired(args.binary, path, EMPTY, source)
    pairs = list(zip(INDICES, source, forms, strict=True))
    asts = [item["ast"] for item in compare_typed(args.binary, path, source)]
    require(len(set(INDICES)) == 83 and digest(pairs) == PAIRS and digest(asts) == TREES, "unreviewed removal")
    earlier = rows if args.baseline else [previous(row) for row in rows]
    require(digest(earlier) == PRIOR and all(r["status"] == "unsupported" and code(r) == "routine_drop.catalog"
            for r in earlier), "routine lookup reports changed")
    require(paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), source)[1] == rows, "raw variable drift")
    results = []
    for (i, q, form), ast, row in zip(pairs, asts, rows, strict=True):
        cmd = ast["routineRemoval"]["command"]
        targets = requests(cmd)
        pre = observe(db, q, [])
        require(pre == observe(db, form, []) and pre in ("00000", "42883", "42704"), (i, pre))
        for text in [q, form]:
            result = observe(db, text, targets)
            require(result == "00000", (text, result))
        if not args.baseline:
            graph = inspect(cmd, row)
            bound, = paired(args.binary, path, dict(EMPTY, routineDropState=graph), [q])[1]
            require(bound["status"] == "valid" and bound["removedAddresses"] == graph["closed"]
                    and not bound["outputRoutineDropState"]["closed"]
                    and not bound["outputRoutineDropState"]["dependencies"]
                    and not any(o["catalog"] == "pg_proc"
                                for o in bound["outputRoutineDropState"]["names"]["owners"]["objects"]), bound)
        results.append(dict(index=i, sql=q, canonical=form, static=row, initial=pre, native=result))
    path.write_text(json.dumps(EMPTY))
    direct(args.binary, path, pairs, rows)
    return results


def controls(args, path, db):
    if args.baseline:
        return
    # In the compact witness, the name has a unique visible nullary
    # overload. Supplying a second overload or a dependent changes the result.
    request = "DROP FUNCTION effect_probe"
    row, = paired(args.binary, path, EMPTY, [request])[1]
    plan = row["routineDropAction"]
    require(plan["remove"] == [dict(kind="f", name="effect_probe", inputTypes=[], signatureOmitted=True)], row)
    graph = plan["routineDropState"]
    with db.transaction(force_rollback=True):
        install(db, plan["remove"])
        for setup, state in [
            ("CREATE FUNCTION public.effect_probe(int) RETURNS int LANGUAGE SQL AS 'SELECT 1'", "42725"),
            ("CREATE VIEW tied_probe AS SELECT public.effect_probe()", "2BP01"),
        ]:
            with db.transaction(force_rollback=True):
                db.execute(setup)
                try:
                    db.execute(request)
                except psycopg.Error as exc:
                    require(exc.sqlstate == state, exc)
                else:
                    raise AssertionError((setup, request, state))
    empty = dict(EMPTY, routineRegistry=dict(searchPath=["public"], definitions=[]))
    unbound, = paired(args.binary, path, empty, [request])[1]
    require(code(unbound) == "postgresql.42883" and "routineDropAction" not in unbound, unbound)
    addr, = graph["closed"]
    dependent = dict(catalog="pg_rewrite", oid=40000, subId=0)
    edge = dict(dependent=dependent, referenced=addr, kind="n")
    env = dict(EMPTY, routineDropState=dict(graph, additional=[dependent], closed=[addr, dependent],
                                           dependencies=graph["dependencies"] + [edge]))
    refused, cascade = paired(args.binary, path, env, [request, request + " CASCADE"])[1]
    require(code(refused) == "postgresql.2BP01" and "routineDropAction" not in refused
            and cascade["status"] == "valid" and cascade["removedAddresses"] == [addr, dependent], (refused, cascade))
    for sql_text in [request + ", effect_probe", "DROP FUNCTION current_schema"]:
        report, = paired(args.binary, path, EMPTY, [sql_text])[1]
        require("routineDropAction" not in report, report)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", required=True, type=Path)
    p.add_argument("--baseline", action="store_true")
    p.add_argument("--report-json", type=Path)
    args = p.parse_args()
    h = sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "drop.json"
        require(db.info.server_version == 160015, db.info.server_version)
        records = replay(args, path, db)
        controls(args, path, db)
    counts = Counter(r["static"]["status"] for r in records)
    require(h == sha256(args.binary.read_bytes()).hexdigest(), h)
    if args.report_json:
        report = dict(parserSha256=h, postgres=160015, baseline=args.baseline, counts=counts, records=records,
                      pairSha256=PAIRS, treeSha256=TREES)
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("83 PostgreSQL 16.15 routine removals", dict(counts))


if __name__ == "__main__":
    main()
