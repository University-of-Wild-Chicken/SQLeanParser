#!/usr/bin/env python3
"""Register the type from create_view.sql and check its dependent view in PostgreSQL 16.15."""
import argparse
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_polymorphic_search_path_cli import statements
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import INPUT, INPUT_SHA, describe
from check_structured_types_cli import snapshot
from check_supplied_composite_casts_cli import UPSTREAM, verify as verify_query
from check_supplied_composite_creation_cli import SITES, descriptor, inspect, verify as verify_type
from check_supplied_composite_views_cli import VIEW_PROFILE, verify as verify_view
from check_supplied_table_as_cli import PAIRS, prepare


FORMS = "a639064b415ee18ca837bc8d2b75a8f0aa8de7cbefe339002177b43a2decfe08"
NATIVE = "6bfe235b8a3dd1696df3a451bd5fcce868367f6fbe9c8de278889b5506667204"
PRIOR = "211a08cae76fba66b580e8cb45d290bd786d747cf16d7b6d925d0bd7b5e68f3c"
RETAINED = "783f13de383c79f43022f2aaf0650be423c571ecfbf8142ccbfb2210ab62e189"
TYPE = "nestedcomposite"
TARGET = "tt15v"
ROWS = [*PAIRS, (None, None)]
READ = {"query", "star_query"}
CHANGED = {"view", "qualified", "star", "unaliased", "repeated", "partial", "renamed",
           "duplicate", "labels", "excess"}
ERRORS = {"duplicate": "42701", "labels": "42701", "excess": "42601", "arity": "42846",
          "mismatch": "42846", "unknown": "42704", "occupied": "42P07", "foreign": "3F000"}


def fixtures(binary, path):
    src = dict(statements("src/test/regress/sql/create_view.sql"))
    for i in (74, 75):
        _, line, expected = SITES[i]
        require(sha256(src[line].encode()).hexdigest() == expected, ("changed fixture", i))
    query = src[666].split(" as ", 1)[1]
    require(src[669] == UPSTREAM == "select row(i.*::int8_tbl)::nestedcomposite from int8_tbl i;", src[669])
    repeated = "SELECT ROW(i)::nestedcomposite AS a, ROW(i.*::int8_tbl)::nestedcomposite AS b FROM int8_tbl i"
    sql = dict(
        registration=src[665], view=src[666], query=query, star_query=UPSTREAM,
        qualified="CREATE VIEW public.tt15v(v) AS SELECT CAST(ROW(i) AS public.nestedcomposite) "
                  "FROM public.int8_tbl AS i",
        star="CREATE VIEW tt15v AS " + UPSTREAM,
        unaliased="CREATE VIEW tt15v AS SELECT ROW(int8_tbl)::nestedcomposite AS item FROM int8_tbl",
        repeated="CREATE VIEW tt15v AS " + repeated,
        partial="CREATE VIEW tt15v(first_one) AS " + repeated,
        renamed="CREATE VIEW tt15v AS SELECT ROW(i)::nestedcomposite AS data FROM int8_tbl i(c,d)",
        duplicate="CREATE VIEW tt15v AS " + repeated.replace(" AS b ", " AS a "),
        labels="CREATE VIEW tt15v(a,a) AS " + repeated,
        excess="CREATE VIEW tt15v(a,b) AS " + query,
        arity="CREATE VIEW tt15v AS SELECT ROW(i,i)::nestedcomposite FROM int8_tbl i",
        mismatch="CREATE VIEW tt15v AS SELECT ROW(i)::nestedcomposite FROM int4_tbl i",
        copy="CREATE VIEW tt15v AS SELECT ROW(i)::nestedcomposite FROM int8_copy i",
        unknown="CREATE VIEW tt15v AS SELECT ROW(i)::unregistered FROM int8_tbl i",
        occupied="CREATE VIEW int8_tbl AS " + query,
        foreign="CREATE VIEW elsewhere.tt15v AS " + query,
        scalar="CREATE VIEW tt15v AS SELECT q1 FROM int8_tbl",
    )
    docs = typed(binary, path, list(sql.values()))
    forms = {}
    for (k, source), doc in zip(sql.items(), docs, strict=True):
        form = doc["canonical"]
        require(";" not in form.removesuffix(";") and doc["ast"], ("unexpected statement", k, form))
        forms[k] = (source, form, doc["ast"])
    return forms


def inventory(db, schema):
    # Close lookup for the source rows, composite, destination and automatic arrays.
    names = {t["name"] for t in schema["tables"]} | {TYPE, TARGET, "unregistered"}
    builtin = {"int2", "int4", "int8", "text", "float8", "name"}
    query = snapshot(names | {"_" + n for n in names} | builtin, builtin, names, collations=("C", "default"))
    query = query.replace("('app','later')", "('public')").replace(
        "('app'::regnamespace,'later'::regnamespace)", "('public'::regnamespace)")
    state, = db.execute(query).fetchone()
    catalog = state["catalog"]
    require(catalog["searchPath"] == ["pg_catalog", "public"] and catalog["creationSchema"] == "public",
            "unexpected creation path")
    return dict(schema, structuredTypeState=state)


def registered(db, env):
    state = env["structuredTypeState"]
    names = {t["name"]: t for t in state["catalog"]["types"] if t["schema"] == "public"}
    sources = {t["name"] for t in env["tables"]}
    require(set(names) == (sources | {TYPE}) | {"_" + n for n in sources | {TYPE}}
            and set(map(tuple, state["existingRelations"])) == {("public", n) for n in sources | {TYPE}}
            and "public" in state["createSchemas"], "unexpected public inventory")
    for n in sources | {TYPE}:
        row, array = names[n], names["_" + n]
        require(row["defined"] and row["kind"] == "c" and row["oid"] in state["typeUsage"]
                and row["arrayOid"] == array["oid"] and array["element"] == row["oid"], (n, row))
    rel, oid = db.execute("SELECT oid, reltype FROM pg_class WHERE oid='public.nestedcomposite'::regclass "
                          "AND relkind='c' AND relpersistence='p'").fetchone()
    attr = dict(name="x", oid=names["int8_tbl"]["oid"], modifier=-1, collation=0)
    require(names[TYPE]["oid"] == oid and state["composites"] == [dict(relation=rel, type=oid, attributes=[attr])],
            "registered type or field identity")
    return oid


def view(db, text, oid, error=None, *, scalar=False, companion=False):
    with db.transaction(force_rollback=True):
        try:
            db.execute(text, prepare=False)
        except psycopg.Error as exc:
            require(exc.sqlstate == error, (text, error, str(exc)))
            return dict(state=exc.sqlstate)
        require(error is None, ("unexpected view success", text, error))
        [(rel, array, definition, depends)] = db.execute("""
            SELECT c.oid, a.typname, pg_get_viewdef(c.oid, true), EXISTS (
              SELECT FROM pg_rewrite w JOIN pg_depend d ON d.classid='pg_rewrite'::regclass AND d.objid=w.oid
              WHERE w.ev_class=c.oid AND w.rulename='_RETURN' AND d.refclassid='pg_class'::regclass
                AND d.refobjid='public.int8_tbl'::regclass)
            FROM pg_class c JOIN pg_type t ON t.oid=c.reltype AND t.typrelid=c.oid AND t.typtype='c'
            JOIN pg_type a ON a.oid=t.typarray AND a.typelem=t.oid AND a.typnamespace=t.typnamespace
            WHERE c.oid='public.tt15v'::regclass AND c.relkind='v' AND c.relpersistence='p'
              AND t.typname=c.relname AND t.typnamespace=c.relnamespace""").fetchall()
        require(depends and definition and (array != "_tt15v") == companion, (text, array, definition))
        attrs = db.execute("""SELECT attname, atttypid, atttypmod, attcollation, attnotnull FROM pg_attribute
                              WHERE attrelid=%s AND attnum>0 AND NOT attisdropped ORDER BY attnum""", (rel,)).fetchall()
        require(attrs and all(row[1:] == (20 if scalar else oid, -1, 0, False) for row in attrs), (text, attrs))
        require(describe(db, "SELECT * FROM public.tt15v") == ["00000", [list(a[:3]) for a in attrs]], attrs)
        if scalar:
            columns = [dict(name="q1", type="bigint", nullable=True, collation=None)]
            data = db.execute("SELECT q1 FROM public.tt15v").fetchall()
            expected = [(x,) for x, _ in ROWS]
        else:
            columns = [dict(name=a[0], type='"public"."nestedcomposite"', nullable=True, collation=None,
                            typeIdentity=dict(name=TYPE, schema="public", array=False)) for a in attrs]
            # Use positional aliases so the value check is independent of label inference.
            labels = [f"v{i}" for i in range(len(attrs))]
            fields = ", ".join(f"(({n}).x).q1, (({n}).x).q2" for n in labels)
            data = db.execute(f"SELECT {fields} FROM public.tt15v AS t({','.join(labels)})").fetchall()
            expected = [item * len(attrs) for item in ROWS]
        require(Counter(data) == Counter(expected), ("projected values", text, data))
        return dict(state="00000", target=TARGET, array=array, definition=definition,
                    columns=columns, values=sorted(data, key=repr))


def native(db, schema, forms, spelling):
    def text(key):
        return forms[key][spelling]

    envs = {"before": inventory(db, schema)}
    seen = {"before": view(db, text("view"), None, "42704")}
    db.execute(text("registration"))
    seen["registration"] = dict(state="00000", descriptor=descriptor(db, forms["registration"][2]))
    envs["registered"] = inventory(db, schema)
    oid = registered(db, envs["registered"])
    for key in forms:
        if key in READ:
            state, fields = describe(db, text(key))
            require(state == "00000" and fields == [["row", oid, -1]], (key, fields))
            seen[key] = [state, [["row", TYPE, -1]]]
        elif key not in ("registration", "copy"):
            seen[key] = view(db, text(key), oid, ERRORS.get(key), scalar=key == "scalar")
    # A heap with identical fields has its own composite identity.
    with db.transaction(force_rollback=True):
        db.execute("CREATE TABLE public.int8_copy (LIKE public.int8_tbl)")
        source, = [t for t in schema["tables"] if t["name"] == "int8_tbl"]
        copied = dict(tables=[*schema["tables"], dict(source, name="int8_copy")])
        envs["copy"] = inventory(db, copied)
        require(registered(db, envs["copy"]) == oid, "changed type identity")
        seen["copy"] = view(db, text("copy"), oid, "42846")
    with db.transaction(force_rollback=True):
        db.execute("CREATE ROLE view_reader")
        db.execute("REVOKE CREATE ON SCHEMA public FROM PUBLIC")
        db.execute("GRANT USAGE ON SCHEMA public TO view_reader")
        db.execute("GRANT SELECT ON int8_tbl TO view_reader")
        db.execute("SET LOCAL ROLE view_reader")
        envs["denied"] = inventory(db, schema)
        state = envs["denied"]["structuredTypeState"]
        require(not state["catalog"]["superuser"] and "public" not in state["createSchemas"], "unexpected CREATE")
        seen["denied"] = view(db, text("view"), oid, "42501")
    with db.transaction(force_rollback=True):
        db.execute("CREATE TYPE public._tt15v AS (x int8_tbl)")
        envs["companion"] = inventory(db, schema)
        seen["companion"] = view(db, text("view"), oid, companion=True)
    return envs, seen


def catalogs(schema, forms, envs, second):
    reg = dict(searchPath=["public"], definitions=[])
    for mode, base in [("tables", schema), ("closed", dict(schema, routineRegistry=reg))]:
        yield mode, base, ("registration", "view")
    rich = envs["registered"]
    yield "before", envs["before"], ("view",)
    yield "registered", rich, [k for k in forms if k not in ("registration", "copy")]
    yield "copy", envs["copy"], ("copy",)
    # Each spelling of CREATE TYPE ran in its own transaction and has
    # distinct native OIDs. Compare both projections by qualified identity.
    yield "reallocated", second, ("query", "view")
    public = [dict(t, schema="public", exposeUnqualified=True) for t in schema["tables"]]
    yield "public", dict(rich, tables=public), ("view", "qualified", "labels")
    for mode in ("denied", "companion"):
        yield mode, envs[mode], ("view",)
    yield "extra", dict(rich, unknown=True), ("view",)
    yield "registry", dict(rich, routineRegistry=reg), ("view",)
    for where in ("column", "table"):
        env = deepcopy(rich)
        table, = [t for t in env["tables"] if t["name"] == "int8_tbl"]
        (table if where == "table" else table["columns"][0])["unknown"] = True
        yield where, env, ("view",)
    # These damaged inventories are intentionally synthetic. Use only
    # identities read from the private cluster, never guessed allocation IDs.
    names = {t["name"]: t["oid"] for t in rich["structuredTypeState"]["catalog"]["types"]
             if t["schema"] == "public"}
    for mode, damage in [
        ("view-type-open", lambda s: s["catalog"]["closedTypes"].remove(TARGET)),
        ("array-open", lambda s: s["catalog"]["closedTypes"].remove("_" + TARGET)),
        ("relation-open", lambda s: s["closedRelations"].remove(TARGET)),
        ("occupied-name", lambda s: s["existingRelations"].append(["public", TARGET])),
        ("target-open", lambda s: s["catalog"]["closedTypes"].remove(TYPE)),
        ("source-open", lambda s: s["catalog"]["closedTypes"].remove("int8_tbl")),
        ("other-creation", lambda s: s["catalog"].update(creationSchema="pg_catalog")),
        ("usage", lambda s: s["typeUsage"].remove(names[TYPE])),
        ("layout", lambda s: s.update(composites=[])),
        ("duplicate-layout", lambda s: s["composites"].append(s["composites"][0])),
        ("wrong-identity", lambda s: s["composites"][0]["attributes"][0].update(oid=names["int4_tbl"])),
        ("modifier", lambda s: s["composites"][0]["attributes"][0].update(modifier=9)),
        ("unknown", lambda s: s.update(unknown=True)),
    ]:
        env = deepcopy(rich)
        damage(env["structuredTypeState"])
        yield mode, env, ("view",)


def replay(binary, path, schema, forms, envs, second, live, *, prior=False):
    groups, reports, held, changes = {}, [], [], []
    for mode, env, keys in catalogs(schema, forms, envs, second):
        path.write_text(json.dumps(env))
        counts = groups[mode] = Counter()
        for key, pair in inspect(binary, path, {k: forms[k] for k in keys}):
            doc = pair[0]
            detail = mode, key, doc
            reports.append([mode, key, pair])
            counts[doc["status"]] += 1
            changed = mode in ("registered", "public", "reallocated") and key in CHANGED
            if changed:
                changes.append([mode, key])
            else:
                held.append(reports[-1])
            if key == "registration":
                verify_type(doc, live[key], key)
            elif key in READ:
                verify_query("registered", forms[key][0], live[key], pair, False)
            else:
                require(doc["profile"] == VIEW_PROFILE, detail)
                if key == "scalar" or (changed and not prior and live[key]["state"] == "00000"):
                    require(doc["status"] == "valid" and "outputCatalog" not in doc, detail)
                    verify_view(doc, "view", live[key])
                else:
                    require(doc["evidence"] == "none" and {"viewColumns", "outputViews", "outputCatalog",
                            "outputStructuredTypeState", "outputColumns"}.isdisjoint(doc), detail)
                    if changed and not prior:
                        require(doc["status"] == "invalid" and doc["diagnostic"]["code"] ==
                                "postgresql." + ERRORS[key], detail)
                    elif key == "occupied":
                        require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "view_exists", detail)
                    else:
                        require(doc["status"] == "unsupported", detail)
                        if key == "view" and mode in ("tables", "closed", "before", "registered"):
                            require(doc["diagnostic"]["code"] == "cast_type", detail)
    by_key = {(mode, key): pair for mode, key, pair in reports}
    for key in ("view", "query"):
        require(by_key["registered", key] == by_key["reallocated", key], ("OID dependence", key))
    return reports, dict(counts=sum(groups.values(), Counter()), cohorts=groups, contexts=len(reports),
                         reportsSha256=fingerprint(reports), changed=changes, retained=len(held),
                         retainedSha256=fingerprint(held), typedChecks=2*len(reports), directAssuranceChecks=4*len(reports))


def run(args, path):
    binary, server = digest(args.binary), digest(args.local_bin / "postgres")
    require(digest(INPUT) == INPUT_SHA, "changed nine-table input")
    schema = json.loads(INPUT.read_bytes())["schema"]
    path.write_text(json.dumps(schema))
    forms = fixtures(args.binary, path)
    require(fingerprint(forms) == FORMS, "changed SQL, AST or canonical spelling")
    runs = []
    with local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, "PostgreSQL 16.15 required")
        prepare(db, schema["tables"])
        db.execute("INSERT INTO public.int8_tbl VALUES (NULL, NULL)")
        for spelling in range(2):
            with db.transaction(force_rollback=True):
                runs.append(native(db, schema, forms, spelling))
            require(db.execute("SELECT to_regtype('public.nestedcomposite'), to_regclass('public.tt15v')"
                               ).fetchone() == (None, None), "leaked registration or view")
    (envs, live), (printed, observed) = runs
    require(observed == live, ("native round trip", live, observed))
    require(fingerprint(live) == NATIVE, "changed native view definition, columns or values")
    second = printed["registered"]
    require(envs["registered"]["structuredTypeState"]["composites"] != second["structuredTypeState"]["composites"],
            "expected independent registrations")
    inputs = path, schema, forms, envs, second, live
    if args.prior_binary:
        original = digest(args.prior_binary)
        before, prior = replay(args.prior_binary, *inputs, prior=True)
        require(digest(args.prior_binary) == original, "changed prior executable")
        require(prior["reportsSha256"] == PRIOR, "changed prior report")
    after, report = replay(args.binary, *inputs)
    require(report["retainedSha256"] == RETAINED and report["retained"] == 34
            and len(report["changed"]) == 14 and report["contexts"] == 48, ("changed boundaries", report))
    if args.prior_binary:
        changes = [b[:2] for a, b in zip(before, after, strict=True) if a != b]
        require(changes == report["changed"] and prior["retainedSha256"] == report["retainedSha256"],
                ("unexpected changes", changes))
        report.update(priorBinarySha256=original, priorCounts=prior["counts"], priorReportsSha256=prior["reportsSha256"])
    require(binary == digest(args.binary) and server == digest(args.local_bin / "postgres"), "changed executable")
    report.update(serverVersion=160015, postgresCommit=COMMIT, postgresSha256=server, binarySha256=binary,
                  driverSha256=digest(Path(__file__)), inventorySha256=INPUT_SHA, regressionIndices=[74, 75],
                  fixtureTypedChecks=len(forms), formsSha256=fingerprint(forms), nativeChecks=2*len(live),
                  nativeSha256=fingerprint(live), observations=live)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        result = run(args, Path(tmp) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Supplied structured view", result["contexts"], result["counts"], len(result["changed"]), "resolved")


if __name__ == "__main__":
    main()
