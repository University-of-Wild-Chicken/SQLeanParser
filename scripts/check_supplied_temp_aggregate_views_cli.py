#!/usr/bin/env python3
"""Compare fresh and replaced temporary aggregate views with PostgreSQL 16.15."""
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
from check_regression_tables_cli import INPUT, INPUT_SHA
from check_supplied_sql_arguments_cli import inspect


SOURCE = "src/test/regress/sql/plancache.sql"
SOURCE_SHA = "121f4ac237529668ecd7c53f222b304fc9f97c7f4f8e268d45917fd5338bb90f"
PROFILE = "sqlean-pg16-view-definition-v0.1"
FORMS = "902fbf30c9f839d3032e9aa8db57df5e4b29a4e2387907cb33d80346ef3479a0"
NATIVE = "b80eb57a80148d556ae8b296cb72e6a384bba44447b4b1659683cbf9c1d49008"
PRIOR = "04a6f468a9d5008180cead5db15668ee8751a84a7f1a867d80c5deb2c58cecb4"
RETAINED = "b6efe89c3a39737a29e0d98f151b7cd06cf775f6e19ffbec139781db9823f57d"

GOOD = ("main", "minimum", "counted")
BAD = dict(missing="42P01", column="42703", check="0A000", aliases="42601", width="42601",
           permanent_target="42P16", duplicate="42P07", renamed="42P16", retyped="42P16",
           nonowner="42501", denied="42501")


def cases():
    source = dict(statements(SOURCE))
    q = source[93]
    require(sha256(q.encode()).hexdigest() == SOURCE_SHA, "changed plancache.sql line 93")
    return dict(first=source[79], constant=source[89], main=q,
                minimum="CREATE TEMP VIEW by_min(k) AS SELECT 3+(SELECT min(src.unique1) FROM public.tenk1 src) AS v;",
                counted="CREATE OR REPLACE TEMP VIEW by_count AS SELECT 1+(SELECT count(*) FROM tenk1) AS total;",
                missing=q.replace("tenk1", "missing_table"), column=q.replace("unique1", "absent"),
                check=q.rstrip(";") + " WITH CHECK OPTION;", aliases=q.replace("v1", "v1(a,b)"),
                width=q.replace("max(unique1)", "max(unique1), max(unique2)"),
                permanent_target=q.replace("v1", "public.v1"), duplicate=q.replace("or replace ", ""))


def stored(db, expected):
    # Inspect the session's own temporary namespace, even when the target
    # has the same name as an object in another schema.
    [(ns, oid, row_type, name, opts, owned)] = db.execute("""
        SELECT c.relnamespace::regnamespace::text, c.oid, c.reltype, c.relname,
               COALESCE(c.reloptions, ARRAY[]::text[]), c.relowner=current_user::regrole
        FROM pg_class c JOIN pg_type t ON t.oid=c.reltype AND t.typrelid=c.oid
        WHERE c.relnamespace=pg_my_temp_schema() AND c.relkind='v' AND c.relpersistence='t'
    """).fetchall()
    require(ns.startswith("pg_temp_") and owned and not opts, (ns, owned, opts))
    fields = db.execute("""
        SELECT a.attname, format_type(a.atttypid,a.atttypmod), NOT a.attnotnull, c.collname
        FROM pg_attribute a LEFT JOIN pg_collation c ON c.oid=a.attcollation
        WHERE a.attrelid=%s AND a.attnum>0 AND NOT a.attisdropped ORDER BY a.attnum
    """, (oid,)).fetchall()
    cols = [dict(name=n, type=t, nullable=b, collation=c) for n, t, b, c in fields]
    rows = db.execute(psycopg.sql.SQL("SELECT * FROM pg_temp.{}").format(psycopg.sql.Identifier(name))).fetchall()
    require(len(cols) == 1 and cols[0]["nullable"] and rows == [(expected,)], (name, cols, rows))
    return (ns, oid, row_type), dict(name=name, columns=cols, options=opts, value=expected)


def create(db, forms, spelling, key):
    statement = key if key in forms else "main"
    with db.transaction(force_rollback=True):
        before = None
        if key in ("constant", "replace", "duplicate", "nonowner"):
            db.execute(forms["first"][spelling])
            before, _ = stored(db, 4)
            if key == "replace":
                db.execute(forms["constant"][spelling])
                middle, _ = stored(db, 8)
                require(middle == before, "line 89 changed the temporary view or its row type")
        elif key == "renamed":
            db.execute("CREATE TEMP VIEW v1 AS SELECT 8 AS old")
        elif key == "retyped":
            db.execute("CREATE TEMP VIEW v1 AS SELECT 8::bigint AS f1")
        if key in ("denied", "nonowner"):
            db.execute("CREATE ROLE view_guest")
            db.execute("GRANT SELECT ON public.tenk1 TO view_guest")
            if key == "denied":
                db.execute("REVOKE TEMPORARY ON DATABASE postgres FROM PUBLIC")
            db.execute("SET LOCAL ROLE view_guest")
        try:
            db.execute(forms[statement][spelling])
        except psycopg.Error as exc:
            require(BAD.get(key) == exc.sqlstate, (key, str(exc)))
            if key in ("denied", "nonowner"):
                cause = "permission denied to create temporary tables" if key == "denied" else "must be owner of view v1"
                require(exc.diag.message_primary.startswith(cause), (key, str(exc)))
            return [exc.sqlstate], None
        require(key not in BAD, ("unexpected view success", key))
        value = dict(first=4, constant=8, main=37, replace=37, minimum=10, counted=4)[key]
        identity, result = stored(db, value)
        if before:
            require(identity == before, ("replacement changed namespace or object OIDs", key, before, identity))
            result["relationAndTypeOidPreserved"] = True
        result["replaced"] = before is not None
        if statement in GOOD:
            db.execute("DELETE FROM public.tenk1")
            after, empty = stored(db, 1 if key == "counted" else None)
            require(after == identity and empty["columns"] == result["columns"], ("empty input", key))
            result["emptyValue"] = empty["value"]
        return ["00000", result], identity[0]


def postgres(bins, schema, forms):
    observations = {}
    with local_cluster(bins) as db:
        db.execute("SET search_path=public")
        for table in schema["tables"]:
            fields = ", ".join(c["name"] + " " + c["type"] for c in table["columns"])
            db.execute(f"CREATE TABLE public.{table['name']} ({fields})")
        db.execute("INSERT INTO public.tenk1(unique1) VALUES (7),(29),(NULL)")
        # Exercise denied creation before the first temporary object exists.
        for key in ("denied", *forms, "replace", "renamed", "retyped", "nonowner"):
            a, b = [create(db, forms, spelling, key) for spelling in (0, 1)]
            require(a[0] == b[0], ("native round trip", key, a, b))
            observations[key] = a[0]
            if key == "replace":
                temporary = a[1]
            require(db.execute("SELECT to_regclass('v1'), count(*) FROM public.tenk1").fetchone() == (None, 3),
                    ("rollback", key))
    return observations, temporary


def contexts(schema, temp, native):
    reg = dict(searchPath=["public"], definitions=[])
    common = (*GOOD, "missing", "column", "check", "aliases", "width", "permanent_target")
    yield "tables", schema, ("first", *common)
    yield "closed", dict(schema, routineRegistry=reg), common
    # Build the saved descriptor from the actual view at line 89.
    fields = [{k: v for k, v in c.items() if k != "nullable"} for c in native["constant"][1]["columns"]]
    old = dict(schema=temp, name="v1", owned=True, columns=fields)
    details = dict(temporarySchema=temp, canCreateTemporary=True, views=[old])
    prior = dict(schema, viewDefinitions=details)
    yield "replace", prior, ("constant", "main", "duplicate")
    names = [["public", t["name"]] for t in schema["tables"]] + [[temp, "v1"]]
    path = [temp, "public"]
    ns = dict(creationSchema="public", namespaces=path, searchPath=path, createSchemas=path,
              relations=names, types=names)
    yield "namespace", dict(prior, tableNamespace=ns), ("main",)
    for key, view in [
        ("renamed", dict(old, columns=[dict(fields[0], name="old")])),
        ("retyped", dict(old, columns=[dict(fields[0], type="bigint")])),
        ("nonowner", dict(old, owned=False)),
    ]:
        yield key, dict(schema, viewDefinitions=dict(details, views=[view])), ("main",)
    yield "denied", dict(schema, viewDefinitions=dict(details, views=[], canCreateTemporary=False)), ("main",)
    yield "nonempty", dict(schema, routineRegistry=dict(reg, definitions=[
        "CREATE FUNCTION public.unrelated(integer) RETURNS integer LANGUAGE SQL AS $$SELECT $1$$"])), ("main",)
    yield "path", dict(schema, routineRegistry=dict(reg, searchPath=["elsewhere"])), ("main",)
    for key in ("root", "table", "field"):
        copy = deepcopy(schema)
        table = next(t for t in copy["tables"] if t["name"] == "tenk1")
        {"root": copy, "table": table, "field": table["columns"][0]}[key]["unknownTag"] = True
        yield key, copy, ("main",)


def replay(binary, path, schema, forms, native, temp, prior=False):
    reports, held, changed, groups = [], [], [], {}
    for mode, obj, keys in contexts(schema, temp, native):
        path.write_text(json.dumps(obj))
        batch = [forms[k] for k in keys]
        counts = groups[mode] = Counter()
        for i, pair in inspect(binary, path, batch, range(len(batch))):
            key, doc = keys[i], pair[0]
            require(doc["profile"] == PROFILE, (mode, key, doc))
            counts[doc["status"]] += 1
            new = mode in ("tables", "closed", "replace", "namespace") and key in GOOD
            if key in ("first", "constant") or (new and not prior):
                expected = native["replace" if key == "main" and mode in ("replace", "namespace") else key][1]
                target = temp if mode in ("replace", "namespace") else "pg_temp"
                require(doc["status"] == "valid" and doc["evidence"] == "declarative-derivation"
                        and doc["viewSchema"] == target and doc["viewName"] == expected["name"]
                        and doc["viewReplaced"] is expected["replaced"] and doc["viewTemporary"] is True
                        and doc["viewColumns"] == expected["columns"] and doc["viewOptions"] == expected["options"]
                        and doc["outputColumns"] == doc["outputCollations"] == [] and doc["externalConditions"]
                        and not doc.get("catalogUnchanged"), (mode, key, doc))
            else:
                status, reason = ("invalid", "relation_binding") if key == "missing" else ("unsupported", "aggregate")
                require(doc["status"] == status and doc["diagnostic"]["code"] == reason and
                        doc["evidence"] == "none" and "viewColumns" not in doc and "viewName" not in doc,
                        (mode, key, doc))
            # Normalize the backend-specific namespace only after checking its actual identity.
            normalized = [dict(r, viewSchema="pg_temp") if r.get("viewSchema") == temp else r for r in pair]
            reports.append([mode, key, normalized])
            if new:
                changed.append([mode, key])
            else:
                held.append(reports[-1])
    require(len(changed) == 8 and len(held) == 24 and fingerprint(held) == RETAINED,
            ("retained controls", len(held), fingerprint(held)))
    if prior:
        require(fingerprint(reports) == PRIOR, ("prior reports", fingerprint(reports)))
    return reports, dict(counts=sum(groups.values(), Counter()), cohorts=groups, changed=changed,
                         contexts=len(reports), retained=len(held), reportsSha256=fingerprint(reports),
                         typedChecks=2*len(reports), directAssuranceChecks=4*len(reports))


def run(args, path):
    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    require(digest(INPUT) == INPUT_SHA, "changed regression tables")
    schema = json.loads(INPUT.read_bytes())["schema"]
    sql = cases()
    path.write_text(json.dumps(schema))
    syntax = typed(args.binary, path, list(sql.values()))
    forms = {key: [source, t["canonical"], t["ast"]] for (key, source), t in zip(sql.items(), syntax, strict=True)}
    require(fingerprint(forms) == FORMS, ("changed SQL, AST or rendering", fingerprint(forms)))
    native, temp = postgres(args.local_bin, schema, forms)
    require(fingerprint(native) == NATIVE, ("changed native observations", fingerprint(native)))
    if args.prior_binary:
        original = digest(args.prior_binary)
        before, prior = replay(args.prior_binary, path, schema, forms, native, temp, prior=True)
        require(digest(args.prior_binary) == original, "changed prior binary")
    after, result = replay(args.binary, path, schema, forms, native, temp)
    if args.prior_binary:
        diff = [[mode, key] for (mode, key, old), (_, _, new) in zip(before, after, strict=True) if old != new]
        require(result["changed"] == diff, ("unexpected changes", diff))
        result.update(priorBinarySha256=original, priorCounts=prior["counts"])
    require(binary == digest(args.binary) and pg == digest(args.local_bin / "postgres"), "changed executable")
    result.update(binarySha256=binary, postgresSha256=pg, driverSha256=digest(Path(__file__)),
                  postgresCommit=COMMIT, serverVersion=160015, regressionIndex=333, source=[SOURCE, 93],
                  sourceSha256=SOURCE_SHA, formsSha256=FORMS, nativeSha256=NATIVE, priorSha256=PRIOR,
                  retainedSha256=RETAINED, nativeChecks=2*len(native), fixtureTypedChecks=len(forms),
                  sqlstates=Counter(r[0] for r in native.values()), replacement=native["replace"][1])
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as root:
        result = run(args, Path(root) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print("Temporary aggregate views", result["contexts"], result["counts"], len(result["changed"]), "resolved")


if __name__ == "__main__":
    main()
