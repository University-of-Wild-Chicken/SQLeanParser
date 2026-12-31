#!/usr/bin/env python3
"""Check grouped view creation and stored columns over the nine regression tables."""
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


SOURCE = "src/test/regress/sql/aggregates.sql"
SOURCE_SHA = "aa0153f2d388b69ed894d17ede8c4f99921746910d298dd45e09ed7388bdef66"
FORMS = "ff4a5afaa7f9ce80d023b4393b0b9294bff70554c5da7a6158e22eeab8357330"
NATIVE = "ba98bcc1f131556ba7237d466ce691e11d97dcf4d9a3ce3019e5bd94cca921d8"
PRIOR = "668b80fdbd9eb20314351e267f8a22f80f950c8cb17bc2ba4b06b834ac01f761"
RETAINED = "700a82dd8c4e0ec2c26661c967178a05fa168aad305e6edff3946c8668db8355"
PROFILE = "sqlean-pg16-view-v0.1"
GOOD = ("aggordview1", "percentiles", "group_counts")
FAILURES = {"collision": "42P07", "duplicate": "42701", "too_many": "42601", "missing": "42P01",
            "bad_filter": "42804", "bad_column": "42703"}


def cases():
    # Statement 23 of the filtered non-SELECT cohort.
    q = dict(statements(SOURCE))[984]
    require(sha256(q.encode()).hexdigest() == SOURCE_SHA, "changed aggordview1 source")
    return dict(aggordview1=q,
                percentiles=q.replace("aggordview1", "public.percentiles(bucket,pct)")
                             .replace("from tenk1", "from public.tenk1 AS src"),
                group_counts="CREATE VIEW group_counts AS SELECT ten, count(*) AS n, max(hundred) AS hi "
                             "FROM tenk1 GROUP BY ten;",
                collision=q.replace("aggordview1", "tenk1"),
                duplicate=q.replace("aggordview1", "probe(a,a)"),
                too_many=q.replace("aggordview1", "probe(a,b,c,d,e)"),
                missing=q.replace("tenk1", "missing_table"),
                bad_filter=q.replace("hundred=1", "hundred"),
                bad_column=q.replace("thousand", "absent"))


def create(db, key, sql):
    with db.transaction(force_rollback=True):
        try:
            db.execute(sql)
        except psycopg.Error as exc:
            require(FAILURES.get(key) == exc.sqlstate, (key, sql, str(exc)))
            return [exc.sqlstate]
        require(key in GOOD, ("unexpected CREATE success", key))
        target, = db.execute("""SELECT n.nspname, c.relname FROM pg_class c
            JOIN pg_namespace n ON n.oid=c.relnamespace
            WHERE n.nspname='public' AND c.relkind='v' AND c.relpersistence='p'""").fetchall()
        require(target == ("public", key), ("view identity", key, target))
        fields = db.execute("""SELECT a.attname, format_type(a.atttypid, a.atttypmod),
                NOT a.attnotnull, c.collname FROM pg_attribute a
            LEFT JOIN pg_collation c ON c.oid=a.attcollation
            WHERE a.attrelid=%s::regclass AND a.attnum>0 AND NOT a.attisdropped ORDER BY a.attnum""",
                            ("public." + key,)).fetchall()
        cols = [dict(name=n, type=t, nullable=b, collation=c) for n, t, b, c in fields]
        data = db.execute("SELECT * FROM public." + key + " ORDER BY 1").fetchall()
        expected = [(1, 2, 7), (2, 1, 9)] if key == "group_counts" else [(1, 100, 100, 2), (2, 300, None, 1)]
        require(data == expected and all(c["nullable"] for c in cols), (sql, fields, data))
        return ["00000", dict(schema=target[0], name=target[1]), cols, data]


def postgres(bins, schema, forms):
    observed = {}
    with local_cluster(bins) as db:
        db.execute("SET search_path=public")
        for t in schema["tables"]:
            cols = ", ".join(c["name"] + " " + c["type"] for c in t["columns"])
            db.execute(f"CREATE TABLE public.{t['name']} ({cols})")
        db.execute("""INSERT INTO public.tenk1(ten, hundred, thousand, string4) VALUES
            (1, 1, 100, 'AA'), (1, 7, 200, 'BB'), (2, 9, 300, 'CC')""")
        for key, forms_for_view in forms.items():
            a, b = [create(db, key, sql) for sql in forms_for_view[:2]]
            require(a == b, ("native round trip", key, a, b))
            observed[key] = a
        require(db.execute("""SELECT NOT EXISTS (SELECT FROM pg_class
            WHERE relnamespace='public'::regnamespace AND relkind='v')""").fetchone() == (True,), "rollback")
    return observed


def contexts(schema):
    reg = dict(searchPath=["public"], definitions=[])
    closed = dict(schema, routineRegistry=reg)
    yield "tables", schema
    yield "closed", closed
    yield "nonempty", dict(schema, routineRegistry=dict(reg, definitions=[
        "CREATE FUNCTION public.unrelated(integer) RETURNS integer LANGUAGE SQL AS $$SELECT $1$$"]))
    yield "path", dict(schema, routineRegistry=dict(reg, searchPath=["elsewhere"]))
    for level in ("root", "table", "column"):
        changed = deepcopy(closed)
        table = next(t for t in changed["tables"] if t["name"] == "tenk1")
        obj = {"root": changed, "table": table, "column": table["columns"][0]}[level]
        obj["unknownTag"] = True
        yield level, changed


def replay(binary, path, schema, forms, native, prior=False):
    reports, held, changed, cohorts = [], [], [], {}
    for mode, obj in contexts(schema):
        path.write_text(json.dumps(obj))
        main = mode in ("tables", "closed")
        keys = list(forms) if main else ["aggordview1"]
        batch = [forms[k] for k in keys]
        counts = cohorts[mode] = Counter()
        for i, pair in inspect(binary, path, batch, range(len(batch))):
            key, doc = keys[i], pair[0]
            require(doc["profile"] == PROFILE, (mode, key, doc))
            reports.append([mode, key, pair])
            counts[doc["status"]] += 1
            if main and key in GOOD:
                changed.append([mode, key])
                if prior:
                    require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "group_by",
                            ("prior", mode, key, doc))
                else:
                    require(doc["status"] == "valid" and doc["evidence"] == "declarative-derivation"
                            and doc["outputViews"] == [native[key][1]] and doc["viewColumns"] == native[key][2]
                            and doc["outputColumns"] == doc["outputCollations"] == []
                            and doc["externalConditions"] and not doc.get("catalogUnchanged"), (mode, key, doc))
            else:
                reason = {"collision": "view_exists", "missing": "relation_binding"}.get(key, "group_by")
                require(doc["status"] == ("unsupported" if reason == "group_by" else "invalid")
                        and doc["diagnostic"]["code"] == reason and doc["evidence"] == "none"
                        and "outputViews" not in doc and "viewColumns" not in doc, (mode, key, doc))
                held.append(reports[-1])
    require(len(changed) == 6 and len(held) == 17 and fingerprint(held) == RETAINED,
            ("changed boundaries", fingerprint(held)))
    if prior:
        require(fingerprint(reports) == PRIOR, ("changed prior reports", fingerprint(reports)))
    return reports, dict(counts=sum(cohorts.values(), Counter()), cohorts=cohorts, changed=changed,
                         contexts=len(reports), retained=len(held), reportsSha256=fingerprint(reports),
                         typedChecks=len(reports)*2, directAssuranceChecks=len(reports)*4)


def run(args, path):
    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    require(digest(INPUT) == INPUT_SHA, "changed regression tables")
    schema = json.loads(INPUT.read_bytes())["schema"]
    sql = cases()
    path.write_text(json.dumps(schema))
    syntax = typed(args.binary, path, list(sql.values()))
    forms = {key: [source, t["canonical"], t["ast"]] for (key, source), t in zip(sql.items(), syntax, strict=True)}
    require(fingerprint(forms) == FORMS, ("changed SQL, AST or rendering", fingerprint(forms)))
    native = postgres(args.local_bin, schema, forms)
    require(fingerprint(native) == NATIVE, ("changed native descriptor or SQLSTATE", fingerprint(native)))
    if args.prior_binary:
        original = digest(args.prior_binary)
        before, prior = replay(args.prior_binary, path, schema, forms, native, prior=True)
        require(digest(args.prior_binary) == original, "changed prior binary")
    after, result = replay(args.binary, path, schema, forms, native)
    if args.prior_binary:
        diff = [[mode, key] for (mode, key, old), (_, _, new) in zip(before, after, strict=True) if old != new]
        require(result["changed"] == diff, ("unexpected changes from 17af39d", diff))
        result.update(priorBinarySha256=original, priorCounts=prior["counts"])
    require(binary == digest(args.binary) and pg == digest(args.local_bin / "postgres"), "changed executable")
    result.update(binarySha256=binary, postgresSha256=pg, driverSha256=digest(Path(__file__)),
                  postgresCommit=COMMIT, serverVersion=160015, regressionIndex=23, source=[SOURCE, 984],
                  sourceSha256=SOURCE_SHA, formsSha256=FORMS, nativeSha256=NATIVE, priorSha256=PRIOR,
                  retainedSha256=RETAINED, nativeChecks=2*len(native), fixtureTypedChecks=len(forms),
                  sqlstates=Counter(r[0] for r in native.values()), viewColumns=native["aggordview1"][2])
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
    print("Supplied aggregate views", result["contexts"], result["counts"], len(result["changed"]), "resolved")


if __name__ == "__main__":
    main()
