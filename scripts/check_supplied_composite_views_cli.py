#!/usr/bin/env python3
"""Check whole-row references in PostgreSQL 16.15 queries and stored views."""
import argparse
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import re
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
from check_sql_polymorphic_families_cli import assurance


SOURCE = "src/test/regress/sql/create_view.sql"
SITES = {
    76: (671, "c970313aeaffa6c9d9979bada515770ba02e3a3c94763483af747cbe7adba052"),
    77: (676, "948f4acba55f0b17b073f2e958394bf2fe6808a43c7980f926b2babf81fe162d"),
}
FORMS = "2145f72bd2d48c2c398e91cbce0adbc05e0b72af1f81d3c7044f0c6c284b89b2"
NATIVE = "0a29f7267c6f02a0329d901c5a146f9c108482b264a413b220ddbf3296032abb"
PRIOR = "7efe5f18defc860a2958f13e4a39a450ebf5292eec80c144724435943bceac95"
RETAINED = "ce666d528017ad2466ed70f7f7c211569feaff53c7badd33ab15e0e0b2dbf2ce"
VIEW_PROFILE = "sqlean-pg16-view-v0.1"
IDENTITY = dict(schema="public", name="int8_tbl", array=False)
LAYOUT = ((5, None), (19, 43), (None, 8), (None, None))
BAD_READ = {"mismatch": "42883", "missing": "42703", "unbound": "42703",
            "not_lateral": "42703", "expanded_rhs": "42601"}
BAD_VIEW = dict(BAD_READ, duplicate="42701", excess="42601")
NEW_VIEWS = {"lateral", "member", "labels", "partial", "aliases", "renamed", "star", "correlated",
             "shadow", "scalar", "expanded", "duplicate", "excess"}
NEW_SELECTS = {"member", "renamed", "correlated", "expanded"}


def cases():
    definitions = dict(statements(SOURCE))
    for idx, (line, digest_) in SITES.items():
        require(sha256(definitions[line].encode()).hexdigest() == digest_, ("changed regression input", idx))
    a, b = definitions[671], definitions[676]
    return dict(lateral=a, member=b,
                labels=a.replace("tt16v", "tt16v(k,v,rec)"),
                partial=a.replace("tt16v", "tt16v(first_value)"),
                aliases=a.replace("int8_tbl i, lateral(values(i)) ss", "int8_tbl t, lateral(values(t)) s(r)"),
                renamed=b.replace("tt17v", "tt17v(a,b)").replace("i where i in (values(i))", "t where t in (values(t))"),
                star=b.replace("where i in", "where i.* in"),
                correlated=b.replace("values(i)", "select i"),
                other_record=b.replace("values(i)", "select j from int4_tbl j"),
                shadow=b.replace("i where i in (values(i))", "q1 where q1 in (values(q1))"),
                scalar=a.replace("i, lateral(values(i))", "q1, lateral(values(q1))"),
                expanded=a.replace("values(i)", "values(i.*)"),
                expanded_rhs=b.replace("values(i)", "values(i.*)"),
                mismatch=b.replace("values(i)", "values(i.q1)"),
                missing=b.replace("values(i)", "values(z)"),
                unbound=a.replace("values(i)", "values(z)"),
                not_lateral=a.replace("lateral", ""),
                duplicate=a.replace("tt16v", "tt16v(k,v,k)"),
                excess=a.replace("tt16v", "tt16v(a,b,c,d)"))


def fixtures(binary, path):
    sql = {}
    for key, statement in cases().items():
        sql[key, "view"] = statement
        sql[key, "select"] = re.split(" as ", statement, maxsplit=1, flags=re.I)[1]
    docs = typed(binary, path, list(sql.values()))
    return {key: [text, doc["canonical"], doc["ast"]] for (key, text), doc in zip(sql.items(), docs, strict=True)}


def expected_rows(key):
    if key == "other_record":
        return []  # The empty second table avoids evaluating a cross-type row comparison.
    if key == "shadow":
        return list(LAYOUT[:2])  # q1 names the column, so NULL IN (NULL) is unknown
    if key == "scalar":
        return [(a, b, a) for a, b in LAYOUT]
    if key == "expanded":
        return [(a, b, a, b) for a, b in LAYOUT]
    if key in ("lateral", "labels", "partial", "aliases", "duplicate", "excess"):
        return [(*pair, value) for pair, value in zip(LAYOUT, ("(5,)", "(19,43)", "(,8)", "(,)"), strict=True)]
    return list(LAYOUT)


def column(name, oid, row_oid, nullable):
    if oid == row_oid:
        return dict(name=name, type='"public"."int8_tbl"', typeIdentity=IDENTITY, nullable=nullable)
    require(oid == 20, ("unexpected field type", name, oid))
    return dict(name=name, type="bigint", nullable=nullable)


def native(db, key, kind, sql, row_oid):
    view = kind == "view"
    failure = (BAD_VIEW if view else BAD_READ).get(key)
    with db.transaction(force_rollback=True):
        try:
            result = db.execute(sql)
        except psycopg.Error as exc:
            require(exc.sqlstate == failure, (key, sql, failure, str(exc)))
            return dict(state=exc.sqlstate)
        require(failure is None, ("unexpected success", key, sql))
        if view:
            [(target,)] = db.execute("""SELECT relname FROM pg_class WHERE relnamespace='public'::regnamespace
                AND relkind='v' AND relpersistence='p'""").fetchall()
            fields = db.execute("""SELECT attname, atttypid, NOT attnotnull, attcollation FROM pg_attribute
                WHERE attrelid=%s::regclass AND attnum>0 AND NOT attisdropped ORDER BY attnum""",
                                ("public." + target,)).fetchall()
            require(all(nullable and coll == 0 for _, _, nullable, coll in fields), ("attributes", fields))
            cols = [dict(column(n, oid, row_oid, nullable), collation=None) for n, oid, nullable, _ in fields]
            result = db.execute("SELECT * FROM public." + target)
            require([(f.name, f.type_code) for f in result.description] == [f[:2] for f in fields], sql)
        else:
            target = None
            # A whole row from this inner range is present even if every
            # attribute is NULL. PostgreSQL stores view columns as nullable.
            cols = [column(f.name, f.type_code, row_oid, f.type_code != row_oid) for f in result.description]
        rows = sorted(result.fetchall(), key=lambda r: (r[0] is None, r[0], r[1] is None, r[1]))
        require(rows == expected_rows(key), ("unexpected row values", key, rows))
        return dict(state="00000", target=target, columns=cols, rows=rows)


def postgres(bins, schema, forms):
    with local_cluster(bins) as db:
        db.execute("SET search_path=public")
        for t in schema["tables"]:
            fields = ", ".join(c["name"] + " " + c["type"] for c in t["columns"])
            db.execute(f"CREATE TABLE public.{t['name']} ({fields})")
        db.execute("INSERT INTO public.int8_tbl VALUES (19,43),(NULL,8),(5,NULL),(NULL,NULL)")
        row_oid, = db.execute("""SELECT t.oid FROM pg_type t JOIN pg_class c ON c.oid=t.typrelid AND c.reltype=t.oid
            WHERE c.oid='public.int8_tbl'::regclass AND t.typname='int8_tbl'
            AND t.typnamespace='public'::regnamespace AND t.typtype='c'""").fetchone()
        observed = {}
        for (key, kind), pair in forms.items():
            a, b = [native(db, key, kind, sql, row_oid) for sql in pair[:2]]
            require(a == b, ("native round trip", key, kind, a, b))
            observed[key, kind] = a
        require(db.execute("""SELECT NOT EXISTS (SELECT FROM pg_class
            WHERE relnamespace='public'::regnamespace AND relkind='v')""").fetchone() == (True,), "rollback")
    return observed


def inspect(binary, path, forms):
    original = typed(binary, path, [f[0] for f in forms.values()])
    printed = typed(binary, path, [f[1] for f in forms.values()])
    for (key, (src, sql, ast)), a, b in zip(forms.items(), original, printed, strict=True):
        require(a["ast"] == b["ast"] == ast and a["canonical"] == b["canonical"] == sql
                and a["static"] == b["static"], ("typed round trip", key))
        reports = [[assurance(binary, text, tier, path) for tier in ("contract", "checked")] for text in (src, sql)]
        require(reports[0] == reports[1] and reports[0][0] == a["static"], ("direct parity", key, reports))
        doc, checked = reports[0]
        expected = dict(doc, assurance="executable")
        if doc["status"] == "valid":
            expected.update(status="checked", evidence="checker-acceptance", typePrecision="family")
        elif doc["status"] == "invalid":
            expected.update(status="rejected")
        if checked != expected:
            # The old SELECT fallback at the executable tier can decline
            # this shape separately. Both exact reports are pinned below.
            require(key[1] == "select" and doc["status"] in ("unsupported", "invalid")
                    and checked["status"] == "rejected" and checked["diagnostic"]["code"] == "expanded.rejected"
                    and checked["evidence"] == "none", ("tier parity", key, reports[0]))
        yield key, reports[0]


def contexts(schema, forms):
    reg = dict(searchPath=["public"], definitions=[])
    closed = dict(schema, routineRegistry=reg)
    yield "tables", schema, forms
    yield "closed", closed, forms
    # Do not erase supplied metadata when specializing a table-only rule.
    probes = {pair: forms[pair] for pair in (("lateral", "view"), ("member", "view"))}
    yield "path", dict(schema, routineRegistry=dict(reg, searchPath=["other"])), probes
    yield "nonempty", dict(schema, routineRegistry=dict(reg, definitions=[
        "CREATE FUNCTION public.unrelated(integer) RETURNS integer LANGUAGE sql AS $$SELECT $1$$"])), probes
    yield "extra", dict(closed, unknown=True), probes
    for level in ("table", "column"):
        obj = deepcopy(closed)
        relation, = [t for t in obj["tables"] if t["name"] == "int8_tbl"]
        (relation if level == "table" else relation["columns"][0])["unknown"] = True
        yield level, obj, probes


def verify(doc, kind, live):
    require(live["state"] == "00000" and doc["evidence"] == "declarative-derivation"
            and doc["externalConditions"] and doc["typePrecision"] == "exact", (kind, doc))
    if kind == "view":
        require(doc["outputViews"] == [dict(name=live["target"], schema="public")]
                and doc["viewColumns"] == live["columns"] and not doc.get("catalogUnchanged")
                and doc["outputColumns"] == doc["outputCollations"] == [], (live, doc))
    else:
        require(doc["catalogUnchanged"] and doc["outputColumns"] == live["columns"]
                and doc["outputCollations"] == [None] * len(live["columns"]), (live, doc))


def replay(binary, path, schema, forms, native_reports, prior=False):
    results, held, changes, cohorts = [], [], [], {}
    for mode, obj, batch in contexts(schema, forms):
        path.write_text(json.dumps(obj))
        counts = cohorts[mode] = Counter()
        for (key, kind), pair in inspect(binary, path, batch):
            doc = pair[0]
            status = doc["status"]
            live = native_reports[key, kind]
            counts[status] += 1
            results.append([mode, key, kind, pair])
            if kind == "view":
                require(doc["profile"] == VIEW_PROFILE, (mode, key, doc))
            new = key in (NEW_VIEWS if kind == "view" else NEW_SELECTS)
            if new and mode in ("tables", "closed"):
                changes.append([mode, key, kind])
                if prior:
                    require(status == "unsupported", ("prior status", mode, key, kind, doc))
                elif live["state"] == "00000":
                    require(status == "valid", (mode, key, kind, doc))
                else:
                    require(status == "invalid" and doc["diagnostic"]["code"] == "postgresql." + live["state"],
                            (mode, key, kind, doc))
            else:
                held.append(results[-1])
            if status == "valid":
                verify(doc, kind, live)
            else:
                require(doc["evidence"] == "none" and {"viewColumns", "outputViews", "outputColumns"}.isdisjoint(doc),
                        (mode, key, kind, doc))
    require(len(changes) == 34 and len(held) == 52 and fingerprint(held) == RETAINED,
            ("changed boundaries", len(held), fingerprint(held)))
    if prior:
        require(fingerprint(results) == PRIOR, ("changed prior evidence", fingerprint(results)))
    return results, dict(contexts=len(results), counts=sum(cohorts.values(), Counter()), cohorts=cohorts,
                         changed=changes, retained=len(held), reportsSha256=fingerprint(results),
                         typedChecks=2*len(results), directAssuranceChecks=4*len(results))


def run(args, path):
    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    require(digest(INPUT) == INPUT_SHA, "changed nine-table regression catalog")
    schema = json.loads(INPUT.read_bytes())["schema"]
    path.write_text(json.dumps(schema))
    forms = fixtures(args.binary, path)
    require(fingerprint(list(forms.items())) == FORMS, "changed source, canonical form or AST")
    live = postgres(args.local_bin, schema, forms)
    require(fingerprint(list(live.items())) == NATIVE, "changed native rows, nominal types or errors")
    if args.prior_binary:
        original = digest(args.prior_binary)
        before, prior = replay(args.prior_binary, path, schema, forms, live, prior=True)
        require(digest(args.prior_binary) == original, "changed prior binary")
    after, result = replay(args.binary, path, schema, forms, live)
    if args.prior_binary:
        diff = [[mode, key, kind] for (mode, key, kind, a), (_, _, _, b) in zip(before, after, strict=True) if a != b]
        require(diff == result["changed"], ("unexpected change", diff))
        result.update(priorBinarySha256=original, priorCounts=prior["counts"])
    require(binary == digest(args.binary) and pg == digest(args.local_bin / "postgres"), "changed executable")
    result.update(binarySha256=binary, postgresSha256=pg, serverVersion=160015, postgresCommit=COMMIT,
                  source=SOURCE, regressionIndices=SITES, formsSha256=FORMS, driverSha256=digest(Path(__file__)),
                  priorSha256=PRIOR, retainedSha256=RETAINED, nativeSha256=NATIVE,
                  nativeChecks=2*len(live), fixtureTypedChecks=len(forms),
                  nativeStates={t: Counter(v["state"] for (_, k), v in live.items() if k == t) for t in ("view", "select")},
                  lateralColumns=live["lateral", "view"]["columns"])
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
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Supplied composite views", result["contexts"], result["counts"], len(result["changed"]), "resolved")


if __name__ == "__main__":
    main()
