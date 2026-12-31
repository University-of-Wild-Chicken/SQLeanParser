#!/usr/bin/env python3
"""Replay independent CREATE INDEX commands in a fresh PostgreSQL 16.15 catalog."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
from check_index_definitions_cli import INSPECT, PROFILE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import INPUT, INPUT_SHA
from check_sql_polymorphic_families_cli import assurance


COLUMN = "sqlean-pg16-column-index-v0.1"
FIXTURE = ROOT / "fixtures/statement_families/sources/postgres/src/test/regress/sql/create_index.sql"
FORMS = "222587bccd58fbd3d961e25b2c1019eae35a4360a80f2333ae75e608b402b390"
NATIVE = "a132fd42be4e3215c4c2e20ae11da96a044d25d00b5215373f609b1a4fac0a93"
PRIOR = "fa3d4524ebb94935c7549c5b9310582a27f45ffaddd8de8786fc1eef31c9762d"
RETAINED = "83f880d7826ba09c017cb4dc42a2209630d3ad6f8aab95590783a5b095b806bd"
FRESH = dict(indexes=[], otherRelations=[])


def upstream():
    lines = FIXTURE.read_text().splitlines()
    # Cases 48–63 in the nine-table non-SELECT replay. Each starts fresh,
    # including the IF NOT EXISTS statement that repeats the first name.
    for i in [12, 14, *range(18, 38, 2), 56, 59, 62, 375]:
        yield "\n".join(lines[i-1:i+int(i in (56, 59, 62))]), "00000", True


def controls():
    for table, key in [("int2_tbl", "f1"), ("int4_tbl", "f1 int4_ops"), ("int8_tbl", "q1 pg_catalog.int8_ops"),
                       ("float8_tbl", "f1"), ("text_tbl", "f1"), ("text_tbl", "f1 text_pattern_ops"),
                       ("text_tbl", "f1 bpchar_ops"), ("tenk1", "stringu1")]:
        yield f"CREATE INDEX ON public.{table} USING hash ({key})", "00000", True
    start = "CREATE INDEX ix ON tenk1 USING hash "
    for suffix, code in [
        ('(stringu1 COLLATE "C" pg_catalog.name_ops) WITH (fillfactor=100)', "00000"),
        ("(unique1) NULLS NOT DISTINCT WITH (fillfactor=75) TABLESPACE pg_default", "00000"),
        ("((unique1 + 1)) WHERE hundred > 0", "00000"),
        ("(stringu1) WITH (fillfactor=9)", "22023"),
        ("(stringu1) WITH (fillfactor=101)", "22023"),
        ("(stringu1) WITH (fillfactor)", "22023"),
        ("(unique1) WITH (fillfactor=45, fillfactor=60)", "22023"),
        ("(unique1) WITH (deduplicate_items=off)", "22023"),
        ("(unique1 int4_ops(foo=2))", "22023"),
        ("(stringu1 int4_ops)", "42804"),
        ("(unique1 name_ops) WITH (fillfactor=80)", "42804"),
        ('(unique1 COLLATE "C")', "42804"),
        ("(unique1, unique2)", "0A000"),
        ("(unique1) INCLUDE (unique2)", "0A000"),
        ("(unique1 DESC)", "0A000"),
        ("(unique1 ASC)", "0A000"),
        ("(unique1 NULLS LAST)", "0A000"),
        ("(missing)", "42703"),
        ("(unique1) TABLESPACE absent", "42704"),
        # Tablespace and access method checks precede storage, which
        # precedes bare column binding. Predicate transformation comes first.
        ("(unique1, missing) TABLESPACE absent", "42704"),
        ("(missing, unique1) WITH (fillfactor=3)", "0A000"),
        ("(missing) WITH (fillfactor=3)", "22023"),
        ("(unique1) WITH (fillfactor=3) WHERE unique1", "42804"),
    ]:
        yield start + suffix, code, True
    yield "CREATE UNIQUE INDEX ON tenk1 USING hash (unique1)", "0A000", True
    # A class spelling or namespace does not provide resolution evidence.
    yield start + "(unique1 unspecified_ops)", "42704", False
    yield start + "(unique1 public.int4_ops) WITH (fillfactor=70)", "42704", False
    # Decimal GUC input can be rounded. It is outside the integer rule.
    yield start + "(stringu1) WITH (fillfactor=75.0)", "00000", False


def initialize(db, schema):
    db.execute("SET search_path=pg_catalog,public")
    for t in schema["tables"]:
        fields = ", ".join(c["name"] + " " + c["type"] for c in t["columns"])
        db.execute(f"CREATE TABLE public.{t['name']} ({fields})")
    actual = db.execute("""
        SELECT relname FROM pg_class WHERE relnamespace='public'::regnamespace AND relkind='r'
          AND relpersistence='p' AND NOT relispartition AND NOT relhassubclass
          AND relowner=current_user::regrole AND pg_table_is_visible(oid) ORDER BY relname""").fetchall()
    require(actual == sorted((t["name"],) for t in schema["tables"]), actual)
    layout, = db.execute("""
        SELECT json_build_object('database',current_database(),'databaseSpace',s.spcname,
          'effectiveSpace',coalesce(nullif(current_setting('default_tablespace'),''),s.spcname),
          'spaces',(SELECT json_agg(json_build_object('name',spcname,
                     'canCreate',has_tablespace_privilege(oid,'CREATE')) ORDER BY oid) FROM pg_tablespace))
        FROM pg_database d JOIN pg_tablespace s ON s.oid=d.dattablespace WHERE d.datname=current_database()
    """).fetchone()
    return dict(schema, indexState=FRESH, indexLayout=layout)


INDEXES = "SELECT relname FROM pg_class WHERE relnamespace='public'::regnamespace AND relkind='i'"


def observe(db, sql):
    import psycopg
    require(not db.execute(INDEXES).fetchall(), "index state was not reset")
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            [(name,)] = db.execute(INDEXES).fetchall()
            entry, expr, pred = db.execute(INSPECT.format(name="%s"), (name,)).fetchone()
            return ["00000", entry, expr, pred]
    except psycopg.Error as exc:
        return [exc.sqlstate, None, None, None]
    finally:
        require(not db.execute(INDEXES).fetchall(), ("leaked index", sql))


def simple(entry, schema):
    # The simple column profile uses column names instead of attnums.
    table, = [t for t in schema["tables"] if t["name"] == entry["table"]]
    require(not any(entry[k] for k in ("includes", "hasPredicate", "tablespace", "storage")), entry)
    keys = [dict(column=table["columns"][k["attnum"]-1]["name"], opclass=k["className"],
                 collation=k["collation"], descending=bool(k["flags"] & 1),
                 nullsFirst=bool(k["flags"] & 2)) for k in entry["keys"]]
    return dict({k: entry[k] for k in ("schema", "name", "table", "unique", "method", "nullsNotDistinct")},
                keys=keys, immediate=True, includes=[])


def norm(fragment):
    # Only the pinned expressions use these qualifiers and implicit name casts.
    return (fragment or "").replace('"', "").replace("onek2.", "").replace("::name", "")


def verify(sql, reports, schema, native, column, deferred):
    a, b = reports
    state, entry, expr, pred = native
    detail = sql, a.get("diagnostic"), state
    if deferred or state != "00000":
        status = "unsupported" if deferred else "invalid"
        require(a["status"] == status and a["evidence"] == "none" and
                not any(k in a for k in ("outputCatalog", "requestedIndex", "outputColumns")), detail)
        if not deferred:
            require(a["diagnostic"]["code"] == "postgresql." + state, detail)
        require(b == dict(a, assurance="executable", status=status if deferred else "rejected"), detail)
        return
    require(a["status"] == "valid" and a["evidence"] == "declarative-derivation" and a["indexCreated"]
            and not a["catalogUnchanged"] and a["externalConditions"] and a["typePrecision"] == "exact"
            and a["outputColumns"] == a["outputCollations"] == [], detail)
    require(b == dict(a, status="checked", assurance="executable", evidence="checker-acceptance",
                      typePrecision="family"), detail)
    require(a["profile"] == (COLUMN if column else PROFILE), detail)
    expected = simple(entry, schema) if column else entry
    require(a["requestedIndex"] == expected, (sql, a["requestedIndex"], expected))
    if not column:
        require(norm(a["indexPredicate"]) == norm(pred) and
                [norm(x) for x in a["indexExpressions"]] == ([norm(expr)] if expr else []), (sql, a, native))
    st = dict(indexes=[expected], otherRelations=[]) if column else dict(
        indexes=[], otherRelations=[dict(schema="public", name=entry["name"])])
    catalog = a["outputCatalog"]
    require(catalog["indexState"] == st and catalog["indexLayout"] == schema["indexLayout"] and
            [t["name"] for t in catalog["tables"]] == [t["name"] for t in schema["tables"]] and
            all(not (t["uniqueKeys"] or t["primaryKey"] or t["namedKeys"]) for t in catalog["tables"]), detail)


def preflight(binary, path, schema, forms):
    # These snapshots lack either the relation inventory or the tablespace
    # evidence. Ordinary column indexes need only the former.
    counts = {}
    for label, obj, admitted in [("tables", dict(tables=schema["tables"]), 0),
                                 ("state", dict(tables=schema["tables"], indexState=FRESH), 12)]:
        path.write_text(json.dumps(obj))
        source = typed(binary, path, [r[0] for r in forms[:16]])
        printer = typed(binary, path, [r[1] for r in forms[:16]])
        for i, (q, p) in enumerate(zip(source, printer, strict=True)):
            require(q["ast"] == p["ast"] == forms[i][2] and q["static"] == p["static"], (label, i))
            result = q["static"]
            if i < admitted:
                require(result["status"] == "valid" and result["indexCreated"], (label, i, result))
            else:
                code = "index_environment" if i < 12 else "index_definition.context"
                require(result["status"] == "unsupported" and result["diagnostic"]["code"] == code
                        and "outputCatalog" not in result, (label, i, result))
        counts[label] = Counter(q["static"]["status"] for q in source)
    path.write_text(json.dumps(schema))
    return counts


def replay(binary, path, cases, forms, native, schema, *, prior=False):
    reports, held, groups = [], [], {}
    source = typed(binary, path, [r[0] for r in forms])
    printer = typed(binary, path, [r[1] for r in forms])
    # The regression snapshot omits namespace provenance. Verify that the
    # qualified controls defer there, then supply the actual namespace
    # and visibility checked in initialize. Keep the regression rows intact.
    qualified = [i for i, form in enumerate(forms) if form[0].startswith("CREATE INDEX ON public.")]
    require(qualified == list(range(16, 24)), "changed schema-qualified controls")
    explicit = dict(schema, tables=[dict(t, schema="public", exposeUnqualified=True) for t in schema["tables"]])
    qualified_path = path.with_name("public.json")
    qualified_path.write_text(json.dumps(explicit))
    for i in qualified:
        sql, canonical, ast = forms[i]
        legacy = source[i]["static"]
        require(source[i]["ast"] == printer[i]["ast"] == ast and
                source[i]["canonical"] == printer[i]["canonical"] == canonical and
                legacy == printer[i]["static"] and legacy["status"] == "unsupported" and
                legacy["diagnostic"]["code"] == ("index_method" if prior else "relation_schema_metadata"),
                ("missing schema provenance", sql, legacy))
        both = [[assurance(binary, q, tier, path) for tier in ("contract", "checked")] for q in (sql, canonical)]
        require(both[0] == both[1] and legacy == both[0][0], ("unqualified catalog", sql))
        verify(sql, both[0], schema, native[i], False, True)
        source[i], printer[i] = typed(binary, qualified_path, [sql, canonical])
    rows = zip(cases, forms, source, printer, native, strict=True)
    for i, ((sql, _, decided), form, a, b, answer) in enumerate(rows):
        require(a["ast"] == b["ast"] == form[2] and a["canonical"] == b["canonical"] == form[1]
                and a["static"] == b["static"], ("typed round trip", sql))
        current = qualified_path if i in qualified else path
        both = [[assurance(binary, q, tier, current) for tier in ("contract", "checked")] for q in form[:2]]
        require(both[0] == both[1] and a["static"] == both[0][0], ("assurance round trip", sql, both))
        # Before hash support, tablespace lookup and WHERE type checking
        # already rejected these cases ahead of method resolution.
        retained = i < 15 or i in (42, 43, 46)
        verify(sql, both[0], explicit if i in qualified else schema, answer, i < 12, not decided or (prior and not retained))
        reports.append(both[0])
        if retained:
            held.append(both[0])
        group = "regression" if i < 16 else "hashControls"
        groups.setdefault(group, Counter())[a["static"]["status"]] += 1
    require(len(held) == 18 and fingerprint(held) == RETAINED, "earlier index decision changed")
    if prior:
        require(fingerprint(reports) == PRIOR, "changed index baseline")
    else:
        require(groups == dict(regression=dict(valid=16), hashControls=dict(valid=11, invalid=21, unsupported=3)), groups)
    return groups, fingerprint(reports)


def run(args, root):
    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    require(digest(INPUT) == INPUT_SHA, "changed nine-table schema")
    tables = json.loads(INPUT.read_bytes())["schema"]
    cases = list(upstream()) + list(controls())
    path = root / "schema.json"
    path.write_text(json.dumps(tables))
    syntax = typed(args.binary, path, [q for q, _, _ in cases])
    forms = [[sql, row["canonical"], row["ast"]] for (sql, _, _), row in zip(cases, syntax, strict=True)]
    require(fingerprint(forms) == FORMS, "changed CREATE INDEX input, AST or printed SQL")
    native = []
    with local_cluster(args.local_bin) as db:
        schema = initialize(db, tables)
        for form, (sql, code, _) in zip(forms, cases, strict=True):
            a, b = [observe(db, q) for q in form[:2]]
            require(a == b and a[0] == code, (sql, a, b, code))
            native.append(a)
    require(fingerprint(native) == NATIVE, "changed PostgreSQL descriptors or SQLSTATEs")
    boundaries = preflight(args.binary, path, schema, forms)
    if args.prior_binary:
        replay(args.prior_binary, path, cases, forms, native, schema, prior=True)
    groups, reports = replay(args.binary, path, cases, forms, native, schema)
    require(binary == digest(args.binary) and pg == digest(args.local_bin / "postgres"), "changed executable")
    return dict(binarySha256=binary, postgresSha256=pg, driverSha256=digest(Path(__file__)), serverVersion=160015,
                cohorts=groups, incompleteCatalogs=boundaries, nativeSha256=NATIVE, formsSha256=FORMS,
                reportsSha256=reports, priorReportsSha256=PRIOR, retainedSha256=RETAINED, contexts=len(cases),
                qualifiedControls=8, missingSchemaDeferrals=8, typedChecks=3*len(cases)+64+16,
                nativeChecks=2*len(cases), directAssuranceChecks=4*(len(cases)+8),
                sqlstates=Counter(n[0] for n in native), schemaSha256=fingerprint(schema))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as root:
        result = run(args, Path(root))
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Supplied indexes", result["contexts"], result["cohorts"])


if __name__ == "__main__":
    main()
