#!/usr/bin/env python3
"""Check fresh temporary tables, LIKE and public shadowing against isolated PostgreSQL 16.15."""
import argparse
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import INPUT, INPUT_SHA
from check_sql_polymorphic_families_cli import assurance
from check_vendored_postgresql_cli import MANIFEST, source_spans, vendored_sources

# Positions in the supplied non-SELECT inventory.
SITES = {82: ("float8", 10), 317: ("misc", 79)}
PROFILE = "sqlean-pg16-supplied-temp-table-v0.1"
FORMS = "caca0dc671381870b48454c5b06fdccd7c884a2783e4a92c110723adb14620bf"
NATIVE = "152f0889a70ca2631400a5d05abf722aac73abf741c74668d1ee7764a3266b68"
PRIOR = "ff62fda06c3b1aa7905871d874d8ab5754af3cfc98623406738e9ef48d968e77"
RETAINED = "bc1e9a34e45ff2ee878c10b5c50bd543fc2ccdd7f734c649d90d84e9b48af909"
HELD = {"guarded", "mixed", "including", "missing", "wrong_schema", "special", "default",
        "method", "permanent", "duplicate_table", "unknown"}
ERRORS = {"duplicate": "42701", "shadow_duplicate": "42701", "missing": "42P01",
          "wrong_schema": "42P16", "duplicate_table": "42P07", "unknown": "42704"}
COMMIT_ACTIONS = {"preserve", "drop", "delete"}


def statements():
    require(json.loads(MANIFEST.read_text())["sources"]["postgres"]["commit"] == COMMIT, "source commit")
    files = {name: path for name, path, _ in vendored_sources()}
    rows = {}
    for key, (name, line) in SITES.items():
        text = files[f"src/test/regress/sql/{name}.sql"].read_text()
        rows[key], = [text[a:b] for tag, a, b in source_spans(text)
                      if tag == "sql" and text.count("\n", 0, a) + 1 == line]
    rows.update(
        public="CREATE TEMP TABLE fresh_rows (LIKE public.int8_tbl)",
        copy_shadow="CREATE TEMP TABLE int4_tbl (LIKE public.int4_tbl)",
        self="CREATE TEMP TABLE onek (LIKE onek)",
        shadow="CREATE TEMP TABLE float8_tbl (alternate integer NOT NULL, label text)",
        qualified="CREATE TEMP TABLE pg_temp.new_rows (LIKE onek)",
        drop="CREATE TEMP TABLE float8_tbl (changed int NULL) ON COMMIT DROP",
        delete="CREATE TEMP TABLE wipe_rows (LIKE onek) ON COMMIT DELETE ROWS",
        preserve="CREATE TEMP TABLE keep_rows (LIKE public.int8_tbl) ON COMMIT PRESERVE ROWS",
        simple="CREATE TEMP TABLE ordinary (v int)",
        required="CREATE TEMP TABLE must (a int NOT NULL, b text)",
        diverse="CREATE TEMP TABLE pg_temp.many (i smallint, j int, k bigint, x real, y double precision, "
                "n name, t text, d date, ok boolean)",
        duplicate="CREATE TEMP TABLE bad (a int, a text)",
        shadow_duplicate="CREATE TEMP TABLE float8_tbl (f1 float8, f1 integer)",
        guarded="CREATE TEMP TABLE IF NOT EXISTS kept (LIKE onek)",
        mixed="CREATE TEMP TABLE combo (LIKE onek, k int)",
        including="CREATE TEMP TABLE extras (LIKE onek INCLUDING ALL)",
        missing="CREATE TEMP TABLE missing_rows (LIKE absent_input)",
        wrong_schema="CREATE TEMP TABLE public.wrong (i int)",
        special="CREATE TEMP TABLE pg_class (i int)",
        default="CREATE TEMP TABLE with_default (i int DEFAULT 42)",
        method="CREATE TEMP TABLE explicit_heap (i int) USING heap",
        permanent="CREATE TABLE onek_copy (LIKE onek)",
        duplicate_table="CREATE TABLE float8_tbl (i float8)",
        unknown="CREATE TEMP TABLE bad_type (a absent_type[])",
    )
    return rows


def fixtures(binary, path):
    sql = statements()
    docs = typed(binary, path, list(sql.values()))
    forms = {key: (text, doc["canonical"], doc["ast"]) for (key, text), doc in zip(sql.items(), docs, strict=True)}
    # Both spellings and the AST are reviewed before executing any fixture.
    require(fingerprint(list(forms.items())) == FORMS, ("unreviewed declarations", fingerprint(list(forms.items()))))
    return forms


def relation(db, name, temporary):
    rows = db.execute("""
        SELECT c.oid, c.relkind, c.relpersistence, pg_table_is_visible(c.oid), a.typname,
               t.typname=c.relname AND t.typrelid=c.oid AND t.typtype='c' AND a.typelem=t.oid
               AND t.typnamespace=c.relnamespace AND a.typnamespace=c.relnamespace,
               c.oid=to_regclass(c.relname)
        FROM pg_catalog.pg_class c
        JOIN pg_catalog.pg_type t ON t.oid=c.reltype
        JOIN pg_catalog.pg_type a ON a.oid=t.typarray
        WHERE c.relname=%s AND c.relnamespace=CASE WHEN %s THEN pg_my_temp_schema()
                                                   ELSE 'public'::regnamespace END""", (name, temporary)).fetchall()
    if not rows:
        return None
    (oid, kind, persistence, visible, array, linked, selected), = rows
    require(kind == "r" and persistence == ("t" if temporary else "p") and linked
            and array == "_" + name and visible == selected, ("relation and array", name, rows))
    fields = db.execute("""
        SELECT attname, upper(format_type(atttypid,atttypmod)), NOT attnotnull, attcollation=typcollation
        FROM pg_catalog.pg_attribute JOIN pg_catalog.pg_type ON oid=atttypid
        WHERE attrelid=%s AND attnum>0 AND NOT attisdropped ORDER BY attnum""", (oid,)).fetchall()
    require(fields and all(f[3] for f in fields), ("unexpected column collation", name, fields))
    columns = [dict(name=n, type=t, nullable=b, primaryKey=False, unique=False) for n, t, b, _ in fields]
    return dict(name=name, schema="pg_temp" if temporary else "public", exposeUnqualified=visible,
                columns=columns, primaryKey=[], uniqueKeys=[], namedKeys={}, columnCollations=[])


def native(db, key, text, target, source, guard=None):
    # Keep CREATE, including its exact search path and optional failure, on a single backend.
    with db.transaction(force_rollback=key not in COMMIT_ACTIONS):
        if guard in {"denied", "unreadable"}:
            db.execute("CREATE ROLE limited")
            if guard == "denied":
                db.execute("REVOKE TEMP ON DATABASE postgres FROM PUBLIC")
            else:
                db.execute("GRANT TEMP ON DATABASE postgres TO limited")
                db.execute("REVOKE SELECT ON public.onek FROM PUBLIC")
            db.execute("SET LOCAL ROLE limited")
        elif guard == "occupied":
            db.execute("CREATE TEMP TABLE float8_tbl (old_column text)")
        before = relation(db, target, False)
        copied = relation(db, source, False) if source else None
        try:
            db.execute(text, prepare=False)
        except psycopg.Error as exc:
            expected = {"denied": "42501", "unreadable": "42501", "occupied": "42P07"}.get(guard, ERRORS.get(key))
            require(expected == exc.sqlstate, (key, guard, text, expected, str(exc)))
            return dict(state=exc.sqlstate)
        require(guard is None and key not in ERRORS, ("unexpected success", key, guard))
        if key in HELD:
            return dict(state="00000")
        added = relation(db, target, True)
        shadowed = relation(db, target, False)
        require(added and added["exposeUnqualified"] and
                shadowed == (dict(before, exposeUnqualified=False) if before else None),
                ("shadowing", key, added, before, shadowed))
        if source:
            require(copied and copied["exposeUnqualified"] and copied["columns"] == added["columns"],
                    ("LIKE descriptor", key, copied, added))
        if key in COMMIT_ACTIONS:
            db.execute(f"INSERT INTO pg_temp.{target} DEFAULT VALUES")
    # Only these three pinned TEMP fixtures cross COMMIT in the disposable cluster.
    action = "preserve"
    if key in COMMIT_ACTIONS:
        if relation(db, target, True) is None:
            action = "drop"
        else:
            count, = db.execute(f"SELECT count(*) FROM pg_temp.{target}").fetchone()
            require(count in (0, 1), (key, count))
            action = "delete" if count == 0 else "preserve"
            db.execute(f"DROP TABLE pg_temp.{target}")
        require(action == key and relation(db, target, False) == before, ("on commit", key, action))
    return dict(state="00000", table=dict(relation=added, shadowed=shadowed, persistence="t",
                arrayName="_" + target, onCommit=action,
                likeSource=dict(schema="public", name=source) if source else None))


def reference(bins, tables, forms):
    results = {}
    with local_cluster(bins) as db:
        db.execute("SET search_path=public")
        for table in tables:
            cols = ", ".join(c["name"] + " " + c["type"] + ("" if c["nullable"] else " NOT NULL")
                             for c in table["columns"])
            db.execute(f"CREATE TABLE public.{table['name']} ({cols})")
        for key, (sql, printed, ast) in forms.items():
            cmd = ast["createTable"]["create"]
            name = cmd["name"]
            like = cmd["options"]["likeTable"]
            source = like[0]["name"] if like and key not in HELD else None
            guards = {82: ["denied", "occupied"], 317: ["unreadable"]}.get(key, [])
            for guard in [*guards, None]:
                a, b = [native(db, key, text, name, source, guard) for text in (sql, printed)]
                require(a == b, ("native round trip", key, a, b))
                results[guard or key] = a
        with db.transaction(force_rollback=True):
            db.execute("ALTER TABLE onek ALTER unique1 SET NOT NULL, ALTER stringu1 SET NOT NULL")
            a, b = [native(db, 317, text, "onek_copy", "onek") for text in forms[317][:2]]
            require(a == b and sum(not c["nullable"] for c in a["table"]["relation"]["columns"]) == 2,
                    ("copied NOT NULL", a, b))
            results["nonnull"] = a
    return results


def contexts(schema, forms):
    reg = dict(searchPath=["public"], definitions=[])
    closed = dict(schema, routineRegistry=reg)
    # These plain declarations were already decided by isolated-table-create.
    yield "tables", schema, forms, set(forms) - HELD - {"simple", "required"}
    yield "closed", closed, forms, set(forms) - HELD
    explicit = [dict(t, schema="public", exposeUnqualified=True) for t in schema["tables"]]
    selected = (82, 317, "self", "public", "simple", "required", "diverse")
    yield "explicit", dict(closed, tables=explicit), selected, set(selected)
    modified = deepcopy(closed)
    for table in modified["tables"]:
        if table["name"] == "onek":
            for c in table["columns"]:
                if c["name"] in ("unique1", "stringu1"):
                    c["nullable"] = False
    yield "nonnull", modified, [317], {317}

    # Do not synthesize a fresh namespace when richer or conflicting facts are present.
    occupied = [dict(t, exposeUnqualified=t["name"] != "float8_tbl") for t in explicit]
    occupied.append(dict(schema="pg_temp", name="float8_tbl", exposeUnqualified=True,
                         columns=[dict(name="old_column", type="text", nullable=True)]))
    yield "occupied", dict(closed, tables=occupied), [82], set()
    controls = {
        "empty": dict(tables=[], routineRegistry=reg),
        "other": dict(closed, tables=[dict(explicit[0], schema="other"), *explicit[1:]]),
        "hidden": dict(closed, tables=[dict(explicit[0], exposeUnqualified=False), *explicit[1:]]),
        "metadata": dict(closed, tables=[dict(explicit[0], extra=True), *explicit[1:]]),
        "path": dict(schema, routineRegistry=dict(reg, searchPath=["other"])),
        "routines": dict(schema, routineRegistry=dict(reg, definitions=[
            "CREATE FUNCTION public.extra_fn() RETURNS int LANGUAGE sql AS $$SELECT 1$$"])),
        "extra": dict(closed, extra=True),
        "denied": dict(closed, viewDefinitions=dict(temporarySchema="pg_temp", canCreateTemporary=False, views=[])),
    }
    for label, env in controls.items():
        yield label, env, [82, 317], set()


def verify(mode, key, doc, checked, live):
    require(doc["profile"] == PROFILE and doc["externalConditions"]
            and {"outputCatalog", "outputTableStorage", "outputTableNamespace"}.isdisjoint(doc), (mode, key, doc))
    code = live["state"]
    if code == "00000":
        require(doc["status"] == "valid" and doc["evidence"] == "declarative-derivation"
                and doc["typePrecision"] == "exact" and doc["catalogUnchanged"] is False
                and doc["outputColumns"] == doc["outputCollations"] == []
                and "diagnostic" not in doc and doc["tempTable"] == live["table"],
                ("temp descriptor", mode, key, live, doc))
        expected = dict(doc, assurance="executable", evidence="checker-acceptance", typePrecision="family",
                        status="checked")
    else:
        require(code == "42701" and doc["status"] == "invalid" and doc["evidence"] == "none"
                and doc["diagnostic"]["code"] == "postgresql." + code
                and doc["refutation"] == "temporary-table-columns"
                and {"catalogUnchanged", "tempTable", "outputColumns", "outputCollations"}.isdisjoint(doc),
                ("temporary column failure", mode, key, live, doc))
        expected = dict(doc, assurance="executable", status="rejected")
    require(checked == expected, ("checked", mode, key, checked, expected))


def replay(binary, path, schema, forms, live, prior=False):
    reports, held, changes, cohorts = [], [], [], {}
    for mode, env, keys, resolved in contexts(schema, forms):
        path.write_text(json.dumps(env))
        counts = cohorts[mode] = Counter()
        original = typed(binary, path, [forms[k][0] for k in keys])
        printed = typed(binary, path, [forms[k][1] for k in keys])
        for key, a, b in zip(keys, original, printed, strict=True):
            src, canonical, ast = forms[key]
            require(a["ast"] == b["ast"] == ast and a["canonical"] == b["canonical"] == canonical
                    and a["static"] == b["static"], ("typed round trip", mode, key))
            pairs = [[assurance(binary, q, tier, path) for tier in ("contract", "checked")] for q in (src, canonical)]
            require(pairs[0] == pairs[1] and pairs[0][0] == a["static"], ("direct parity", mode, key, pairs))
            doc, checked = pairs[0]
            reports.append([mode, key, doc, checked])
            counts[doc["status"]] += 1
            if key in resolved:
                changes.append([mode, key])
                if prior:
                    reason = "ddl_namespace" if mode == "explicit" else "ddl_shape"
                    require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == reason,
                            ("prior report", mode, key, doc))
                else:
                    verify(mode, key, doc, checked, live["nonnull" if mode == "nonnull" else key])
            else:
                require(doc["profile"] != PROFILE and "tempTable" not in doc, ("scope", mode, key, doc))
                if mode == "tables" and key in ("simple", "required"):
                    actual = live[key]["table"]["relation"]
                    require(doc["status"] == "valid" and doc["isolatedHeap"]["persistence"] == "t"
                            and doc["outputCatalog"]["tables"][-1] == dict(actual, schema=None),
                            ("existing isolated result", key, doc))
                if key == "duplicate_table":
                    require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "ddl_duplicate_table"
                            and live[key]["state"] == "42P07", (mode, key, doc))
                held.append(reports[-1])
    require(fingerprint(held) == RETAINED, ("unchanged controls", len(held), fingerprint(held), fingerprint(reports)))
    if prior:
        require(fingerprint(reports) == PRIOR, ("prior decisions", fingerprint(reports)))
    return reports, dict(counts=sum(cohorts.values(), Counter()), cohorts=cohorts, changed=changes, retained=len(held),
                         contexts=len(reports), reportsSha256=fingerprint(reports),
                         typedChecks=2*len(reports), directAssuranceChecks=4*len(reports))


def run(args, path):
    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    require(digest(INPUT) == INPUT_SHA, "changed nine-table inventory")
    schema = json.loads(INPUT.read_bytes())["schema"]
    path.write_text(json.dumps(schema))
    forms = fixtures(args.binary, path)
    live = reference(args.local_bin, schema["tables"], forms)
    require(fingerprint(list(live.items())) == NATIVE, ("native observations", fingerprint(list(live.items()))))
    if args.prior_binary:
        original = digest(args.prior_binary)
        before, prior = replay(args.prior_binary, path, schema, forms, live, prior=True)
        require(digest(args.prior_binary) == original, "changed prior binary")
    after, result = replay(args.binary, path, schema, forms, live)
    if args.prior_binary:
        diff = [[m, k] for (m, k, *a), (_, _, *b) in zip(before, after, strict=True) if a != b]
        require(diff == result["changed"], ("unexpected changes", diff))
        result.update(priorBinarySha256=original, priorCounts=prior["counts"])
    require(binary == digest(args.binary) and pg == digest(args.local_bin / "postgres"), "changed executable")
    result.update(binarySha256=binary, postgresSha256=pg, serverVersion=160015, postgresCommit=COMMIT,
                  driverSha256=digest(Path(__file__)), inventorySha256=INPUT_SHA, regressionIndices=SITES,
                  formsSha256=FORMS, nativeSha256=NATIVE, priorSha256=PRIOR, retainedSha256=RETAINED,
                  nativeChecks=2*len(live), fixtureTypedChecks=len(forms), observations=live)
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
        args.report_json.write_text(json.dumps(result, indent=2) + "\n")
    print("Supplied temporary tables", result["contexts"], result["counts"], len(result["changed"]), "resolved")


if __name__ == "__main__":
    main()
