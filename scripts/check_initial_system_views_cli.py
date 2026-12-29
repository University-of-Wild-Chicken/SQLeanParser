#!/usr/bin/env python3
"""Check CREATE VIEW contracts against independently created PostgreSQL 16.15 views."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import psycopg

import check_initial_system_view_inputs_cli as stock
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import assurance
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require

EMPTY = {"tables": []}
HIDDEN = "51921c477180f4b88b05329be151b0a3477a478eaa2a07200da331246c739e5e"
# Before the system view contract, 97 of these inputs deferred on a missing
# descriptor or system catalog. The other two failed early on relation_binding.
DIAGNOSTICS = "0a1ec6c7434f99be18fe0358d3a52fc48577370b7d5860837c38f1dccabe8833"
PAIRS = "02432a27d57bb2e93ee6f5c5f0cbfbcd94d75aa0ebfdcc94685cfd12f4d16fe5"
NATIVE = "f4b97057d09af723ccc4cdffad4a69fc74eb88a320d298780f74653506912192"

V = "CREATE VIEW v AS SELECT "
LOCKS = " FROM pg_lock_status()"
ACT = " FROM pg_stat_get_activity(NULL) AS a"
WAL = " JOIN pg_stat_get_wal_senders() AS w ON a.pid = w.pid"
PROG = " FROM pg_stat_get_progress_info('VACUUM') AS p"
JOIN = " LEFT JOIN pg_database AS d ON p.datid = d.oid"
IDX = " FROM pg_class c LEFT JOIN pg_index i ON c.oid = i.indrelid"
GROUPED = "sum(pg_stat_get_numscans(i.indexrelid))::bigint AS idx_scan"
CONTROLS = [
    V + "* FROM pg_catalog.pg_lock_status() AS t",
    V + "t.kind AS why, t.pid" + LOCKS + " AS t(kind)",
    V + "t.*" + LOCKS + " WITH ORDINALITY AS t",
    "CREATE VIEW public.v (reason, locker) AS SELECT locktype, pid" + LOCKS,
    V + "w.pid AS writer, a.application_name" + ACT + WAL,
    V + "p.pid, d.datname FROM pg_stat_get_progress_info('COPY') AS p" + JOIN,
    V + "CASE p.param1 WHEN 1 THEN 'first' ELSE 'other' END AS label" + PROG,
    V + "a.pid FROM pg_stat_get_activity(1) a",
    V + "a.pid FROM pg_stat_get_wal_receiver() a WHERE a.pid IS NOT NULL",
    V + "d.datname" + PROG + " JOIN pg_catalog.pg_database d ON p.datid = d.oid",
    V + "c.oid," + GROUPED + IDX + " GROUP BY c.oid",
    V + GROUPED + IDX,
    V + "c.oid, max(pg_stat_get_lastscan(i.indexrelid)) AS last" + IDX + " GROUP BY c.oid",
    V + "bad" + LOCKS,
    V + "t.bad" + LOCKS + " AS t",
    V + "pid" + ACT + WAL,
    V + "*" + LOCKS + " AS t JOIN pg_lock_status() AS t ON t.pid = t.pid",
    V + "a.pid, w.pid" + ACT + WAL,
    V + "x.pid" + ACT,
    V + "a.pid FROM pg_stat_get_activity() AS a",
    V + "* FROM pg_lock_status(1) t",
    V + "a.pid FROM pg_stat_get_activity(false) AS a",
    V + "a.pid FROM pg_stat_get_activity('bad') AS a",
    V + "p.pid" + PROG + " JOIN pg_database AS d ON p.datid = d.missing",
    V + "p.pid" + PROG + " WHERE p.missing IS NOT NULL",
    "CREATE VIEW v (a,b) AS SELECT pid" + LOCKS,
    "CREATE VIEW v (a,a) AS SELECT pid, locktype" + LOCKS,
    V + "c.oid," + GROUPED + IDX,
    V + "c.oid," + GROUPED + IDX + " GROUP BY i.indexrelid",
    V + "c.oid, sum(pg_stat_get_numscans(i.missing))" + IDX + " GROUP BY c.oid",
    V + "c.oid," + GROUPED + IDX + " GROUP BY c.missing",
    V + "*" + LOCKS + " AS t(" + ",".join(f"x{i}" for i in range(20)) + ")",
    V + "t.foo" + LOCKS + " AS t(foo, foo)",
    V + "a.pid" + ACT + " WHERE a.pid",
    V + "a.pid" + ACT + " JOIN pg_stat_get_wal_senders() AS w ON w.pid",
    # GROUP BY resolves input names before output aliases. Ambiguous targets
    # and aggregate targets fail before duplicate view names are checked.
    V + "a.pid AS backend" + ACT + " GROUP BY backend",
    V + "a.pid AS backend, a.datid AS backend" + ACT + " GROUP BY backend",
    V + "a.pid AS backend, a.pid AS backend" + ACT + " GROUP BY backend",
    V + "count(*) AS span" + ACT + " GROUP BY span",
    V + "a.pid AS datid" + ACT + " GROUP BY datid",
    V + "a.pid AS x, a.datid AS y" + ACT + " GROUP BY x, y",
    V + "a.pid AS x, count(*)" + ACT + " GROUP BY 1",
    V + "a.pid AS x, count(*)" + ACT + " GROUP BY 2",
    V + "a.pid AS x, count(*)" + ACT + " GROUP BY 3",
    V + "a.pid AS x" + ACT + " GROUP BY 0",
    V + "a.pid AS backend" + ACT + " GROUP BY a.backend",
    # A strong ELSE expression supplies the implicit name of a CASE target.
    V + "CASE a.pid WHEN 1 THEN NULL ELSE a.pid END" + ACT,
    V + "CASE a.pid WHEN 1 THEN NULL ELSE a.pid END::bigint" + ACT,
    V + "CASE a.pid WHEN 1 THEN NULL ELSE 1 END" + ACT,
    V + "CASE a.pid WHEN 1 THEN NULL ELSE sum(a.pid) END" + ACT + " GROUP BY a.pid",
    V + "CASE a.pid WHEN 1 THEN NULL ELSE coalesce(a.pid) END" + ACT,
    # An absent outer overload precedes the nested aggregate check.
    V + "sum(max(a.datid))" + ACT,
    V + "sum(a.datid)" + ACT,
    V + "max(sum(a.pid))" + ACT,
]


def observe(db, name, sql):
    require(not stock.columns(db, "public", name), ("view already exists", name))
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            columns = stock.columns(db, "public", name)
            require(columns, ("no public view", sql))
            return None, columns
    except psycopg.Error as exc:
        require(exc.sqlstate and len(exc.sqlstate) == 5, (sql, exc))
        return exc.sqlstate, []
    finally:
        require(not stock.columns(db, "public", name), ("view leaked", name))


def controls(source, catalog):
    cases = [("v", sql) for sql in CONTROLS]
    for line, name, sql, _ in source:
        target = "probe_" + str(line)
        cases.append((target, sql.replace(name, target, 1)))
    # Project every OUT parameter, including those omitted by the system views.
    for i, (name, proc) in enumerate(sorted(catalog.items()), 1):
        arg = {(): "", (23,): "NULL", (25,): "'COPY'"}[tuple(proc["inputs"])]
        target = f"all_fields_{i}"
        cases.append((target, f"CREATE VIEW {target} AS SELECT * FROM pg_catalog.{name}({arg}) AS src"))
    return cases


def hidden_boundaries(binary, path, db):
    """Physical columns can hide grouping aliases and conflict with ordinary fields in ON."""
    queries = [V + f"c.oid AS {n} FROM pg_class c GROUP BY {n}"
               for n in ("ctid", "tableoid", "xmin", "cmin", "xmax", "cmax")]
    queries.append(V + "l.slot_name FROM pg_get_replication_slots() l JOIN pg_class c ON xmin IS NOT NULL")
    first = typed(binary, path, queries, None)
    pairs = [(q, a["canonical"]) for q, a in zip(queries, first, strict=True)]
    require(fingerprint(pairs) == HIDDEN, ("hidden column SQL", fingerprint(pairs)))
    records = []
    for (sql, canonical), code in zip(pairs, ["42803"] * 6 + ["42702"], strict=True):
        require(observe(db, "v", sql) == observe(db, "v", canonical) == (code, []), (sql, code))
        records.append(dict(sql=sql, canonicalSha256=sha(canonical), sqlstate=code))
    for schema in (None, EMPTY):
        for texts in zip(*pairs, strict=True):
            items = typed(binary, path, texts, schema)
            for sql, a, b in zip(texts, first, items, strict=True):
                require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"], sql)
                for tier in ("contract", "checked"):
                    result = assurance(binary, sql, tier, path if schema else None)
                    require(result["status"] == "unsupported" and "initialSystemView" not in result
                            and "outputViews" not in result, (sql, result))
                    if tier == "contract":
                        require(result == b["static"], (sql, result, b["static"]))
    return records


def native(binary, bins, path):
    source, calls = stock.pairs(binary, bins, path)
    catalog, rows = stock.replay(bins, source, calls)
    cases = controls(source, catalog)
    first = typed(binary, path, [sql for _, sql in cases], None)
    extras = [(None, name, sql, row["canonical"]) for (name, sql), row in zip(cases, first, strict=True)]
    texts = source + extras
    require(len(texts) == len({r[2] for r in texts}) == 99, "view population changed")
    require(fingerprint(texts) == PAIRS, ("unreviewed view SQL", fingerprint(texts)))
    records = [dict(control=None, sqlstate=None, **row) for row in rows]
    with local_cluster(bins) as db:
        require(stock.functions(db, calls) == catalog, "function inventory mismatch")
        for i, (_, name, sql, canonical) in enumerate(extras, 1):
            code, columns = observe(db, name, sql)
            require(observe(db, name, canonical) == (code, columns), ("rendered view changed", sql))
            # The control SELECTs use only unquoted, literal calls in FROM.
            functions = [n for n in re.findall(r"\b(\w+)\(", sql) if n in catalog]
            if name.startswith("probe_"):
                original = next(r for r in rows if r["line"] == int(name[6:]))
                require(columns == original["columns"] and functions == original["functions"], name)
            elif name.startswith("all_fields_"):
                proc, = functions
                require([dict(name=c["name"], typeOid=c["typeOid"]) for c in columns] ==
                        catalog[proc]["outputs"], name)
            records.append(dict(line=None, control=i, name=name, sqlstate=code, sqlSha256=sha(sql),
                                canonicalSha256=sha(canonical), functions=functions, columns=columns))
        hidden = hidden_boundaries(binary, path, db)
    require(fingerprint(records) == NATIVE, ("native view comparison", fingerprint(records)))
    return texts, catalog, records, hidden


def check_result(result, tier, row, catalog, grouped):
    where = (row["line"], row["control"], tier)
    code = row["sqlstate"]
    status = ("invalid" if code else "valid") if tier == "contract" else ("rejected" if code else "checked")
    require(result["status"] == status and result.get("externalConditions")
            and "initialSystemView" in result, (where, result))
    require(result["assurance"] == ("declarative" if tier == "contract" else "executable") and
            result["profile"] == "sqlean-pg16-view-v0.1", (where, result))
    claim = result["initialSystemView"]
    target = dict(name=row["name"], schema="public")
    require(all(claim[k] == v for k, v in target.items()) and claim["grouped"] is grouped, (where, claim))
    require(claim["columns"] == row["columns"], (where, claim["columns"], row["columns"]))
    if code:
        require(claim["routines"] == [] and result["diagnostic"]["code"] == "postgresql." + code
                and result["evidence"] == "none"
                and "outputColumns" not in result and "outputViews" not in result, (where, result))
    else:
        evidence = "declarative-derivation" if tier == "contract" else "checker-acceptance"
        require(result["evidence"] == evidence and result["outputColumns"] == []
                and result["outputViews"] == [target] and result["catalogUnchanged"] is False, (where, result))
        routines = [dict(name=n, **catalog[n]) for n in row["functions"]]
        require(claim["routines"] == routines, (where, claim["routines"], routines))


def boundaries(binary, path):
    # Neither the function descriptor nor the system relation snapshot may
    # override a caller-supplied registry, an existing view or user tables.
    probes = [CONTROLS[0], CONTROLS[10], CONTROLS[11]]
    for schema in (dict(tables=[], tableFunctions=[]), dict(tables=[], views=[]),
                   dict(tables=[], views=[dict(name="v", schema="public")]),
                   dict(tables=[dict(name="t", schema="public", columns=[])])):
        for sql, row in zip(probes, typed(binary, path, probes, schema), strict=True):
            require("initialSystemView" not in row["static"], (schema, sql))
            if schema.get("views"):
                require(row["static"]["diagnostic"]["code"] == "view_exists", row)
            for tier in ("contract", "checked"):
                require("initialSystemView" not in assurance(binary, sql, tier, path), (schema, sql))
    queries = [V + "* FROM public.pg_lock_status()", V + "* FROM unrelated()",
               "CREATE TEMP VIEW v AS SELECT *" + LOCKS, "CREATE VIEW other.v AS SELECT *" + LOCKS]
    for schema in (None, EMPTY):
        for item in typed(binary, path, queries, schema):
            require("initialSystemView" not in item["static"], item)


def replay(binary, bins, path):
    texts, catalog, records, hidden = native(binary, bins, path)
    first = typed(binary, path, [t[2] for t in texts], None)
    for text, doc, row in zip(texts, first, records, strict=True):
        grouped = "GROUP BY" in " ".join(text[2].upper().split())
        check_result(doc["static"], "contract", row, catalog, grouped)
    previous = [doc["static"]["initialSystemView"]["priorDiagnostic"] for doc in first]
    require(fingerprint(previous) == DIAGNOSTICS, ("changed previous diagnostics", fingerprint(previous)))
    for schema in (None, EMPTY):
        for idx in (2, 3):
            entries = typed(binary, path, [t[idx] for t in texts], schema)
            for text, a, b, row in zip(texts, first, entries, records, strict=True):
                require(a["ast"] == b["ast"] and text[3] == b["canonical"] == a["canonical"], text[:2])
                grouped = "GROUP BY" in " ".join(text[2].upper().split())
                for tier in ("contract", "checked"):
                    result = assurance(binary, text[idx], tier, path if schema else None)
                    if tier == "contract":
                        require(result == b["static"], (text[:2], result, b["static"]))
                    check_result(result, tier, row, catalog, grouped)
                    require(result["initialSystemView"] == a["static"]["initialSystemView"], text[:2])
    boundaries(binary, path)
    return records, hidden


def primary_key_checks(binary, bins, path):
    """Renaming a key column preserves the physical dependency used in GROUP BY."""
    columns = {"pg_class": "relname", "pg_index": "indrelid", "pg_database": "datname",
               "pg_authid": "rolname", "pg_namespace": "nspname"}
    queries = [V + f"r.{col} FROM pg_catalog.{rel} r(key_alias) GROUP BY r.key_alias"
               for rel, col in columns.items()]
    queries.append(V + "c.oid FROM pg_class c GROUP BY c.relname")
    first = typed(binary, path, queries, None)
    rendered = [r["canonical"] for r in first]
    records = []
    with local_cluster(bins) as db:
        keys = db.execute("""
            SELECT c.relname, a.attname, k.conkey, k.condeferrable, k.convalidated
              FROM pg_constraint k JOIN pg_class c ON c.oid=k.conrelid
              JOIN pg_attribute a ON a.attrelid=c.oid AND a.attnum=k.conkey[1]
             WHERE c.relnamespace='pg_catalog'::regnamespace AND k.contype='p'
               AND c.relname::text=ANY(%s) ORDER BY c.relname""", (list(columns),)).fetchall()
        require(keys == [(rel, "indexrelid" if rel == "pg_index" else "oid", [1], False, True)
                         for rel in sorted(columns)], keys)
        for i, (sql, canonical) in enumerate(zip(queries, rendered, strict=True)):
            code, attrs = observe(db, "v", sql)
            require(code == (None if i < len(columns) else "42803"), (sql, code))
            require((code, attrs) == observe(db, "v", canonical), sql)
            records.append(dict(sql=sql, canonicalSha256=sha(canonical), line=None, control=f"key-{i}",
                                name="v", functions=[], sqlstate=code, columns=attrs))
    for schema in (None, EMPTY):
        for forms in (queries, rendered):
            entries = typed(binary, path, forms, schema)
            for a, b, sql, row in zip(first, entries, forms, records, strict=True):
                require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"], sql)
                for tier in ("contract", "checked"):
                    result = assurance(binary, sql, tier, path if schema else None)
                    if tier == "contract":
                        require(result == b["static"], sql)
                    check_result(result, tier, row, {}, True)
    return dict(primaryKeys=keys, records=records)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    files = [args.binary, args.local_bin / "postgres", Path(__file__), Path(stock.__file__)]
    hashes = [sha256(p.read_bytes()).hexdigest() for p in files]
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "schema.json"
        records, hidden = replay(args.binary, args.local_bin, path)
        dependencies = primary_key_checks(args.binary, args.local_bin, path)
    require(hashes == [sha256(p.read_bytes()).hexdigest() for p in files], "changed inputs")
    counts = Counter(r["sqlstate"] or "00000" for r in records)
    require(counts["00000"] == 66 and len(counts) == 12, counts)
    require(sum(len(r["columns"]) for r in records) == 637, "wrong column inventory")
    report = dict(binarySha256=hashes[0], postgresSha256=hashes[1], driverSha256=hashes[2],
                  inputsDriverSha256=hashes[3], serverVersion=160015, source=stock.SOURCE,
                  inputs=18, controls=len(records) - 18, pairsSha256=PAIRS, nativeSha256=NATIVE,
                  priorDiagnosticsSha256=DIAGNOSTICS, counts=counts, records=records,
                  dependencies=dependencies, deferredBoundariesSha256=HIDDEN, deferredBoundaries=hidden)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"PostgreSQL 16.15 verified 18 system views and {len(records) - 18} controls in both spellings, "
          "profiles and assurance levels, including all 129 OUT fields. Six dependency checks passed. Seven hidden column probes defer.")


if __name__ == "__main__":
    main()
