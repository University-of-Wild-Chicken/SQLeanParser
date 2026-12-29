#!/usr/bin/env python3
"""Measure exact-lookup limits with bare NULLs in a competing overload set.

Install the fixed stock mirrors for a single name at a time. An ordinary
and a VARIADIC-marked call can have different candidates. Count distinct
SQL strings per search path after replacing any nonempty subset of arguments by NULL.
Never invoke the calls, or treat a deferral as an invalid query.
"""
import argparse
from collections import Counter, defaultdict
from itertools import combinations, groupby
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

import generate_postgresql_scalar_catalog as catalog
from check_assurance_cli import EXE
from check_catalog_coercions_cli import type_sql
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_scalar_catalog_cli import INVENTORY, PATHS, declaration


def queries(facts):
    # Erasing one cast can erase the only distinction between two overloads.
    seen = set()
    for f in facts:
        positions = range(len(f.inputs))
        masks = (m for count in range(1, len(f.inputs) + 1) for m in combinations(positions, count))
        for mask in masks:
            args = ["NULL" if j in mask else f"CAST(NULL AS {type_sql(t)})" for j, t in enumerate(f.inputs)]
            for marked in (False, True):
                call = args.copy()
                if marked:
                    call[-1] = "VARIADIC " + call[-1]
                sql = f'SELECT "{f.name}"({", ".join(call)}) AS v'
                if sql not in seen:
                    seen.add(sql)
                    yield f.name, sql


def native(db, sql):
    try:
        with db.transaction(force_rollback=True):
            db.execute("CREATE TEMP VIEW unknown_input AS " + sql)
            db.execute("SET LOCAL search_path TO pg_catalog")
            row, = db.execute("""
                SELECT a.atttypid, a.atttypmod, c.collname, n.nspname, p.proname, p.proargtypes::oid[],
                       CASE WHEN n.nspname='pg_catalog' THEN p.oid END
                  FROM pg_rewrite r JOIN pg_attribute a ON a.attrelid=r.ev_class
                  LEFT JOIN pg_collation c ON c.oid=a.attcollation
                  LEFT JOIN pg_proc p ON p.oid=substring(r.ev_action::text FROM ':funcid ([0-9]+)')::oid
                  LEFT JOIN pg_namespace n ON n.oid=p.pronamespace
                 WHERE r.ev_class='pg_temp.unknown_input'::regclass AND r.rulename='_RETURN'
                   AND a.attnum=1 AND a.attname='v'""").fetchall()
            return ("00000", *row)
    except psycopg.Error as err:
        require(err.sqlstate is not None and err.sqlstate[:2] in ("42", "22"), (sql, err))
        return (err.sqlstate,)


def replay(binary, snapshot, queries, contexts):
    # Bound both the per-statement JSON document and the SQL batch. Keep
    # each query and its own catalog at the same index on both replays.
    require(len(queries) == len(contexts), "unaligned statement contexts")
    result = []
    for i in range(0, len(queries), 256):
        schema = dict(statementContexts=contexts[i:i+256])
        result.extend(typed(binary, snapshot, queries[i:i+256], schema))
    return result


def audit(db, binary, snapshot, verify=None):
    facts = catalog.stock_identities()
    require(db.info.server_version == 160015 and fingerprint(catalog.validate_stock_inventory(db)) == INVENTORY,
            "stock catalog changed")
    definitions = defaultdict(list)
    for f in facts:
        definitions[f.name].append(declaration(f))
    cases = sorted(queries(facts))
    sources = [q for _, q in cases]
    order = list(PATHS)
    replies, observations = {}, {key: [] for key in order}
    canonical = None
    syntax = None
    for mode, search in PATHS.items():
        contexts = [
            dict(tables=[], routineRegistry=dict(searchPath=search, definitions=definitions[name]))
            for name, _ in cases]
        rows = replay(binary, snapshot, sources, contexts)
        rendered = [r["canonical"] for r in rows]
        require(canonical is None or rendered == canonical, "path affected syntax")
        canonical = rendered
        current = fingerprint([(r["ast"], r["canonical"]) for r in rows])
        require(syntax is None or current == syntax, "path affected syntax tree")
        syntax = current
        again = replay(binary, snapshot, canonical, contexts)
        for sql, a, b in zip(sources, rows, again, strict=True):
            require(a["source"] == sql and a["canonical"] == b["canonical"] and a["ast"] == b["ast"]
                    and a["static"] == b["static"], ("round trip", sql))
        replies[mode] = [r["static"] for r in rows]
    for name, group in groupby(zip(cases, canonical, strict=True), key=lambda entry: entry[0][0]):
        batch = list(group)
        with db.transaction(force_rollback=True):
            for ddl in definitions[name]:
                db.execute(ddl)
            for mode, search in PATHS.items():
                db.execute("SET LOCAL search_path = " + ", ".join(search))
                for (_, sql), text in batch:
                    a, b = native(db, sql), native(db, text)
                    require(a == b and (a[0] != "00000" or a[5] == name), (mode, sql, a, b))
                    observations[mode].append(a)
    summaries = {}
    index = ["mode\tsql\tstate\toutputOid\tcollation\tschema\tdeclaredInputOids\tstockOid\tstatus\tdiagnostic"]
    for mode in order:
        outcomes, reasons, states, winners = Counter(), Counter(), Counter(), Counter()
        for sql, native_row, report in zip(sources, observations[mode], replies[mode], strict=True):
            if verify is not None:
                verify(mode, sql, report, native_row)
            state = native_row[0]
            status = report["status"]
            reason = report.get("diagnostic", {}).get("code", "")
            states[state] += 1
            outcomes[status] += 1
            if status == "unsupported":
                reasons[reason] += 1
            elif status == "valid":
                require(state == "00000", (mode, sql, state, report))
            else:
                require(status == "invalid" and reason == "postgresql." + state, (mode, sql, state, report))
            fields = [""] * 5
            if state == "00000":
                _, oid, mod, coll, ns, _, args, stock = native_row
                require(mod == -1 and ns in ("pg_catalog", "public"), (mode, sql, native_row))
                fields = [str(oid), coll or "", ns, ",".join(map(str, args)), str(stock or "")]
                winners[ns] += 1
            index.append("\t".join([mode, sql, state, *fields, status, reason]))
        summaries[mode] = dict(searchPath=PATHS[mode], decisions=outcomes, deferredByReason=reasons,
                               nativeStates=states, nativeWinners=winners, nativeSha256=fingerprint(observations[mode]),
                               reportsSha256=fingerprint(replies[mode]))
    counts = Counter(sql.count("NULL") - sql.count("CAST(") for sql in sources)
    return dict(programs=len(sources), byUnknownPositions={str(k): v for k, v in counts.items()},
                names=len(set(n for n, _ in cases)), definitions=len(facts),
                contexts=len(sources)*len(order), nativeChecks=2*len(sources)*len(order),
                typedChecks=2*len(sources)*len(order), sourcesSha256=fingerprint(sources),
                canonicalSha256=fingerprint(canonical), syntaxSha256=syntax, inventorySha256=INVENTORY,
                profiles=summaries), "\n".join(index) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path, required=True)
    parser.add_argument("--index", type=Path, required=True)
    opts = parser.parse_args()
    start = digest(opts.binary)
    with TemporaryDirectory() as folder, local_cluster(opts.local_bin) as db:
        result, index = audit(db, opts.binary, Path(folder) / "catalog.json")
    require(digest(opts.binary) == start, "parser changed")
    opts.index.write_text(index)
    result.update(indexSha256=digest(opts.index), binarySha256=start, driverSha256=digest(Path(__file__)),
                  postgresSha256=digest(opts.local_bin / "postgres"), serverVersion=160015)
    opts.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["programs"], "programs", {k: v["decisions"] for k, v in result["profiles"].items()})
