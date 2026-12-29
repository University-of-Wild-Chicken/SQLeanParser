#!/usr/bin/env python3
"""Check PostgreSQL 16.15 array_append and array_prepend common element types.

Sixteen array/element pairs in both argument orders, with and without
VARIADIC. Each expression appears in eight query and routine contexts.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import NamedTuple

import check_array_dimensions_cli as arrays
import check_json_delete_bodies_cli as deletion
import check_range_literal_bodies_cli as bodies
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_guarded_utility_syntax_cli import describe
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

PRIOR = "32ae5e0166adc32e94c724b2de42935919a929ea04b1394485ff7d846a28b1b0"
SOURCES = "f075523427f73d777ca9010ffde923c9d1c16799e42c1aad18c8795ee72006bf"
RENDERED = "e0813d1543944d30e9b75d096f7e2466744d46b0a880d792b400c1d3db226849"
SYNTAX = "df138f9ad7e9f6f0aec7d74addf353d8227ff4b565d2c3db1425d436ff12a074"
NATIVE = "5256849a022f953df3a8eebeac15f4b74034a1fd3e447bfbcaafaa3d9ccc91d0"
COMPACT = "1c00e7d45d7d85a71cea5f18d5cde84faf9537590eaf3013393a8ec279220904"
PRIOR_CHECKED = {
    "fresh": "4b1095e5a8f2d40141dd217911b39b548b00432a6c52da300d4c92ee0978b507",
    "explicit": "52927d4e8c6af1d5a7aa6f3e66c0cf7728523e22a93c2413114f21386ae42d19",
}
# Full prior reports and the components retained by the new analysis.
BEFORE = {
    ("fresh", "source"): (
        "897fd8f2150ff18ff0578a8868749cec2fc10689da0ec37441c4330773536212",
        "8a7bd2200ad76a4b6b340772c0214ab5d1793455d63b005bf97b2348a3a3d5d9",
    ),
    ("fresh", "canonical"): (
        "b41615b99c936b233cd6b1a3758e01cb9e1319aa35a430e3705395af26f161da",
        "b08c140f87a9545ef9c8aa3c3b045fa71911f9a37cc5b66defae75e3e60d1027",
    ),
    ("explicit", "source"): (
        "1551830950dc78b2a8e49da1d7acaaa522340316fd8998354c17601f723e934c",
        "c4e5c10a444d871dade14e4560141b2d222e6f4637ade5eb7b7cc0f14331ac7a",
    ),
    ("explicit", "canonical"): (
        "0dcd77d8d67de6b5d3fda696fea29d3ace9adeebdc1b598352adc1527a90eacc",
        "bf6ab7d26730100415d83ceaeddb47dddd8de95d66684dd97971ff3b19e0f400",
    ),
}

# Array, element and result array type for append and prepend. Mutually
# coercible text/varchar keep the type encountered first in argument order.
PAIRS = (
    ("ARRAY[1]", "2::bigint", "bigint[]", "bigint[]"),
    ("ARRAY[1::bigint]", "2", "bigint[]", "bigint[]"),
    ("ARRAY[1::smallint]", "2", "integer[]", "integer[]"),
    ("ARRAY[1]", "2::smallint", "integer[]", "integer[]"),
    ("ARRAY[1]", "2::numeric", "numeric[]", "numeric[]"),
    ("ARRAY[1]", "NULL", "integer[]", "integer[]"),
    ("ARRAY[1]", "'2'", "integer[]", "integer[]"),
    ("ARRAY['a']", "'b'", "text[]", "text[]"),
    ("NULL", "1", "integer[]", "integer[]"),
    ("'{1,2}'", "3", "integer[]", "integer[]"),
    ("NULL", "NULL", "text[]", "text[]"),
    ("ARRAY['a'::varchar]", "'b'::text", "varchar[]", "text[]"),
    ("ARRAY['a'::text]", "'b'::varchar", "text[]", "varchar[]"),
    ("ARRAY[date '2000-01-01']", "timestamp '2024-01-01'", "timestamp[]", "timestamp[]"),
    ("ARRAY[1::real]", "2::double precision", "double precision[]", "double precision[]"),
    ("ARRAY[1::bigint]", "2::double precision", "double precision[]", "double precision[]"),
)


class Probe(NamedTuple):
    pair: int
    name: str
    variadic: bool
    target: str
    expression: str


def expressions():
    for variadic in (False, True):
        marker = "VARIADIC " if variadic else ""
        for index, (array, element, append, prepend) in enumerate(PAIRS):
            yield Probe(index, "append", variadic, append, f"array_append({array},{marker}{element})")
            yield Probe(index, "prepend", variadic, prepend, f"array_prepend({element},{marker}{array})")


def cases():
    for probe in expressions():
        for kind, sql in arrays.programs(probe.target, probe.expression):
            yield probe, kind, sql


def history(mode, p, kind):
    if p.variadic:
        return "pg_scalar_operands"
    if p.name == "prepend" and p.pair in (1, 3, 5, 6, 7, 11, 12):
        return "correction" if kind == "select" and p.pair in (11, 12) else "unchanged"
    if mode == "explicit" and p.name == "append" and p.pair in (5, 7) and kind == "select":
        return "compact"
    return "function_signature"


def preserved(mode, items, docs):
    kept = []
    for (p, kind, sql), doc in zip(items, docs, strict=True):
        previous = history(mode, p, kind)
        if previous == "unchanged":
            kept.append((sql, doc))
        elif previous == "correction":
            # The two wrong result types are checked explicitly. Retain
            # everything else, including collation and nullability.
            col, = doc["outputColumns"]
            kept.append((sql, dict(doc, outputColumns=[{k: v for k, v in col.items() if k != "type"}])))
        elif previous == "compact":
            kept.append((sql, doc["status"], doc["outputColumns"][0]["type"]))
        elif kind.startswith("plpgsql"):
            kept.append((sql, {k: v for k, v in doc.items() if k != "bodyAssurance"}))
        elif kind == "do":
            kept.append((sql, doc["inlineCompilation"]))
    return fingerprint(kept)


def native(db, p, kind, sql, oid):
    if kind != "select":
        return deletion.routine(db, kind, sql)
    state, fields = describe(db, sql)
    require(state == "00000" and fields == [("v", oid)], (sql, state, fields, p.target, oid))
    with db.transaction(force_rollback=True):
        result, = db.execute("SELECT v::text FROM (" + sql.removesuffix(";") + ") AS q").fetchone()
    require(result is not None, ("unexpected NULL result", sql))
    return state, "00000", result


def oracle(bins, items, rendered):
    observations, values = [], {}
    with local_cluster(bins) as db:
        require(db.info.server_version == 160015 and db.execute("SHOW check_function_bodies").fetchone() == ("on",),
                "unexpected PostgreSQL settings")
        targets = sorted({p.target for p, _, _ in items})
        oids = {t: db.execute("SELECT %s::regtype::oid", (t,)).fetchone()[0] for t in targets}
        for (p, kind, sql), canonical in zip(items, rendered, strict=True):
            obs = native(db, p, kind, sql, oids[p.target])
            require(native(db, p, kind, canonical, oids[p.target]) == obs, (sql, canonical, obs))
            key = p.pair, p.name
            if kind == "select" and not p.variadic:
                values[key] = obs[2]
            value = values[key] if kind in ("select", "sql-string", "sql-return", "plpgsql-function") else None
            require(obs == ("00000", None if kind == "do" else "00000", value), (sql, obs, value))
            observations.append(obs)
    return oids, observations


def projection(row, target, compact):
    sql, doc = row["source"], row["static"]
    bodies.decision(doc, "00000", sql)
    collation = "default" if target in ("text[]", "varchar[]") else None
    require(doc["outputColumns"] == [dict(name="v", type=target, nullable=compact)]
            and doc["typePrecision"] == "exact" and doc["outputCollations"] == [collation]
            and doc["catalogUnchanged"] and bool(doc.get("externalConditions")) == compact, (sql, doc))


def executable(binary, path, row, target, compact):
    sql = row["source"]
    report = assurance(binary, sql, "checked", path)
    # Expanded output labels the int4 array family int[]. The independently
    # checked projection still has to name the exact native result type.
    if report["profile"] == "sqlean-expanded-v0" and target == "integer[]":
        target = "int[]"
    require(report["assurance"] == "executable" and report["status"] == "checked"
            and report["evidence"] == "checker-acceptance" and report["typePrecision"] == "family"
            and report["outputColumns"] == [dict(name="v", type=target, nullable=compact)]
            and report["catalogUnchanged"] and bool(report.get("externalConditions")) == compact, (sql, report))
    return report


def check_batch(binary, path, mode, spelling, items, rows, observations, prior=False):
    require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX, (mode, spelling, "syntax drift"))
    reports = [r["static"] for r in rows]
    checked, compact_results = [], []
    changes, stages, reasons = Counter(), Counter(), Counter()
    for (p, kind, sql), row, doc, obs in zip(items, rows, reports, observations, strict=True):
        previous = history(mode, p, kind)
        body = kind.startswith("plpgsql")
        pending = previous in ("pg_scalar_operands", "function_signature")
        # The new direct rule establishes a non-NULL result even for a
        # NULL argument. Only the two old catalog certificates were nullable.
        compact = prior and previous == "compact"
        if prior and pending:
            result = doc["bodyAssurance"] if body else doc
            require(result["status"] == "unsupported" and result["diagnostic"]["code"] == previous, (sql, result))
        elif kind == "select":
            # The prior incorrectly chose the array's element type for
            # mixed text/varchar prepend. The current target is the first
            # argument type, independently verified against the server.
            target = PAIRS[p.pair][2] if prior and previous == "correction" else p.target
            projection(row, target, compact)
        else:
            bodies.check(kind, row, obs[:2], mode)
        if kind == "select":
            if prior and not compact:
                result = assurance(binary, row["source"], "checked", path)
                require(result["status"] == "rejected" and result["diagnostic"]["code"] == "expanded.rejected",
                        (sql, result))
            else:
                result = executable(binary, path, row, p.target, compact)
            checked.append(result)
            if compact:
                compact_results.append((doc, result))
        if pending:
            changes[("body" if body else "statement") + "/unsupported/valid"] += 1
            reasons[previous] += 1
        else:
            changes["compact/direct" if previous == "compact" else previous] += 1
        stages[kind + "/" + ("variadic" if p.variadic else "ordinary")] += 1
    old, retained = BEFORE[mode, spelling]
    require(preserved(mode, items, reports) == retained, ("retained reports changed", mode, spelling))
    if prior and mode == "explicit":
        require(fingerprint(compact_results) == COMPACT, ("compact certificates changed", spelling))
    if prior:
        require(fingerprint(reports) == old and fingerprint(checked) == PRIOR_CHECKED[mode],
                (mode, spelling, "prior reports changed"))
        return
    same = 2 if mode == "explicit" else 0
    require(changes == Counter({"unchanged": 54, "correction": 2, "compact/direct": same,
                                "statement/unsupported/valid": 342 - same, "body/unsupported/valid": 114}), changes)
    require(reasons == {"pg_scalar_operands": 256, "function_signature": 200 - same}, reasons)
    require(len(checked) == 64, (mode, spelling, len(checked)))
    return dict(stages=stages, transitions=changes, deferredByCode=reasons, priorReportsSha256=old,
                reportsSha256=fingerprint(reports), retainedSha256=retained, executableChecks=len(checked),
                priorExecutableSha256=PRIOR_CHECKED[mode], executableSha256=fingerprint(checked),
                executableTransitions={"expanded.rejected/checked": 64 - same, "checked/checked": same},
                priorCompactCertificates=same, compactCertificates=len(compact_results))


def run(args, path):
    binary, bins, prior = args.binary.resolve(), args.local_bin.resolve(), args.prior_binary
    start = digest(binary)
    if prior:
        require(digest(prior) == PRIOR, "wrong prior executable")
    items = list(cases())
    sources = [sql for _, _, sql in items]
    require(fingerprint(items) == SOURCES and len(set(sources)) == len(items) == 512, "array programs changed")
    profiles = {}
    for mode, schema in (("fresh", None), ("explicit", dict(tables=[]))):
        rows = typed(binary, path, sources, schema)
        rendered = [r["canonical"] for r in rows]
        require(fingerprint(rendered) == RENDERED and len(set(rendered)) == len(items), "rendering changed")
        if mode == "fresh":
            oids, observations = oracle(bins, items, rendered)
            require(fingerprint((oids, observations)) == NATIVE, "native array types or runtime results changed")
        alternate = typed(binary, path, rendered, schema)
        for sql, a, b in zip(sources, rows, alternate, strict=True):
            require(a["source"] == sql and b["source"] == a["canonical"].removesuffix(";")
                    and a["ast"] == b["ast"] and a["canonical"] == b["canonical"], sql)
        spellings = {}
        supplied = path if schema else None
        for spelling, forms, batch in (("source", sources, rows), ("canonical", rendered, alternate)):
            if prior:
                check_batch(prior, supplied, mode, spelling, items, typed(prior, path, forms, schema),
                            observations, prior=True)
            spellings[spelling] = check_batch(binary, supplied, mode, spelling, items, batch, observations)
        profiles[mode] = spellings
    require(start == digest(binary) and (not prior or digest(prior) == PRIOR), "parser changed during replay")
    calls = sum(kind != "select" and obs[1] is not None for (_, kind, _), obs in zip(items, observations, strict=True))
    require(calls == 384, calls)
    return dict(binarySha256=start, priorBinarySha256=PRIOR, driverSha256=digest(Path(__file__)),
                helpers={Path(m.__file__).name: digest(Path(m.__file__)) for m in (arrays, bodies, deletion)},
                serverVersion=160015, postgresSha256=digest(bins / "postgres"), pairs=len(items),
                sourcesSha256=SOURCES, canonicalSha256=RENDERED, syntaxSha256=SYNTAX, nativeSha256=NATIVE,
                nativeTypeOids=oids, callsPerSpelling=calls, inputPairs=len(PAIRS),
                expressions=len(list(expressions())),
                correctedTypes={p.expression: dict(prior=PAIRS[p.pair][2], native=p.target)
                                for p in expressions() if history("fresh", p, "select") == "correction"},
                profiles=profiles)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    opts = parser.parse_args()
    with TemporaryDirectory() as temp:
        report = run(opts, Path(temp) / "schema.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["pairs"], "array promotion programs,", report["callsPerSpelling"], "calls per spelling,",
          report["profiles"]["fresh"]["source"]["transitions"])
