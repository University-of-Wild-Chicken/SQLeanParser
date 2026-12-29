#!/usr/bin/env python3
"""Check catalog casts in SQL and PL/pgSQL definitions without invoking the routines.

Only the six definition forms count as programs. A temporary view independently
checks the expression that PL/pgSQL would prepare on first use. Never query
the view, run DO, or invoke any of the functions under test.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import NamedTuple

import audit_scalar_catalog_casts as casts
import check_array_dimensions_cli as arrays
import check_exact_builtins_cli as exact
import check_range_literal_bodies_cli as bodies
from check_assurance_cli import EXE, ROOT
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

INDEX = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-28-scalar-coercions/catalog-screen.tsv"
INDEX_SHA = "e5587cdf9cc7f597c629dd64010d5e26c9e7f8410c32663f2f1cd12af05159f8"
SOURCES = "a99673ba6d19da14140ec35cba0d6e6fa5986e41452e8bae1dbfa64f81a57b92"
RENDERED = "3fdd90f598604bd049d5599564e11b6bee2bf39672518fd030e495ca59c116c8"
VIEW_RENDERED = "d01ffdc9f9fa0e23dc443e1bcfa41f890c8f65f5cedaa5e238abea576eacd157"
SYNTAX = "42e2762ee91382c85f7583801db63be5d9de4a78c2c33bf295d8ab4f4e0274ed"
REGISTRATIONS = "34fb20244d44241fc4cb7066b65a2695cb63ae33454bb5e7c27fdefc1eb688f4"
PRIOR = "afed2aa65c859a10800398f63ad485ac87929d4074a33885a7819c975520cd5d"
PRIOR_LABELS = "953f6fad75f9cecb5f02fb39525a9ba1aabf0be9e1c581130edba63d44407a6c"
RETAINED = "cbe7bd6ba09771d0593aa7fce2a4568392271b9800a5c870ca8ba4a91820abe5"
# Fingerprints of ordered per-row digests keep the ASTs and reports batch-local.
# The second digest pins PL/pgSQL registration with only bodyAssurance removed.
BEFORE = {
    ("fresh", "source"): ("6df68a0d069ae7496d6ffcec0ac6f86df272985a31f7d5c3298fad9111e52fcb",
                          "0e098fe2d9602bbe9426c00cd897022a549f3e41a92ff5c93ae96ca38b927d3e"),
    ("fresh", "canonical"): ("74820f73244ee5f2a273e8de5045f4d228723787486517cee51c5c56a7a0cd99",
                             "a36ea4da4a870dae873206853d1003ab44badbe2550fccde3dfe55879a50b4e1"),
    ("explicit", "source"): ("077e128aaa6a04cd82626b38792ea80a3ef28d0ed49b98c6dee5cd36af033ac7",
                             "ea9137522b21737ffc7908f3056836aabffc3ff8d6cf6f4d5ebed0034b9b43a5"),
    ("explicit", "canonical"): ("077e128aaa6a04cd82626b38792ea80a3ef28d0ed49b98c6dee5cd36af033ac7",
                                "ea9137522b21737ffc7908f3056836aabffc3ff8d6cf6f4d5ebed0034b9b43a5"),
}

# Compact encoding of the prior binary's decisions, checked against PRIOR_LABELS.
# All six forms agreed. The 245 accepted VARIADIC rows and their ordinary
# counterparts were valid. A further 175 ordinary rows were valid in these
# families. Other prior standalone successes did not carry over to bodies.
EXTRA_ORDINARY = set("""
    date_trunc get_bit hash_numeric hash_numeric_extended hashbpchar hashbpcharextended
    hashfloat4 hashfloat4extended hashfloat8 hashfloat8extended hashint2extended hashint4
    hashint4extended hashint8 hashint8extended hashname hashnameextended hashtext
    hashtextextended interval_hash interval_hash_extended jsonb_hash_extended lcm
    make_timestamptz quote_nullable set_bit time_hash_extended timestamp_hash
    timestamp_hash_extended timetz_hash timetz_hash_extended uuid_hash_extended width_bucket
""".split())


class Case(NamedTuple):
    kind: str
    sql: str
    state: str
    previous: tuple


def programs(rows):
    for ordinary, marked in zip(rows[::2], rows[1::2], strict=True):
        for row in (ordinary, marked):
            expr = row["sql"].removeprefix("SELECT ").removesuffix(" AS v")
            name = expr.split("(", 1)[0].removeprefix("pg_catalog.")
            retained = marked["fresh"] == "matched/valid" or (
                row is ordinary and name in EXTRA_ORDINARY and row["fresh"] == "matched/valid")
            reason = "function_signature" if row is ordinary else "pg_scalar_operands"
            old = ("valid", None) if retained else ("unsupported", reason)
            # Both ambiguous function families return text for either overload.
            out = row["result"] or "text"
            typ = exact.SQL_TYPES.get(out, out.upper()).split("(")[0]
            if out == "timestamptz":
                typ = "TIMESTAMP WITH TIME ZONE"
            elif out == "timetz":
                typ = "TIME WITH TIME ZONE"
            for kind, sql in arrays.programs(typ, expr):
                if kind not in ("do", "select"):
                    yield Case(kind, sql, row["state"], old)


def register(db, sql):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
    except psycopg.Error as exc:
        require(exc.sqlstate == "42725", (sql, exc.sqlstate))
        return exc.sqlstate
    return "00000"


def oracle(bins, binary, path, rows, items, rendered):
    queries = [row["sql"] for row in rows]
    printed = [r["canonical"] for i in range(0, len(queries), 128)
               for r in typed(binary, path, queries[i:i+128], None)]
    require(fingerprint(printed) == VIEW_RENDERED and fingerprint(rendered) == RENDERED,
            "unreviewed canonical SQL")
    observations, states = [], []
    with local_cluster(bins) as db:
        require(db.info.server_version == 160015 and db.execute("SHOW check_function_bodies").fetchone()
                == ("on",), "unexpected PostgreSQL settings")
        _, generated = casts.inputs(db)
        require(fingerprint(generated) == casts.SOURCES and [c[-1] for c in generated] == queries,
                "different catalog cast population")
        for row, canonical in zip(rows, printed, strict=True):
            obs = casts.observe(db, row["sql"])
            expected = [row[k] for k in ("state", "functionOid", "result", "typmod", "collation")]
            require(["" if x is None else str(x) for x in obs] == expected and
                    casts.observe(db, canonical) == obs, (row["sql"], obs))
            observations.append(obs)
        require(fingerprint(observations) == casts.NATIVE, "standalone observations changed")
        for case, canonical in zip(items, rendered, strict=True):
            expected = "00000" if case.kind.startswith("plpgsql") else case.state
            require(register(db, case.sql) == register(db, canonical) == expected, (case, canonical))
            states.append(expected)
        require(fingerprint(states) == REGISTRATIONS, "registration observations changed")
    return dict(expressions=len(rows), expressionStates=Counter(o[0] for o in observations),
                expressionObservationsSha256=casts.NATIVE, expressionRenderingsSha256=VIEW_RENDERED,
                registrations=Counter(states), registrationStatesSha256=REGISTRATIONS,
                plpgsqlExpressionStates=Counter(c.state for c in items if c.kind.startswith("plpgsql")))


class Snapshot(NamedTuple):
    status: str
    code: str | None
    decision: str
    creation: str | None
    report: str


def snapshot(case, doc):
    result, creation = doc, None
    if case.kind.startswith("plpgsql"):
        bodies.decision(doc, "00000", case.sql)
        result = doc["bodyAssurance"]
        require(doc["stage"] == "plpgsql-creation" and result["stage"] == "plpgsql-body", case.sql)
        creation = fingerprint({k: v for k, v in doc.items() if k != "bodyAssurance"})
    code = (result.get("diagnostic") or {}).get("code")
    if result["status"] == "unsupported":
        require(code and result["assurance"] == "declarative" and result["evidence"] == "none",
                (case.sql, result))
    else:
        bodies.decision(result, case.state, case.sql)
        require(case.state != "00000" or not code, (case.sql, result))
    decision = fingerprint(result)
    return Snapshot(result["status"], code, decision, creation, fingerprint(doc) if creation else decision)


def replay(binary, path, items, texts, schema, jobs):
    def batch(start):
        subset = texts[start:start+192]
        rows = typed(binary, path.with_name(f"schema-{start}.json"), subset, schema)
        part = []
        for i, (sql, row) in enumerate(zip(subset, rows, strict=True), start):
            require(row["source"] == sql.removesuffix(";"), (i, sql, row["source"]))
            part.append((fingerprint((row["ast"], row["canonical"])), row["canonical"],
                         snapshot(items[i], row["static"])))
        return part

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        data = [r for group in pool.map(batch, range(0, len(items), 192)) for r in group]
    require(fingerprint([r[0] for r in data]) == SYNTAX, "different typed tree or rendering")
    return [r[1] for r in data], [r[2] for r in data]


def baseline(args, path, key, items, texts, schema):
    mode, spelling = key
    cache = args.prior_cache / f"{mode}-{spelling}.json" if args.prior_cache else None
    if args.prior_binary:
        _, rows = replay(args.prior_binary, path, items, texts, schema, args.jobs)
    elif cache:
        rows = [Snapshot(*r) for r in json.loads(cache.read_text())]
    else:
        return
    require(fingerprint(rows) == BEFORE[key][0] and fingerprint([r[:2] for r in rows]) == PRIOR_LABELS,
            ("unexpected prior reports", key))
    if args.prior_binary and cache:
        cache.parent.mkdir(exist_ok=True, parents=True)
        cache.write_text(json.dumps(rows, separators=(",", ":")) + "\n")
    return rows


def compare(key, items, rows, before):
    previous, creation = BEFORE[key]
    transitions, reasons, pending, retained = Counter(), Counter(), [], []
    forms, stages = {}, {}
    for i, (item, row) in enumerate(zip(items, rows, strict=True)):
        old, reason = item.previous
        if before:
            prior = before[i]
            require(prior.creation == row.creation and (old == "unsupported" or prior == row),
                    ("earlier decision changed", key, item.sql))
        if old != "unsupported":
            require(row.status == old, ("lost decision", key, item.sql))
            retained.append(row.decision)
        if row.status == "unsupported":
            reasons[row.code] += 1
            pending.append((item.sql, row.code))
        transition = (reason or old) + "->" + row.status
        transitions[transition] += 1
        forms.setdefault(item.kind, Counter())[transition] += 1
        stage = "plpgsql-body" if item.kind.startswith("plpgsql") else "sql-definition"
        stages.setdefault(stage, Counter())[transition] += 1
    require(fingerprint(retained) == RETAINED and fingerprint([r.creation for r in rows]) == creation,
            ("prior decisions or PL/pgSQL registrations changed", key))
    return dict(priorSnapshotSha256=previous, reportsSha256=fingerprint([r.report for r in rows]),
                creationSha256=creation, retainedSha256=RETAINED, retained=len(retained),
                resolved=len(items) - len(retained) - len(pending), transitions=transitions,
                byStage=stages, byForm=forms,
                decisions=Counter(r.status for r in rows), unsupportedReasons=reasons,
                unsupportedSha256=fingerprint(pending), labelsSha256=fingerprint([r[:2] for r in rows]))


def run(args, path):
    binary = args.binary.resolve()
    start = digest(binary)
    if args.prior_binary:
        require(digest(args.prior_binary) == PRIOR, "unexpected prior parser")
    require(digest(INDEX) == INDEX_SHA, "catalog-screen.tsv changed")
    with INDEX.open() as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    items = list(programs(rows))
    sources = [c.sql for c in items]
    require(len(rows) == 6122 and len(items) == len(set(sources)) == 36732 and
            fingerprint(sources) == SOURCES and fingerprint([i.previous for i in items]) == PRIOR_LABELS,
            "catalog body population or baseline changed")
    profiles = {}
    for mode, schema in (("fresh", None), ("explicit", {"tables": []})):
        profiles[mode] = {}
        texts = sources
        for spelling in ("source", "canonical"):
            key = mode, spelling
            prior = baseline(args, path, key, items, texts, schema)
            rendered, snapshots = replay(binary, path, items, texts, schema, args.jobs)
            profiles[mode][spelling] = compare(key, items, snapshots, prior)
            if key == ("fresh", "source"):
                native = oracle(args.local_bin, binary, path, rows, items, rendered)
            texts = rendered
        require(profiles[mode]["source"]["labelsSha256"] == profiles[mode]["canonical"]["labelsSha256"],
                ("spelling changed a decision or diagnostic", mode))
    require(digest(binary) == start and (not args.prior_binary or digest(args.prior_binary) == PRIOR),
            "parser changed during replay")
    return dict(binarySha256=start, priorBinarySha256=PRIOR, priorLabelsSha256=PRIOR_LABELS,
                driverSha256=digest(Path(__file__)), postgresSha256=digest(args.local_bin / "postgres"),
                helpers={Path(m.__file__).name: digest(Path(m.__file__)) for m in (arrays, exact, casts, bodies)},
                serverVersion=160015, indexSha256=INDEX_SHA, sourcesSha256=SOURCES, syntaxSha256=SYNTAX,
                canonicalSha256=RENDERED, programs=len(items), registrationsPerSpelling=len(items),
                callsPerSpelling=0, nativePerSpelling=native, profiles=profiles)


def require_complete(report):
    for mode, data in report["profiles"].items():
        for spelling, result in data.items():
            require(result["decisions"] == {"valid": 36696, "invalid": 36} and
                    result["retained"] == 3990 and result["resolved"] == 32742,
                    ("incomplete catalog body check", mode, spelling, result["decisions"],
                     result["unsupportedReasons"]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--prior-cache", type=Path,
                        help="read pinned snapshots, or write them when --prior-binary is supplied")
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--allow-unsupported", action="store_true",
                        help="audit a partial parser while still checking every decided result")
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        report = run(args, Path(folder) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    for profile, data in report["profiles"].items():
        print(profile, report["programs"], "programs,", data["source"]["decisions"],
              data["source"]["unsupportedReasons"])
    if not args.allow_unsupported:
        require_complete(report)
