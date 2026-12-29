#!/usr/bin/env python3
"""Compare REGTYPE static judgments to PostgreSQL 16.15 Parse and Describe.

Only frozen SQL pairs reach the private server. All type and keyword names
come from the starting database. No probe is bound or executed.
"""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_domain_production_pairs_cli import typed
from check_guarded_utility_syntax_cli import describe
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_stock_query_analysis_cli import MODES, compare

VARIANTS = Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37/2026-12-27-query-analysis/query-variants.json"
PRIOR = "eed523beeeb61ddd93c2e346473b8e3436cb0821fc9df7686a00a3d1e119d436"


def population(db):
    require(digest(VARIANTS) == PRIOR, "review the prior registry observations")
    pending = json.loads(VARIANTS.read_bytes())["pending"]
    require(len(pending) == 9 and all(r["family"] == "registry" for r in pending.values()), "prior probes")
    names = set()
    rows = db.execute("""SELECT nspname,typname FROM pg_type JOIN pg_namespace ON typnamespace=pg_namespace.oid
                         WHERE nspname IN ('pg_catalog','information_schema')""")
    for schema, n in rows:
        if schema == "pg_catalog":
            names.update([n, f'"{n}"', f"pg_catalog.{n}", f'pg_catalog."{n}"', n + "[]", n + "[2][]"])
        else:
            names.update([f"information_schema.{n}", f"information_schema.{n}[]"])
    for (k,) in db.execute("SELECT word FROM pg_get_keywords()"):
        names.update([k, f"{k}.name", f"app.{k}", f"pg_catalog.{k}", f'"{k}"'])
    require(len(names) == 5399, "changed PG type or keyword population")
    for alias in [
        "int", "integer", "smallint", "bigint", "boolean", "real", "double precision", "float",
        "numeric", "dec", "decimal", "char", "character", "nchar", "national char", "national character",
        "varchar", "char varying", "character varying", "nchar varying", "national char varying",
        "national character varying", "bit", "bit varying", "time", "time without time zone",
        "time with time zone", "timestamp", "timestamp without time zone", "timestamp with time zone", "interval",
    ]:
        for suffix in ["", "[]", "[1][2]", " ARRAY", " ARRAY[1]"]:
            names.add(alias + suffix)
    names.update(['"pg_catalog"."int4"', '"PG_CATALOG".int4', '"int4', 'postgres.pg_catalog.int4',
                  'other.pg_catalog.int4', 'integer ARRAY[]', 'integer[bad]', 'numeric(9,2)',
                  'integer.foo', '0', '-', '09', '4294967295', '4294967296'])
    require(all("'" not in n for n in names), "invalid type population")
    reviewed = {r["source"]: r for r in pending.values()}
    texts = sorted(set(reviewed) | {f"SELECT '{n}'::regtype AS probe" for n in names})
    return texts, reviewed


PAIRS = "267a57faf93cb3fe33c6eb263dfdc1f6a96b0b39289b516dd72073eab1556859"
NATIVE = "f5a9f4c039c0bcaf87c32a305d9eada2590d575be163c5db48d723956dcc46dc"
RETAINED = {
    "fresh": "12c0e3ba5e6a1d9f6cc53a4189c7519f0679bb1c5a7e4b5fd0f28d088704f26d",
    "explicit": "099c625bb6ea4a5d455597e7527ff24e68189f2f5a60da2e79ec6b4c42b93ee4",
    "rich": "b1db6ef3e4827e9047b5fc86395d696115e24503b8066c426736e3fa62b2159c",
}
DIAGNOSTICS = "8a7a6b7485617de8f103705b274603420473b282199441cb692581f01b8aff90"
# Frozen prior reports for all earlier decisions and four deferred grammar controls.
BOUNDARY = {f"SELECT '{n}'::regtype AS probe" for n in ['"int4', 'integer ARRAY[]', 'integer[bad]', 'numeric(9,2)']}


def run(args, path):
    binary = args.binary.resolve()
    before = digest(binary)
    with local_cluster(args.local_bin) as db:
        texts, reviewed = population(db)
        first = typed(binary, path, texts, None)
        canonical = [r["canonical"] for r in first]
        pairs = list(zip(texts, canonical, strict=True))
        require(len(pairs) == 5547 and fingerprint(pairs) == PAIRS, "unreviewed regtype SQL")
        observations = []
        for source, printed in pairs:
            row = describe(db, source)
            require(describe(db, printed) == row, ("native rendering drift", source))
            observations.append(row)
        require(fingerprint(observations) == NATIVE, "changed PostgreSQL regtype observations")

    profiles, hashes = {}, {}
    for mode, schema in MODES.items():
        source = first if schema is None else typed(binary, path, texts, schema)
        rendered = typed(binary, path, canonical, schema)
        retained, diagnostics, states = [], [], Counter()
        for sql, a, b, (state, fields) in zip(texts, source, rendered, observations, strict=True):
            require(a["source"] == sql and a["ast"] == b["ast"] and a["canonical"] == b["canonical"]
                    and a["static"] == b["static"], ("rendering drift", mode, sql))
            doc = a["static"]
            if mode == "rich" or sql in BOUNDARY or "queryAnalysis" not in doc:
                retained.append((sql, doc))
                continue
            prior = doc["priorDiagnostic"]
            diagnostics.append((sql, prior))
            record = dict(occurrence=sql, sqlstate=state, fields=[list(c) for c in fields])
            compare(doc, prior["code"], record)
            require(doc["queryAnalysis"]["rule"] == "registry-input", (mode, sql, doc))
            if sql in reviewed:
                r = reviewed[sql]
                require(prior["code"] == r["reasons"][mode] and state == r["sqlstate"]
                        and record["fields"] == r["fields"] and a["canonical"] == r["canonical"], sql)
            states[state] += 1
        require(fingerprint(retained) == RETAINED[mode], ("earlier report drift", mode))
        if mode != "rich":
            require(fingerprint(diagnostics) == DIAGNOSTICS and len(diagnostics) == 5530
                    and reviewed.keys() <= {s for s, _ in diagnostics}, ("obligation drift", mode))
        profiles[mode] = dict(retained=len(retained), resolved=len(diagnostics), states=states)
        hashes[mode] = fingerprint([r["static"] for r in source])
    require(digest(binary) == before, "parser changed")
    return dict(binarySha256=before, postgresSha256=digest(args.local_bin / "postgres"), serverVersion=160015,
                driverSha256=digest(Path(__file__)), pairs=len(pairs), pairsSha256=PAIRS, nativeSha256=NATIVE,
                priorVariantsSha256=PRIOR, reviewed=len(reviewed), profiles=profiles, reportsSha256=hashes,
                boundaryControls=sorted(BOUNDARY))


if __name__ == "__main__":
    args = arguments()
    with TemporaryDirectory() as tmp:
        summary = run(args, Path(tmp) / "schema.json")
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(summary, sort_keys=True, indent=2) + "\n")
    print(summary["pairs"], "regtype pairs,", summary["profiles"]["fresh"]["resolved"], "new decisions per profile")
