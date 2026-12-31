#!/usr/bin/env python3
"""Check scalar hash keys against every PostgreSQL 16.15 stock hash class."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance
from check_supplied_indexes_cli import initialize, observe, verify


TYPES = ("smallint integer bigint real float8 numeric text varchar char name boolean "
         "bytea jsonb uuid date time timetz timestamp timestamptz interval").split()
CLASSES = "21d95200c9c54be5727cc6665da9e4c0ea3c9d3b251664c3cc9cacd9bc823716"
PRIOR = "b24a0dd2263ed8ee0a07be0304c699865c8543c94c5ad66275ccb3329d8fc928"
NATIVE = "bdb2d6700f84c4b5651b80af8ded2fbe209c4dd1a52b58eb7a19671e45894fa6"


def inputs(db):
    rows = db.execute("""
        SELECT opcname, opcintype::regtype::text, opcdefault
        FROM pg_opclass o JOIN pg_am m ON m.oid=o.opcmethod
        WHERE m.amname='hash' AND o.opcnamespace='pg_catalog'::regnamespace
        ORDER BY opcname COLLATE "C" """).fetchall()
    require(db.info.server_version == 160015 and len(rows) == 41 and fingerprint(rows) == CLASSES,
            "Changed PostgreSQL hash operator class inventory")
    columns = [dict(name=f"col{i}", type=t, nullable=True) for i, t in enumerate(TYPES)]
    schema = initialize(db, dict(tables=[dict(name="hash_source", columns=columns)]))
    queries = [f"CREATE INDEX ix ON hash_source USING hash ({col['name']}{suffix})"
               for col in columns for suffix in [""] + [f" pg_catalog.{name}" for name, _, _ in rows]]
    return schema, queries


def run(args, path):
    binary, server = digest(args.binary), digest(args.local_bin / "postgres")
    with local_cluster(args.local_bin) as db:
        schema, queries = inputs(db)
        path.write_text(json.dumps(schema))
        if args.prior_binary:
            before = [d["static"] for d in typed(args.prior_binary, path, queries)]
            require(fingerprint(before) == PRIOR and all(d["status"] == "unsupported" and
                    d["diagnostic"]["code"] == "index_method" for d in before), "Changed prior hash decisions")
        source = typed(args.binary, path, queries)
        printed = typed(args.binary, path, [doc["canonical"] for doc in source])
        native = []
        for sql, a, b in zip(queries, source, printed, strict=True):
            require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"] and a["static"] == b["static"],
                    ("typed round trip", sql))
            pair = [observe(db, q) for q in (sql, a["canonical"])]
            require(pair[0] == pair[1], ("PostgreSQL round trip", sql, pair))
            native.append(pair[0])
    states = Counter(v[0] for v in native)
    require(states == {"00000": 52, "42804": 788} and fingerprint(native) == NATIVE, states)

    def check(row):
        sql, doc, expected = row
        both = [[assurance(args.binary, q, tier, path) for tier in ("contract", "checked")]
                for q in (sql, doc["canonical"])]
        require(both[0] == both[1] and doc["static"] == both[0][0], ("assurance round trip", sql))
        verify(sql, both[0], schema, expected, False, False)
        return both[0]

    with ThreadPoolExecutor(max_workers=4) as pool:
        results = list(pool.map(check, zip(queries, source, native, strict=True)))
    require(binary == digest(args.binary) and server == digest(args.local_bin / "postgres"), "Changed executable")
    require(all(n[0] == "00000" for n in native[::42]), "Missing default hash operator class")
    accepted = {t: [r[1]["keys"][0]["className"] for r in native[i*42:(i+1)*42] if r[0] == "00000"]
                for i, t in enumerate(TYPES)}
    return dict(driverSha256=digest(Path(__file__)), binarySha256=binary, postgresSha256=server,
                serverVersion=160015, priorStaticSha256=PRIOR, classesSha256=CLASSES, stockClasses=41, inputTypes=TYPES,
                defaultClass={t: row[0] for t, row in accepted.items()},
                explicitClasses={t: row[1:] for t, row in accepted.items()},
                schemaSha256=fingerprint(schema), queriesSha256=fingerprint(queries), contexts=len(queries),
                typedChecks=2*len(source), nativeChecks=2*len(native), directAssuranceChecks=4*len(results),
                nativeSha256=fingerprint(native), reportsSha256=fingerprint(results), sqlstates=states)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--prior-binary", type=Path)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--report-json", type=Path)
    args = cli.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(args, Path(tmp) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("Hash class checks", report["contexts"], report["sqlstates"])


if __name__ == "__main__":
    main()
