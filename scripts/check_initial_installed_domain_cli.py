#!/usr/bin/env python3
"""Check independent domain registrations from information_schema.sql."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import assurance
from check_postgresql_bootstrap_cli import sources, fingerprint, sha
from check_postgresql_grammar_cli import require

EMPTY = {"tables": []}
SOURCE = "information_schema.sql"
PAIRS = "cd490dee29351d8a2c56c172bbdbc08dd9075a8509ebf3df9eebba205537d661"
NATIVE = "168f4da174a5d1784043e84e2b550655032359c95d052b48b8d119c84dc94094"
CONTROLS = [
    'CREATE DOMAIN public."User Label" AS pg_catalog.name;',
    'CREATE DOMAIN public.user_label AS name;',
    'CREATE DOMAIN created_at AS timestamp WITH TIME ZONE DEFAULT CURRENT_TIMESTAMP;',
    'CREATE DOMAIN public.updated_at AS timestamp(6) WITH TIME ZONE DEFAULT CURRENT_TIMESTAMP(0);',
    """CREATE DOMAIN public.season AS varchar(10) COLLATE pg_catalog."C"
       CONSTRAINT ok CHECK (VALUE IN ('SPRING','SUMMER','FALL'));""",
    """CREATE DOMAIN public.tag AS varchar COLLATE "C"
       CONSTRAINT "Allowed" CHECK (VALUE IN ('O''Reilly','雪'));""",
]


def pairs(binary, bins, path):
    rows = [(r["line"], r["sql"]) for r in sources(bins)
            if r["source"] == SOURCE and r["line"] in (207, 226, 234)]
    rows.extend((-i, q) for i, q in enumerate(CONTROLS, 1))
    first = typed(binary, path, [q for _, q in rows], None)
    texts = [(key, q, doc["canonical"]) for (key, q), doc in zip(rows, first, strict=True)]
    require(fingerprint(texts) == PAIRS, ("domain pairs", fingerprint(texts)))
    return texts, first


ROW = """
    SELECT n.nspname, t.typname, pg_get_userbyid(t.typowner), b.typname,
           t.typtypmod, t.typndims, c.collname, t.typnotnull, a.typname, t.typdefault,
           pg_get_expr(t.typdefaultbin,0), cc.conname, cc.convalidated, pg_get_expr(cc.conbin,0),
           cc.conbin::text
    FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace
    JOIN pg_type b ON b.oid=t.typbasetype AND b.typnamespace=11
    JOIN pg_type a ON a.oid=t.typarray AND a.typelem=t.oid AND a.typnamespace=t.typnamespace
    LEFT JOIN pg_collation c ON c.oid=t.typcollation
    LEFT JOIN pg_constraint cc ON cc.contypid=t.oid
    WHERE n.nspname='public' AND t.typtype='d'
"""


def observe(db, query):
    with db.transaction(force_rollback=True):
        db.execute(query)
        row, = db.execute(ROW).fetchall()
        schema, name, owner, base, modifier, dims, collation, nn, array, default, expression, label, valid, sql, tree = row
        require(default == expression, row)
        check = None
        if label is not None:
            # The check transforms VALUE using the base varchar collation
            # even though pg_type records the declared domain collation.
            require(tree.startswith("{SCALARARRAYOPEXPR ") and ":useOr true " in tree, tree)
            operator, function, input_collation = [int(re.search(":" + key + r" (\d+)", tree)[1])
                                                    for key in ("opno", "opfuncid", "inputcollid")]
            check = dict(name=label, expression=sql, validated=valid, operator=operator, function=function,
                         inputCollation=input_collation)
        return dict(name=name, schema=schema, owner=owner, base=base, modifier=modifier, dimensions=dims,
                    array=array, collation=collation, notNull=nn, defaultValue=default, check=check)


def native(db, texts):
    records = []
    for key, source, canonical in texts:
        row = observe(db, source)
        require(row == observe(db, canonical), ("domain rendering", key))
        records.append(dict(line=key if key > 0 else None, control=-key if key < 0 else None,
                            sqlSha256=sha(source), canonicalSha256=sha(canonical), row=row))
    require(not db.execute(ROW).fetchall(), "leaked domain")
    require(fingerprint(records) == NATIVE, ("native observations", fingerprint(records)))
    return records


def boundaries(binary, path):
    checks = [CONTROLS[0].replace("pg_catalog.name", "public.name"),
              CONTROLS[1].replace("AS name", "AS name[]"),
              CONTROLS[1].replace("public.", "pg_catalog."),
              CONTROLS[2].replace("WITH TIME", "WITHOUT TIME"),
              CONTROLS[2].replace("CURRENT_TIMESTAMP", "LOCALTIMESTAMP"),
              CONTROLS[-1].replace("VALUE", "other"),
              CONTROLS[-1].replace("'O''Reilly',", ""),
              CONTROLS[-1].replace("'雪'", "12"),
              CONTROLS[-1].replace('"C"', '"absent"')]
    for schema in (None, EMPTY):
        for doc in typed(binary, path, checks, schema):
            require("initialDomain" not in doc["static"], doc)
    for q, field in [(CONTROLS[0], "typeDefinitionState"), (CONTROLS[2], "domainState")]:
        for context in [{"tables": [], field: {}}, {"tables": [{"name": "t", "schema": "public", "columns": []}]}]:
            item, = typed(binary, path, [q], context)
            require("initialDomain" not in item["static"], item)
            for tier in ("contract", "checked"):
                require("initialDomain" not in assurance(binary, q, tier, path), context)


def replay(binary, bins, path):
    texts, first = pairs(binary, bins, path)
    originals, rendered = [q for _, q, _ in texts], [q for _, _, q in texts]
    second = typed(binary, path, rendered, None)
    compact = typed(binary, path, originals, EMPTY)
    roundtrip = typed(binary, path, rendered, EMPTY)
    with local_cluster(bins) as db:
        records = native(db, texts)
    for (key, sql, canonical), record, a, b, x, y in zip(texts, records, first, second, compact,
                                                          roundtrip, strict=True):
        require(a["ast"] and a["ast"] == b["ast"] == x["ast"] == y["ast"]
                and b["canonical"] == x["canonical"] == y["canonical"] == canonical, key)
        code = "type_definition.catalog" if "typeDefinition" in a["ast"] else "domain.catalog"
        for query, default, explicit in [(sql, a, x), (canonical, b, y)]:
            for schema, entry in [(None, default), (path, explicit)]:
                for tier, status, evidence in [("contract", "valid", "declarative-derivation"),
                                                ("checked", "checked", "checker-acceptance")]:
                    result = assurance(binary, query, tier, schema)
                    require(result["status"] == status and result["evidence"] == evidence
                            and result["externalConditions"] and result["outputColumns"] == []
                            and result["catalogUnchanged"] is False, (key, result))
                    observed = dict(result["initialDomain"])
                    require(observed.pop("priorDiagnostic")["code"] == code and observed == record["row"],
                            (key, observed, record))
                    if schema:
                        require(result["staticContract"]["kind"] == "type-prerequisites", result)
                    if tier == "contract":
                        require(result == entry["static"], key)
    boundaries(binary, path)
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    files = [args.binary, args.local_bin / "postgres", Path(__file__)]
    hashes = [sha256(p.read_bytes()).hexdigest() for p in files]
    with TemporaryDirectory() as tmp:
        records = replay(args.binary, args.local_bin, Path(tmp) / "empty.json")
    require(hashes == [sha256(p.read_bytes()).hexdigest() for p in files], "changed inputs")
    report = dict(binarySha256=hashes[0], postgresSha256=hashes[1], driverSha256=hashes[2],
                  source=SOURCE, serverVersion=160015, pairsSha256=PAIRS, registrationsSha256=NATIVE,
                  inputs=3, controls=len(CONTROLS), records=records)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("Verified 3 PostgreSQL 16.15 domains and 6 controls in both spellings, profiles and assurance levels.")


if __name__ == "__main__":
    main()
