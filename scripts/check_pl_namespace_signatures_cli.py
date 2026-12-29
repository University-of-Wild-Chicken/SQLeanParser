#!/usr/bin/env python3
"""Check PL/pgSQL creation refusals while preserving separate body judgments."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from check_plpgsql_source_bodies import complete_definitions
from check_sql_namespace_signatures_cli import EXE, creation, digest, inventory, local_cluster, require, typed
from check_sql_polymorphic_families_cli import assurance

SITES = {
    "test_custom_types.sql": [26], "aggregates.sql": [1010, 1032, 1043],
    "case.sql": [233], "copy2.sql": [384], "domain.sql": [564, 572, 580],
    "enum.sql": [238], "expressions.sql": [155, 165, 228, 265], "plpgsql.sql": [4752],
}
PIN = "c9d9af48bc5bd389b6f0112f61731257e6e57963dd18f778371fef468c8cbff0"


def inputs(binary, path):
    source = [q for (file, _, line, q), *_ in complete_definitions([])[2]
              if line in SITES.get(Path(file).name, [])]
    items = typed(binary, path, source, {"tables": []})
    forms = [source, [row["canonical"] for row in items]]
    require(len(items) == 15 and digest(forms) == PIN, "changed PL/pgSQL signature corpus")
    return forms


def run(binary, db, path, forms, state):
    data = inventory(db)
    a, b = [typed(binary, path, batch, data) for batch in forms]
    for x, y, q, rendered in zip(a, b, *forms, strict=True):
        doc = x["static"]
        require(doc == y["static"] and x["ast"] == y["ast"], q)
        require(doc["stage"] == "plpgsql-creation" and doc["status"] == "invalid" and
                doc["diagnostic"]["code"] == "postgresql." + state, (q, doc))
        first = x["ast"]["routine"]["definition"]["arguments"][0]
        name = first["type"]["name"]["named"]["identifier"]
        detail = doc["signatureRefusal"]
        if state == "42704":
            require(detail["missingType"]["name"] == name and detail["missingType"]["position"] == 1, detail)
        else:
            require(detail == dict(schema="public", permission="CREATE"), detail)
        for text in [q, rendered]:
            creation(db, text, state)
            for tier, refused in (("contract", "invalid"), ("checked", "rejected")):
                body = assurance(binary, text, tier, path)
                require("creationAssurance" in body, (q,tier,body,doc))
                created = body.pop("creationAssurance")
                require(created["status"] == refused and created["signatureRefusal"] == detail and
                        created["diagnostic"] == doc["diagnostic"], created)
                require(body["stage"] == "plpgsql-body" and body["status"] == "unsupported", body)
                if tier == "contract":
                    require(doc == dict(created, bodyAssurance=body), (doc, created, body))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp, db.transaction(force_rollback=True):
        require(db.execute("SHOW server_version_num").fetchone()[0] == "160015", "expected PostgreSQL 16.15")
        path = Path(tmp) / "context.json"
        forms = inputs(args.binary, path)
        run(args.binary, db, path, forms, "42704")
        db.execute("CREATE ROLE pl_signature_reader; REVOKE CREATE ON SCHEMA public FROM PUBLIC")
        db.execute("SET LOCAL ROLE pl_signature_reader")
        run(args.binary, db, path, forms, "42501")
    print("Verified PL/pgSQL creation and body separation for 15 signature pairs under two inventories")


if __name__ == "__main__":
    main()
