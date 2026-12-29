#!/usr/bin/env python3
"""Use relation and type names for CREATE FUNCTION and PROCEDURE signature failures."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

from psycopg import sql

from check_address_production_pairs_cli import checked_report
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_sql_signature_obligations_cli import NOMINAL, PRINTED, creation, digest, nominal_request, pinned
from table_creation_catalog import NAMESPACE_SQL


def pairs(binary, path):
    keys, source = pinned()
    basic = typed(binary, path, source, {"tables": []})
    require(digest([i["canonical"] for i in basic]) == PRINTED, "unexpected SQL renderings")
    forms = []
    for k, q, item in zip(keys, source, basic, strict=True):
        if k in NOMINAL:
            request = nominal_request(k, item["static"])
            contract = request["staticContract"]
            require(request["status"] == "unsupported" and contract["kind"] == "sql-signature", k)
            forms.append((q, item["canonical"], contract["schema"], contract["requiredTypes"][0]))
    require(len(forms) == 67, len(forms))
    return forms


def inventory(db):
    return dict(tables=[], tableNamespace=db.execute(NAMESPACE_SQL).fetchone()[0])


def run(binary, path, db, forms, data, expected):
    names = data["tableNamespace"]
    batches = [typed(binary, path, [r[j] for r in forms], data) for j in (0, 1)]
    counts = Counter()
    for (q, rendered, schema, first), a, b in zip(forms, *batches, strict=True):
        target = schema or names["creationSchema"]
        doc = a["static"]
        require(doc == b["static"] and a["ast"] == b["ast"], (q, doc, b))
        want = expected if target in names["namespaces"] else None
        for form in (q, rendered):
            checked_report(binary, path, form, doc)
            if want:
                creation(db, form, want)
        if want:
            why = {"permission": "CREATE"} if want == "42501" else {"missingType": first}
            require(doc["status"] == "invalid" and doc["stage"] == "sql-creation" and
                    doc["diagnostic"]["code"] == "postgresql." + want and
                    doc["signatureRefusal"] == dict(schema=target, **why), (q, doc))
        else:
            require(doc["status"] == "unsupported" and "signatureRefusal" not in doc, (q, doc))
        counts[want] += 1
    return counts


def exercise(db, path, binary):
    forms = pairs(binary, path)
    before = inventory(db)
    counts = run(binary, path, db, forms, before, "42704")
    require(counts == {"42704": 64, None: 3}, counts)
    db.execute("CREATE SCHEMA s; CREATE SCHEMA alter1; SET LOCAL search_path=public,s,alter1")
    wide = inventory(db)
    counts.update(run(binary, path, db, forms, dict(wide, rawModeVariables=[]), "42704"))
    with db.transaction(force_rollback=True):
        db.execute("CREATE ROLE signature_reader; GRANT USAGE ON SCHEMA s,alter1 TO signature_reader")
        db.execute("REVOKE CREATE ON SCHEMA public FROM PUBLIC; SET LOCAL ROLE signature_reader")
        counts.update(run(binary, path, db, forms, inventory(db), "42501"))
    # Install the first named type. No OID or validator can be inferred
    # from its name and a later missing type must not be chosen instead.
    for ns, name in sorted({(first["schema"] or "public", first["name"]) for _, _, _, first in forms}):
        db.execute(sql.SQL("CREATE DOMAIN {}.{} AS integer").format(sql.Identifier(ns), sql.Identifier(name)))
    present = inventory(db)
    require(run(binary, path, db, forms, present, None) == {None: 67}, "expected open OID lookups")
    q = forms[0][0]
    for bad in [dict(wide, rawModeVariables=["x"]), dict(wide, extra=True), deepcopy(wide)]:
        if bad == wide:
            bad["tableNamespace"]["searchPath"].append("public")
        item, = typed(binary, path, [q], bad)
        require("signatureRefusal" not in item["static"], item["static"])
    require(counts == {"42704": 131, "42501": 67, None: 3}, counts)
    print("SQL signature decisions across three namespace inventories", counts, "and 67 present-type controls")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp, db.transaction(force_rollback=True):
        require(db.execute("SHOW server_version_num").fetchone()[0] == "160015", "expected PostgreSQL 16.15")
        exercise(db, Path(tmp) / "schema.json", args.binary)


if __name__ == "__main__":
    main()
