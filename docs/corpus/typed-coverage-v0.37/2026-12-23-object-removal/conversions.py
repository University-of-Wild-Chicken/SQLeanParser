#!/usr/bin/env python3
"""Compare the deferred DROP CAST and TRANSFORM inputs against an isolated catalog."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from lookup import digest, local_cluster, native, population, require, sha, typed
from check_conversion_cli import snapshot_query

PAIRS = "b5544c5ddf7edc91561817c2ee3b8a9e6b0fe66778699090dcdf419edaaba0db"


def inputs(args, path):
    rows = population(args.vendored_report)
    require(json.loads(args.vendored_report.read_bytes())["sha256"]["binary"] == digest(args.binary),
            "wrong replay binary")
    selected = [r for r in rows.values() if r["nativeNodeOrState"] == "DropStmt"
                and re.match(r"DROP\s+(?:CAST|TRANSFORM)\b", r["canonical"])]
    answers = typed(args.binary, path, [r["sql"] for r in selected], {"tables": []})
    pairs = []
    for row, item in zip(selected, answers, strict=True):
        require(row["canonical"] == item["canonical"], "unexpected rendering")
        doc = item["static"]
        if doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "conversion.catalog":
            pairs.append((row["sql"], row["canonical"]))
    pairs.sort()
    require(len(pairs) == 16 and sha(json.dumps(pairs, separators=(",", ":"))) == PAIRS,
            "unreviewed DROP CAST or DROP TRANSFORM statements")
    return pairs


def snapshot(db, pairs):
    keys = {"int4", "text"}
    for _, spelling in pairs:
        keys.update(re.findall(r'"([a-z0-9_]+)"', spelling))
    inventory = snapshot_query(lambda sql: db.execute(sql).fetchone()[0], sorted(keys), ["int4in"])
    require(inventory["searchPath"] == ["pg_catalog", "public"] and
            not db.execute("""SELECT EXISTS (
                SELECT FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace
                WHERE n.nspname='no_such_schema')""").fetchone()[0],
            "wrong namespace assumptions")
    inventory["identityScope"] = dict(database="postgres", anchors=[])
    return inventory


def audit(args, path, db, pairs):
    inventory = snapshot(db, pairs)
    env = dict(tables=[], conversionState=inventory)
    source, rendered = zip(*pairs)
    left = typed(args.binary, path, source, env)
    right = typed(args.binary, path, rendered, env)
    results = []
    for (q, spelling), a, b in zip(pairs, left, right, strict=True):
        require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"] == spelling and
                a["static"] == b["static"], ("rendering", q))
        state = native(db, q)
        require(state == native(db, spelling), ("native rendering", q))
        doc = a["static"]
        status = doc["status"]
        code = doc.get("diagnostic", {}).get("code")
        if status == "valid":
            require(state == "00000" and doc["catalogUnchanged"] and "outputConversionState" in doc, (q, doc, state))
        elif status == "invalid":
            require(state != "00000" and code == "postgresql." + state, (q, doc, state))
        else:
            require(status == "unsupported", (q, doc))
        results.append(dict(sql=q, canonical=spelling, status=status, diagnostic=code, sqlstate=state))
    require(snapshot(db, pairs) == inventory, "conversion inventory changed")
    counts = Counter(r["status"] for r in results)
    states = Counter(r["sqlstate"] for r in results)
    actor = db.execute("SELECT current_user").fetchone()[0]
    print(actor, counts, states)
    return dict(actor=actor, counts=counts, native=states, records=results)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, required=True)
    p.add_argument("--vendored-report", type=Path, required=True)
    p.add_argument("--report-json", type=Path, required=True)
    p.add_argument("--local-bin", type=Path, required=True)
    args = p.parse_args()
    before = digest(args.binary)
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "input.json"
        pairs = inputs(args, path)
        with local_cluster(args.local_bin) as db:
            db.execute("CREATE ROLE lookup_user")
            db.execute("GRANT USAGE ON SCHEMA public TO lookup_user")
            admin = audit(args, path, db, pairs)
            db.execute("SET ROLE lookup_user")
            ordinary = audit(args, path, db, pairs)
            db.execute("RESET ROLE")
            db.execute("CREATE SCHEMA no_such_schema")
            db.execute("SET ROLE lookup_user")
            denied = audit(args, path, db, pairs)
            db.execute("RESET ROLE")
            db.execute("GRANT USAGE ON SCHEMA no_such_schema TO lookup_user")
            db.execute("SET ROLE lookup_user")
            accessible = audit(args, path, db, pairs)
    require(before == digest(args.binary), "binary changed")
    require(admin["records"] == ordinary["records"] and
            ordinary["counts"] == {"valid": 6, "invalid": 8, "unsupported": 2} and
            accessible["counts"] == {"valid": 8, "invalid": 8}, "changed conversion results")
    for a, b, c in zip(ordinary["records"], denied["records"], accessible["records"], strict=True):
        if "no_such_schema" in a["sql"]:
            require(a["status"] == b["status"] == "unsupported" and c["status"] == "valid"
                    and (a["sqlstate"], b["sqlstate"], c["sqlstate"]) == ("00000", "42501", "00000"),
                    ("schema access", a, b, c))
        else:
            require(a == b == c, ("unrelated name", a, b, c))
    result = dict(parserSha256=before, postgres=160015, pairSha256=PAIRS, bootstrap=admin, ordinary=ordinary,
                  denied=denied, accessible=accessible)
    args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    main()
