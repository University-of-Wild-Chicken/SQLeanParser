#!/usr/bin/env python3
"""Check PostgreSQL cast and transform comments from conversionState alone."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import check_address_lookup_cli as lookup
from check_assurance_cli import EXE
from check_conversion_cli import snapshot_query
from check_postgresql_grammar_cli import require

base = lookup.base
TYPES = ["int4", "_int4", "shade", "_shade", "missing", "int8", "_int8"]
ADAPTER = "(FROM SQL WITH FUNCTION pg_catalog.varchar_support(internal))"
SETUP = lookup.fixture.CASTS + f"""
    CREATE ROLE shade_owner;
    CREATE ROLE reader;
    CREATE TYPE public.shade AS ENUM ('blue', 'red');
    ALTER TYPE public.shade OWNER TO shade_owner;
    CREATE CAST (int AS public.shade) WITH INOUT;
    CREATE CAST (public.shade AS int) WITH INOUT;
    CREATE TRANSFORM FOR public.shade LANGUAGE witness_1 {ADAPTER};
    COMMENT ON CAST (int AS int) IS 'before';
    COMMENT ON TRANSFORM FOR int LANGUAGE witness_1 IS 'before';"""
DESCRIPTIONS = """SELECT coalesce(json_agg(json_build_object('address',
    json_build_object('catalog',classoid::regclass::text,'oid',objoid::bigint,'subId',objsubid),
    'value',description) ORDER BY classoid,objoid,objsubid),'[]')
    FROM pg_description WHERE classoid IN ('pg_cast'::regclass,'pg_transform'::regclass)"""


def snapshot(db):
    state = snapshot_query(lambda q: base.read(db, q), TYPES, ["castarg"])
    for key, catalog, left, right, first, second in (
        ("casts", "pg_cast", "castsource", "casttarget", "source", "target"),
        ("transforms", "pg_transform", "trftype", "trflang", "type", "language"),
    ):
        ids = {(a, b): oid for a, b, oid in db.execute(f"SELECT {left},{right},oid FROM {catalog}")}
        for row in state[key]:
            row["oid"] = ids[row[first], row[second]]
    return state


def replay(args, db, path, tag, ctx, commands, outcomes, boundary=False):
    before = base.read(db, DESCRIPTIONS)
    originals = base.typed(args.binary, path, commands, ctx)
    forms = [x["canonical"] for x in originals]
    rendered = base.typed(args.binary, path, forms, ctx)
    for i, (q, c, x, y) in enumerate(zip(commands, forms, originals, rendered, strict=True)):
        case = (i, q, tag)
        queries = (None, DESCRIPTIONS, None, None)
        obs = base.observe(db, queries, q)
        row = x["static"]
        require(obs == base.observe(db, queries, c) and row == y["static"] and
                x["ast"] == y["ast"] and c == y["canonical"], ("canonical drift", case))
        status = "unsupported" if args.baseline or boundary else ("valid" if obs[0] == "00000" else "invalid")
        require(row["status"] == status, (case, status, obs[0], row.get("diagnostic")))
        if status == "invalid":
            require(row["refutation"] == "object-address-lookup" and row["externalConditions"], case)
        if status == "valid":
            addr = row["commentAddress"]
            catalog = "pg_cast" if "ON CAST " in q else "pg_transform"
            require(addr["catalog"] == catalog and addr["subId"] == 0 and addr["oid"] > 0, case)
            # Deleting a nonexistent description alone cannot identify the object.
            marker = q.rsplit(" IS ", 1)[0] + " IS 'probe'"
            code, rows = base.observe(db, queries, marker)
            require(code == "00000" and {"address": addr, "value": "probe"} in rows, (case, addr))
        else:
            require("commentAddress" not in row, case)
        lookup.compare(row, obs, case, before)
        if i in {0, len(commands) - 1}:
            for text in (q, c):
                checked = base.checked_report(args.binary, path, text, row)
                lookup.compare(checked, obs, case, before, True)
        outcomes.append((tag, q, c, obs[0], status))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    outcomes = []
    with TemporaryDirectory() as root, base.local_cluster(args.local_bin) as db:
        path = Path(root) / "conversion.json"
        forms = lookup.reviewed(args.binary, path)
        pairs = [q for _, q, _ in forms.values() if q.startswith(("COMMENT ON CAST ", "COMMENT ON TRANSFORM "))]
        extra = [f"COMMENT ON {t} IS {v}" for t in [
            "CAST (int AS public.shade)", "CAST (shade AS integer)", "CAST (int AS bigint)",
            "CAST (missing AS int)", "CAST (integer AS missing)",
            "TRANSFORM FOR public.shade LANGUAGE witness_1", "TRANSFORM FOR int LANGUAGE sql",
            "TRANSFORM FOR missing LANGUAGE sql", "TRANSFORM FOR integer LANGUAGE missing",
        ] for v in ("'updated'", "''", "NULL")]
        for role in ("empty", "superuser", "shade_owner", "reader"):
            with db.transaction(force_rollback=True):
                if role != "empty":
                    db.execute(SETUP)
                if role in ("reader", "shade_owner"):
                    db.execute("SET LOCAL ROLE " + role)
                state = snapshot(db)
                ctx = dict(tables=[], conversionState=state)
                replay(args, db, path, role, ctx, pairs + extra, outcomes)
                if role == "empty":
                    continue
                bare = deepcopy(state)
                for row in bare["casts"] + bare["transforms"]:
                    del row["oid"]
                # Denial only depends on the endpoint ownership and pair existence.
                replay(args, db, path, role + "-no-ids", dict(tables=[], conversionState=bare),
                       pairs, outcomes, role == "superuser")
                if role == "superuser":
                    broken = deepcopy(state)
                    broken["transforms"][1]["oid"] = broken["transforms"][0]["oid"]
                    for name, guard in [
                        ("duplicate", dict(tables=[], conversionState=broken)),
                        ("mixed", dict(ctx, unrelated=True)),
                        ("open", dict(tables=[], conversionState={**state, "closedTypes": []})),
                    ]:
                        replay(args, db, path, name, guard, pairs, outcomes, True)
    counts = Counter(x[-1] for x in outcomes)
    digest = base.digest([x[:-1] for x in outcomes])
    expected = {"unsupported": 298} if args.baseline else {"invalid": 179, "unsupported": 76, "valid": 43}
    require(len(pairs) == 19 and len(outcomes) == 298 and counts == expected and
            digest == "e77a8572a97991f7fb6bf0d0e7483fcbcc32d3cb0dbc176c00861c7c619051ab" and
            Counter(r[-2] for r in outcomes) == {"00000": 119, "42501": 91, "42704": 88},
            (digest, counts))
    print(f"Passed 298 conversion comments on PostgreSQL 16.15 ({counts['valid']} valid, "
          f"{counts['invalid']} invalid, {counts['unsupported']} unsupported).")


if __name__ == "__main__":
    main()
