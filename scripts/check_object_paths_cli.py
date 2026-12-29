#!/usr/bin/env python3
"""Check conditional address resolution with no pair, attachment or LO settings supplied."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

import check_address_lookup_cli as lookup
from check_assurance_cli import EXE
from check_postgresql_grammar_cli import require

base = lookup.base
fixture = lookup.fixture


def attachments(parent):
    for kind in ("POLICY", "RULE", "TRIGGER", "CONSTRAINT"):
        yield f"COMMENT ON {kind} witness_1 ON {parent} IS 'absent'"
    yield f"COMMENT ON CONSTRAINT witness_1 ON DOMAIN {parent} IS NULL"


def endpoints():
    for target in (
        "CAST (missing AS int)", "CAST (int AS missing)", "CAST (int[] AS public.missing)",
        "CAST (missing AS missing.missing)", "CAST (missing.missing AS missing)",
        "CAST (SETOF missing[] AS int)", "CAST (integer AS SETOF missing ARRAY[2])",
        "TRANSFORM FOR missing LANGUAGE sql", "TRANSFORM FOR public.missing LANGUAGE missing",
        "TRANSFORM FOR missing.missing LANGUAGE missing", "TRANSFORM FOR int LANGUAGE missing",
        "TRANSFORM FOR SETOF int ARRAY[2] LANGUAGE missing",
    ):
        yield f"COMMENT ON {target} IS NULL"
        for operation in ("ADD", "DROP"):
            yield f"ALTER EXTENSION witness_1 {operation} {target}"


def objects():
    for text in ("'new text'", "''", "NULL"):
        yield f"COMMENT ON LARGE OBJECT 1 IS {text}"


def replay(args, path, db, label, commands, keys, decisions, remove=()):
    schemas, queries = fixture.catalog(db)
    # The owner projection omits the server switch. Change only that switch
    # between capturing the projection and evaluating the same role.
    if label == "open-access-on":
        db.execute("SET LOCAL ROLE NONE; SET LOCAL lo_compat_privileges = on; SET LOCAL ROLE reader")
    inventory = schemas["catalogObjects"]["inventory"]
    owners = inventory["owners"]
    if remove:
        owners = {**owners, "closedNames": [p for p in owners["closedNames"] if tuple(p) not in remove]}
    views = {"objectOwners": owners, "renameState": {**inventory, "owners": owners}}
    before = schemas["catalogObjects"]["descriptions"]
    for key in keys:
        ctx = {"tables": [], key: views[key]}
        originals = base.typed(args.binary, path, commands, ctx)
        forms = [x["canonical"] for x in originals]
        rendered = base.typed(args.binary, path, forms, ctx)
        for i, (q, c, x, y) in enumerate(zip(commands, forms, originals, rendered, strict=True)):
            row = x["static"]
            case = (i, q, key, label)
            obs = base.observe(db, queries, q)
            require(obs == base.observe(db, queries, c) and row == y["static"] and
                    x["ast"] == y["ast"] and c == y["canonical"], ("rendering or native drift", case))
            status = "unsupported" if args.baseline or label.startswith("open-") else (
                "valid" if obs[0] == "00000" else "invalid")
            require(row["status"] == status, (case, status, obs[0], row.get("diagnostic")))
            if status == "invalid":
                require(row["refutation"] == "object-address-lookup" and row["externalConditions"], case)
            if status != "valid":
                require("commentAddress" not in row and "memberAddress" not in row, case)
            lookup.compare(row, obs, case, before)
            if i in {0, len(commands) - 1}:
                for sql in (q, c):
                    checked = base.checked_report(args.binary, path, sql, row)
                    lookup.compare(checked, obs, case, before, True)
            decisions.append((label, key, q, c, obs[0], status))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    decisions = []
    both = ["objectOwners", "renameState"]
    with TemporaryDirectory() as root, fixture.local(args.local_bin) as db:
        path = Path(root) / "context.json"

        def run(label, commands, keys=both, remove=()):
            replay(args, path, db, label, list(commands), keys, decisions, remove)

        with db.transaction(force_rollback=True):
            db.execute(fixture.EXT)
            run("absent", [q for parent in ("missing", "public.missing", "missing.missing")
                           for q in attachments(parent)], ["objectOwners"])
            run("endpoints", endpoints())
            run("absent-object", objects())
            run("open-parents", attachments("missing"), ["objectOwners"],
                {("pg_class", "missing"), ("pg_type", "missing")})
            run("open-endpoints", ["COMMENT ON CAST (missing AS int) IS NULL",
                                   "COMMENT ON TRANSFORM FOR int LANGUAGE missing IS NULL",
                                   "ALTER EXTENSION witness_1 DROP CAST (int AS missing)",
                                   "COMMENT ON LARGE OBJECT 1 IS NULL"],
                remove={("pg_type", "missing"), ("pg_language", "missing"), ("pg_largeobject", "1")})
            run("open-pairs", ["COMMENT ON CAST (int AS int) IS NULL",
                               "COMMENT ON TRANSFORM FOR int LANGUAGE sql IS NULL"])
        with db.transaction(force_rollback=True):
            db.execute(fixture.SETUP["core"])
            db.execute("COMMENT ON LARGE OBJECT 1 IS 'before'")
            run("owner", objects())
            run("row-type", ["COMMENT ON CONSTRAINT witness_1 ON DOMAIN witness_1 IS NULL",
                             "COMMENT ON CONSTRAINT witness_1 ON DOMAIN public.witness_1 IS 'wrong kind'"],
                ["objectOwners"])
            run("open-members", list(attachments("witness_1"))[:4], ["objectOwners"])
            run("open-populated", ["COMMENT ON CAST (int AS int) IS NULL",
                                   "COMMENT ON TRANSFORM FOR int LANGUAGE witness_1 IS NULL",
                                   "ALTER EXTENSION witness_1 ADD CAST (int AS int)",
                                   "ALTER EXTENSION witness_1 DROP TRANSFORM FOR int LANGUAGE witness_1"])
        for mode in ("off", "on"):
            with db.transaction(force_rollback=True):
                db.execute("SELECT lo_create(1); CREATE ROLE reader")
                db.execute("SET LOCAL ROLE reader")
                run(f"open-access-{mode}", objects())
    counts = Counter(r[-1] for r in decisions)
    digest = base.digest([r[:-1] for r in decisions])
    expected = {"unsupported": 142} if args.baseline else {"valid": 6, "invalid": 95, "unsupported": 41}
    require(len(decisions) == 142 and counts == expected and
            digest == "f3bc70efd1929039ee709b09d3be98a9851b6d390645f53ed6419f9b4a17adee",
            (digest, counts))
    print(f"Passed 142 PostgreSQL 16.15 object paths ({counts['valid']} valid, "
          f"{counts['invalid']} invalid, {counts['unsupported']} unsupported).")


if __name__ == "__main__":
    main()
