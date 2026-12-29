#!/usr/bin/env python3
"""Replay address dependencies without giving the checker the ACL or description tables."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import check_address_lookup_cli as lookup
from check_assurance_cli import EXE
from check_postgresql_grammar_cli import require

fixture = lookup.fixture
base = lookup.base
ATTACHED = {"core": [279, 281, 3024, 3027, 3028, 3030], "qualified": [3023, 3029], "domain": [280, 3025, 3026]}
CASES = {
    "absent": [288, *range(3053, 3064)],
    "core": [154, 156, 158, 159, 161, 162, 284, 288, 2172, 2173, *range(2175, 2179),
             *range(2182, 2192), 2199, 2200, 2212, 2213, *range(2216, 2221), 2948, 2949,
             2950, 2951, 2954, *range(3039, 3045), *range(3053, 3064)],
    "qualified": [2204, 2206],
    "procedures": [160, 2208, 2209],
    "domain": [153],
    "empty_ext": [163, *range(2222, 2227)],
    "builtin_alias": [155, 2193],
    "alias_member": [2192, 2221],
    "member": [2181, 2198, 2203, 2205, 2211, 2215],
    "procedure_member": [2207],
    "aggregate_member": [2180],
}


def dependencies(state):
    links = []
    for row in state["membership"]:
        link = dict(address=row["address"], extension=row["extension"])
        if link["address"]["oid"] < 16384:
            link["emptyPrivileges"] = not row["acl"] and not row["initialAcl"]
        links.append(link)
    return dict(links=links, **{k: state[k] for k in ("casts", "transforms", "closedCasts", "closedTransforms")})


def compare(doc, result, state, case, checked=False):
    if doc["status"] == "unsupported" or result[0] != "00000" or case[1].startswith("COMMENT"):
        require("membershipChange" not in doc and "memberAddress" not in doc, case)
        lookup.compare(doc, result, case, state["descriptions"], checked)
        return
    require(doc["status"] == ("checked" if checked else "valid") and doc["outputColumns"] == []
            and doc["externalConditions"] and "outputMembership" not in doc and "catalogUnchanged" not in doc,
            (case, doc))
    address, edit = doc["memberAddress"], doc["membershipChange"]
    add = " ADD " in case[1]
    ext, = [o["oid"] for o in state["inventory"]["owners"]["objects"]
            if o["catalog"] == "pg_extension" and o["name"] == "witness_1"]
    require(edit == dict(extension=ext if add else None, initialPrivileges="copyCurrentAcl" if add else "clear"),
            (edit, case))
    expected = deepcopy(state["membership"])
    entry, = [m for m in expected if m["address"] == address]
    require(entry["extension"] == (None if add else ext), (case, entry))
    entry.update(extension=edit["extension"],
                 initialAcl=entry["acl"] if edit["initialPrivileges"] == "copyCurrentAcl" else [])
    require(result[1] == expected, ("native dependency or initial ACL differs", case, entry))


def paired(args, path, ctx, commands):
    originals = base.typed(args.binary, path, commands, ctx)
    canonical = base.typed(args.binary, path, [x["canonical"] for x in originals], ctx)
    for q, x, y in zip(commands, originals, canonical, strict=True):
        require(x["ast"] == y["ast"] and x["canonical"] == y["canonical"]
                and x["static"] == y["static"], ("unstable rendering", q))
        yield q, x["canonical"], x["static"]


def replay(args, path, db, name, commands, outcomes, *, one_link=False, attachments=False):
    schemas, queries = fixture.catalog(db)
    state = schemas["catalogObjects"]
    facts = dependencies(state)
    if one_link:
        # The ACL on the procedure can change between ADD and DROP.
        oid, = db.execute("SELECT 'public.witness_1()'::regprocedure::oid").fetchone()
        facts = {"links": [m for m in facts["links"] if m["address"] == dict(catalog="pg_proc", oid=oid, subId=0)]}
        require(len(facts["links"]) == 1, name)
    views = [("objectOwners", schemas["objectOwners"])]
    if attachments:
        facts = dict(links=[], members=state["inventory"]["members"])
    else:
        views.append(("renameState", state["inventory"]))
    for key, inv in views:
        ctx = {"tables": [], key: inv, "objectDependencies": facts}
        for i, (q, c, doc) in enumerate(paired(args, path, ctx, commands)):
            case = (i, q, name, key)
            result = base.observe(db, queries, q)
            require(result == base.observe(db, queries, c), ("native rendering", case))
            status = "unsupported" if args.baseline else ("valid" if result[0] == "00000" else "invalid")
            require(doc["status"] == status, (case, result[0], doc.get("diagnostic"), doc["status"]))
            if status == "invalid":
                require(doc["externalConditions"] and doc["refutation"] == "object-address-lookup", case)
            compare(doc, result, state, case)
            if i in {0, len(commands) - 1}:
                for text in (q, c):
                    checked = base.checked_report(args.binary, path, text, doc)
                    compare(checked, result, state, case, True)
            outcomes.append((name, key, q, c, result[0], status))


def controls(args, path, db):
    schemas, _ = fixture.catalog(db)
    state = schemas["catalogObjects"]
    facts = dependencies(state)
    function = "ALTER EXTENSION witness_1 ADD FUNCTION witness_1()"
    ctx = {"tables": [], "objectOwners": schemas["objectOwners"], "objectDependencies": facts}
    duplicate = deepcopy(facts)
    duplicate["links"].append(duplicate["links"][0])
    invalid = deepcopy(facts)
    invalid["links"][0]["extension"] = 4294967295
    omitted = deepcopy(facts)
    for row in omitted["links"]:
        del row["extension"]
    trigger = "COMMENT ON TRIGGER witness_1 ON witness_1 IS NULL"
    for commands, edit in [
        ([trigger], {}),
        ([trigger], dict(objectDependencies=dict(links=[], members=state["inventory"]["members"] * 2))),
        ([function], dict(objectDependencies={"links": []})),
        ([function], dict(objectDependencies=duplicate)),
        ([function], dict(objectDependencies=invalid)),
        ([function], dict(objectDependencies=omitted)),
        ([function], dict(renameState=state["inventory"])),
        ([function], dict(rawModeVariables=["unrelated"])),
        (["COMMENT ON CAST (integer AS integer) IS NULL",
          "COMMENT ON TRANSFORM FOR int LANGUAGE witness_1 IS NULL",
          "ALTER EXTENSION witness_1 ADD CAST (integer AS integer)"], dict(objectDependencies={"links": facts["links"]})),
    ]:
        for q, _, doc in paired(args, path, {**ctx, **edit}, commands):
            require(doc["status"] == "unsupported" and "membershipChange" not in doc and "commentAddress" not in doc,
                    ("incomplete facts", q, doc))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    require(base.digest(fixture.SETUP) == fixture.FIXTURES, "fixture drift")
    outcomes = []
    with TemporaryDirectory() as root, fixture.local(args.local_bin) as db:
        path = Path(root) / "catalog.json"
        forms = lookup.reviewed(args.binary, path)
        selected = fixture.selections(forms)
        for name, ids in CASES.items():
            require(set(ids) <= set(selected[name]), name)
            commands = [forms[i][1] for i in ids]
            reverse = [q.replace(" ADD ", " DROP ") if " ADD " in q else q.replace(" DROP ", " ADD ")
                       for q in commands if q.startswith("ALTER EXTENSION")]
            with db.transaction(force_rollback=True):
                if fixture.SETUP[name]:
                    db.execute(fixture.SETUP[name])
                replay(args, path, db, name, commands + reverse, outcomes)
                if name in ATTACHED:
                    parents = [forms[i][1] for i in ATTACHED[name]]
                    missing = [q.replace("witness_1", "missing", 1) for q in parents]
                    replay(args, path, db, name + "-members", parents + missing, outcomes, attachments=True)
                if name == "core":
                    controls(args, path, db)
                    db.execute("CREATE ROLE reader; SET LOCAL ROLE reader")
                    precedence = []
                    replay(args, path, db, "permission", [
                        "ALTER EXTENSION witness_1 ADD FUNCTION missing()",
                        "ALTER EXTENSION missing ADD CAST (missing AS int)",
                        "ALTER EXTENSION witness_1 DROP TRANSFORM FOR missing LANGUAGE missing",
                    ], precedence)
                    require([r[-2] for r in precedence] == ["42501", "42704", "42501"] * 2, precedence)
        with db.transaction(force_rollback=True):
            db.execute(fixture.SETUP["core"])
            db.execute("REVOKE EXECUTE ON FUNCTION witness_1() FROM PUBLIC")
            add = "ALTER EXTENSION witness_1 ADD FUNCTION witness_1()"
            drop = "ALTER EXTENSION witness_1 DROP FUNCTION witness_1()"
            replay(args, path, db, "acl-before", [add, drop], outcomes, one_link=True)
            db.execute(add)
            db.execute("GRANT EXECUTE ON FUNCTION witness_1() TO PUBLIC")
            replay(args, path, db, "acl-after", [add, drop], outcomes, one_link=True)
    codes = Counter(x[-2] for x in outcomes)
    verdicts = Counter(x[-1] for x in outcomes)
    digest = base.digest([x[:-1] for x in outcomes])
    expected = {"unsupported": 332} if args.baseline else {"valid": 173, "invalid": 159}
    require(len(outcomes) == 332 and len({r[:3] for r in outcomes}) == 332 and
            digest == "cba560f6c3b433cbfa40945839a1cd51800074dc6a34516491fa7d03cfdff4bb" and
            codes == {"42704": 35, "00000": 173, "55000": 124} and verdicts == expected,
            (len(outcomes), digest, codes, verdicts))
    print("Dependency facts", len(outcomes), dict(sorted(codes.items())), digest)


if __name__ == "__main__":
    main()
