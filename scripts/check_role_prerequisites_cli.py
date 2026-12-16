#!/usr/bin/env python3
"""Role prerequisites on the 486 reviewed adjacent-production role pairs.

Only replay the pinned role-only subset, in a disposable private cluster
with rollback per command. Never execute the two literal password pairs.
"""
import argparse
from collections import Counter
import copy
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES
from check_initial_roles_cli import INITIAL, PROFILE, check_initial, comparable, fingerprint, inventory
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import EMPTY, probes
from check_typed_raw_modes_cli import typed

# Index in the default adjacent-production generator. These IDs were all
# unsupported with an explicit empty snapshot on parser a5c058c6.
IDS = (27, 40, 41, 101, 108, 126, *range(249, 253), *range(356, 361),
       *range(490, 495), *range(496, 499), *range(500, 503), *range(517, 546),
       *range(547, 552), *range(3266, 3282), 3319, 3320, *range(3325, 3330),
       *range(3344, 3347), 16191, *range(16194, 16204), *range(16913, 17251),
       *range(17252, 17303))
REVIEWED = "2711315e9b3bc8bf85e3618c743593f83e033eab28cabc1e52e97b92b9679add"
FULL_PRIOR = "00fa8b7903910c7d4eb20ac49851c925fc7700b67beb052659ca007c9f36be6d"
PARSE_ONLY = {492, 494}
PENDING = {"profile": PROFILE, "status": "unsupported", "assurance": "declarative", "evidence": "none",
           "diagnostic": {"code": "role.catalog",
                          "message": "The role and privilege snapshot must include the current and target role"}}


def batch(binary, path, texts):
    out = []
    for offset in range(0, len(texts), 48):
        part = texts[offset:offset+48]
        require(all(";" not in q.removesuffix(";") for q in part), "unexpected script")
        sql = ";\n".join(q.removesuffix(";") for q in part)
        doc = typed(binary, "default", sql, "--schema", path)
        require(doc["status"] == "typed" and doc["contextMode"] == "shared-snapshot"
                and len(doc["statements"]) == len(part), ("role script", offset))
        out.extend(doc["statements"])
    return out


def paired(binary, path, snapshot, sources):
    path.write_text(json.dumps(snapshot))
    left = batch(binary, path, sources)
    forms = [item["canonical"] for item in left]
    right = batch(binary, path, forms)
    for i, (a, b) in enumerate(zip(left, right, strict=True)):
        require(a["canonical"] == b["canonical"] and a["ast"] == b["ast"]
                and a["static"] == b["static"], ("role roundtrip", i))
    return forms, [a["static"] for a in left]


def reviewed(binary, path):
    rows = probes()
    require(len(IDS) == len(set(IDS)) == 486 and all(rows[i]["mode"] == "default" for i in IDS),
            "role cohort changed")
    sources = [rows[i]["sql"] for i in IDS]
    forms, reports = paired(binary, path, EMPTY, sources)
    pairs = list(zip(IDS, sources, forms, strict=True))
    digest = hashlib.sha256(json.dumps(pairs, separators=(",", ":")).encode()).hexdigest()
    require(digest == REVIEWED, ("unreviewed role pairs", digest))
    for i, source, form in pairs:
        for text in (source, form):
            require(re.match(r"^(?:(?:ALTER|CREATE|DROP) (?:ROLE|USER|GROUP) |(?:GRANT|REVOKE) )", text)
                    and not re.search(r"[;\\$]", text.removesuffix(";"))
                    and bool(re.search(r"PASSWORD\s+'", text)) == (i in PARSE_ONLY),
                    ("outside approved role subset", i))
    return pairs, reports


def native(conn, text, parse_only=False, ordinary=False):
    import psycopg
    with conn.transaction(force_rollback=True):
        if parse_only:
            result = conn.pgconn.prepare(b"", text.encode())
            require(result.status == psycopg.pq.ExecStatus.COMMAND_OK, "literal option Parse failed")
            return "parse-only", None
        if ordinary:
            conn.execute("SET LOCAL ROLE probe_ordinary")
        try:
            conn.execute(text, prepare=True)
        except psycopg.Error as exc:
            return exc.sqlstate, None
        return "00000", None if ordinary else fingerprint(inventory(conn))


def observe(conn, pairs, ordinary):
    answers = []
    with conn.transaction(force_rollback=True):
        if ordinary:
            conn.execute("CREATE ROLE probe_ordinary NOLOGIN")
        for i, source, form in pairs:
            a = native(conn, source, i in PARSE_ONLY, ordinary)
            b = native(conn, form, i in PARSE_ONLY, ordinary)
            require(a == b, ("role native roundtrip", i, ordinary))
            answers.append(a)
    check_initial(conn)
    return answers


def status(answer):
    require(answer["assurance"] == "declarative" and answer["profile"] == PROFILE, "role profile")
    if answer["status"] == "valid":
        require(answer["evidence"] == "declarative-derivation" and answer["outputColumns"] == []
                and answer["outputCollations"] == [] and "staticContract" not in answer, "role projection")
        return "00000"
    if answer["status"] == "unsupported":
        require({k: v for k, v in answer.items() if k != "staticContract"} == PENDING,
                "changed unresolved role metadata")
        contract = answer["staticContract"]
        require(contract["kind"] == "role-resolution" and contract["stage"] == "role-catalog"
                and contract["conditions"] and contract["obligations"]
                and all(row["field"] and row["type"] for row in contract["obligations"])
                and "value_1" not in json.dumps(contract), "role prerequisite shape")
        return "pending"
    require(answer["status"] == "invalid" and answer["evidence"] == "none"
            and "outputCatalog" not in answer and "staticContract" not in answer, "role refusal")
    code = answer["diagnostic"]["code"]
    # The existing full role transition proof names cycle errors directly.
    return "0LP01" if code == "membership.cycle" else code.removeprefix("postgresql.")


def test(fact, snapshot):
    """Read a published predicate using only the fields the caller supplied."""
    schema = snapshot.get("schemaState")
    if not schema:
        return None
    role = fact["role"]
    if role["kind"] == "named":
        name = role["name"]
    elif role["kind"] in ("current-role", "current-user"):
        name = schema["currentUser"]
    elif role["kind"] == "session-user":
        name = schema["sessionUser"]
    else:
        raise AssertionError(role)
    predicate = fact["predicate"]
    if predicate == "contains":
        require(fact["field"] == "schemaState.roles", fact)
        return name in schema["roles"]
    if predicate == "is-current-user":
        require(fact["field"] == "schemaState.currentUser", fact)
        return name == schema["currentUser"]
    require(fact["field"] == "roleCatalog.entries" and
            predicate in ("superuser", "superuser-or-createrole"), fact)
    entry = next((r for r in snapshot.get("roleCatalog", {}).get("entries", []) if r["name"] == name), None)
    if entry is None:
        return None
    return "SUPERUSER" in entry["flags"] or (predicate == "superuser-or-createrole" and "CREATEROLE" in entry["flags"])


def specialize(tree, snapshot):
    while "test" in tree:
        branch = test(tree["test"], snapshot)
        if branch is None:
            break
        tree = tree["whenTrue" if branch else "whenFalse"]
    return tree


def resolution(answer):
    state = status(answer)
    if state == "pending":
        return answer["staticContract"]["resolution"]
    if state == "00000":
        return {"result": "unchanged"}
    return {"result": "reject", "sqlstate": state}


def cohort(conn, binary, path):
    pairs, empty = reviewed(binary, path)
    snapshot = inventory(conn)
    names = {"tables": [], "schemaState": snapshot["schemaState"]}
    sources = [sql for _, sql, _ in pairs]
    forms = [form for _, _, form in pairs]
    a, named = paired(binary, path, names, sources)
    b, complete = paired(binary, path, snapshot, sources)
    require(a == b == forms and fingerprint(list(zip(IDS, complete))) == FULL_PRIOR,
            "full role decisions or successors changed")
    stock = observe(conn, pairs, False)
    ordinary = observe(conn, pairs, True)
    require(Counter(map(status, empty)) == {"00000": 6, "0LP01": 4, "42601": 1, "pending": 475},
            "tables-only role coverage")
    require(Counter(map(status, named)) == {"00000": 8, "0LP01": 4, "42601": 1, "42704": 421, "pending": 52},
            "role-name coverage")
    delegated = 0
    for i, early, mid, late, (pg, after), (plain, _) in zip(IDS, empty, named, complete, stock, ordinary, strict=True):
        require(specialize(resolution(early), names) == resolution(mid), ("name specialization", i))
        final = specialize(resolution(early), snapshot)
        require(final == specialize(resolution(mid), snapshot), ("full specialization", i))
        if final.get("result") == "role-check":
            require(final["inputs"] and final["operation"], ("missing transition requirements", i))
            delegated += 1
        else:
            require(final == resolution(late), ("terminal specialization", i))
        for row, env in ((early, EMPTY), (mid, names)):
            if status(row) == "pending":
                continue
            require(status(row) == pg and (row is mid or pg == plain), ("partial role decision", i, pg, plain))
            if pg == "00000":
                require(row["outputCatalog"] == env and row["catalogUnchanged"] is True and after == INITIAL,
                        ("role no-op", i))
        if i in PARSE_ONLY:
            require(pg == "parse-only" and status(late) == "00000", ("literal role option", i))
        else:
            require(status(late) == pg, ("full role decision", i, pg))
            if pg == "00000":
                require(after == fingerprint(comparable(late["outputCatalog"]))
                        and late["catalogUnchanged"] is (after == INITIAL), ("role successor", i))
    require(delegated == 34, ("delegated role transitions", delegated))
    return snapshot


# Command, tables-only, names-only, bootstrap, ordinary. No transition in
# these controls can create a credential or alter role membership.
EXTRA = [
    ("ALTER GROUP pg_missing ADD USER CURRENT_ROLE", "42939", "42939", "42939", "42939"),
    ("ALTER GROUP pg_monitor ADD USER CURRENT_ROLE", "42939", "42939", "42939", "42939"),
    ("ALTER GROUP pg_missing DROP USER absent", "42939", "42939", "42939", "42939"),
    ("ALTER GROUP PUBLIC ADD USER CURRENT_ROLE", "42704", "42704", "42704", "42704"),
    ("ALTER GROUP absent ADD USER CURRENT_ROLE", "pending", "42704", "42704", "42704"),
    ("CREATE ROLE probe_missing LOGIN NOLOGIN", "42601", "42601", "42601", "42601"),
    ("CREATE ROLE pg_missing LOGIN NOLOGIN", "42601", "42601", "42601", "42601"),
    ("CREATE GROUP probe_missing CONNECTION LIMIT -2", "22023", "22023", "22023", "22023"),
    ("CREATE ROLE probe_missing CONNECTION LIMIT -2 LOGIN NOLOGIN", "42601", "42601", "42601", "42601"),
    ("CREATE ROLE probe_missing CONNECTION LIMIT -2 VALID UNTIL 'bad_1'", "22023", "22023", "22023", "22023"),
    ("CREATE ROLE probe_missing ADMIN CURRENT_ROLE ADMIN CURRENT_ROLE", "42601", "42601", "42601", "42601"),
    ("ALTER ROLE absent VALID UNTIL 'bad_1' VALID UNTIL 'bad_2'", "42601", "42601", "42601", "42601"),
    ("ALTER ROLE absent CONNECTION LIMIT -2 CONNECTION LIMIT 1", "42601", "42601", "42601", "42601"),
    ("ALTER ROLE absent CONNECTION LIMIT -2 VALID UNTIL 'bad_1'", "22023", "22023", "22023", "22023"),
    ("ALTER ROLE absent VALID UNTIL 'bad_1' LOGIN", "pending", "42704", "42704", "42704"),
    ("ALTER ROLE CURRENT_USER WITH", "00000", "00000", "00000", "00000"),
    ("ALTER ROLE PUBLIC", "42704", "42704", "42704", "42704"),
    ("ALTER ROLE PUBLIC INHERIT INHERIT", "42601", "42601", "42601", "42601"),
    ("ALTER ROLE pg_missing INHERIT INHERIT", "42939", "42939", "42939", "42939"),
    ("ALTER ROLE pg_missing CONNECTION LIMIT -2", "42939", "42939", "42939", "42939"),
    ("ALTER ROLE pg_missing IN DATABASE absent SET NAMES", "42939", "42939", "42939", "42939"),
    ("ALTER ROLE absent SET NAMES", "pending", "42704", "42704", "42704"),
    ("ALTER ROLE absent INHERIT INHERIT", "42601", "42601", "42601", "42601"),
    ("ALTER ROLE absent CONNECTION LIMIT -2", "22023", "22023", "22023", "22023"),
    ("ALTER ROLE absent VALID UNTIL 'bad_1'", "pending", "42704", "42704", "42704"),
    ("GRANT SELECT(x) TO PUBLIC", "42704", "42704", "42704", "42704"),
    ("GRANT SELECT(x) TO absent", "pending", "42704", "42704", "42704"),
    ("GRANT SELECT(x) TO CURRENT_ROLE GRANTED BY absent", "pending", "42704", "42704", "42704"),
    ("GRANT SELECT(x) TO CURRENT_USER", "0LP01", "0LP01", "0LP01", "0LP01"),
    ("DROP ROLE CURRENT_USER", "pending", "pending", "22023", "42501"),
    ("ALTER ROLE SESSION_USER", "pending", "00000", "00000", "42501"),
]
ACTOR = [
    ("ALTER ROLE CURRENT_ROLE", "00000"),
    ("ALTER ROLE probe_second", "00000"),
    ("ALTER ROLE probe_critical", "42501"),
    ("ALTER ROLE SESSION_USER", "42501"),
    ("ALTER ROLE pg_monitor", "42939"),
]
EXTRA_PAIRS = "efe84405bdc587f4191c6f325129882de06f6200e0e4f01dc24e286ec2cfd7b5"
GUARD_PRIOR = "0fee1b1787e836b7a64d5738739dff6d9dd8e2ade0bc09a9bf9cbce8266a7c6a"


def guards(snapshot):
    """Neither partial facts nor unrelated settings may repair a broken catalog."""
    names = {"tables": [], "schemaState": snapshot["schemaState"]}
    roles = snapshot["roleCatalog"]
    absent = copy.deepcopy(names)
    absent["schemaState"]["currentUser"] = "missing"
    duplicate = copy.deepcopy(names)
    duplicate["schemaState"]["roles"].append(duplicate["schemaState"]["currentUser"])
    inconsistent = copy.deepcopy(snapshot)
    inconsistent["roleCatalog"]["entries"].append(inconsistent["roleCatalog"]["entries"][0])
    incomplete = copy.deepcopy(snapshot)
    incomplete["roleCatalog"].pop("memberships")
    incomplete["roleCatalog"]["entries"] = []
    broken_graph = copy.deepcopy(snapshot)
    broken_graph["roleCatalog"]["memberships"]["databaseOwner"] = "missing"
    return [absent, duplicate, inconsistent, incomplete, broken_graph,
            {"tables": [], "roleCatalog": roles}, {**names, "roleCatalog": {"entries": []}},
            {**names, "application": 7}, {**names, "rawModeVariables": ["unbound"]}]


def guard_receipt(binary, path, snapshot):
    rows = []
    for env in guards(snapshot):
        _, answers = paired(binary, path, env, ["ALTER ROLE CURRENT_ROLE", "ALTER ROLE absent"])
        require(all(row["status"] in ("invalid", "unsupported") and "staticContract" not in row
                    and "outputCatalog" not in row for row in answers), "malformed snapshot was specialized")
        rows.extend(answers)
    return fingerprint(rows)


def direct(binary, path, text, answer):
    for tier in ("contract", "checked"):
        result = subprocess.run([binary, "--assurance", tier, "--schema", path], input=text,
                                text=True, capture_output=True, timeout=30)
        row = json.loads(result.stdout)
        expected = answer["status"] if tier == "contract" else {
            "valid": "checked", "invalid": "rejected", "unsupported": "unsupported"}[answer["status"]]
        require(row["profile"] == PROFILE and row["status"] == expected
                and result.returncode == EXIT_CODES[expected] and not result.stderr,
                ("role assurance", tier, text, row))
        if tier == "contract":
            require(row == answer, ("direct role status", text))
        else:
            require(row["assurance"] == "executable" and row["evidence"] ==
                    ("checker-acceptance" if expected == "checked" else "none"), ("checked role evidence", text))
            for key in ("diagnostic", "staticContract", "outputCatalog", "catalogUnchanged"):
                require(row.get(key) == answer.get(key), ("checked role metadata", text, key))


def actor_cases(conn, binary, path, forms):
    from check_create_schema_cli import STATE
    import psycopg
    with conn.transaction(force_rollback=True):
        conn.execute("CREATE ROLE probe_second NOLOGIN")
        conn.execute("CREATE ROLE probe_critical NOLOGIN SUPERUSER")
        snapshot = inventory(conn)
        conn.execute("SET LOCAL ROLE pg_monitor")
        snapshot["schemaState"] = conn.execute(STATE).fetchone()[0]
        admin = dict(conn.execute("SELECT rolname, pg_has_role(current_user, oid, 'USAGE WITH ADMIN OPTION') FROM pg_roles"))
        for entry in snapshot["roleCatalog"]["entries"]:
            entry["admin"] = admin[entry["name"]]
        names = {"tables": [], "schemaState": snapshot["schemaState"]}
        queries = [q for q, _ in ACTOR]
        a, early = paired(binary, path, names, queries)
        b, final = paired(binary, path, snapshot, queries)
        require(a == b == forms, "actor role renderings changed")
        for (source, state), form, partial, full in zip(ACTOR, forms, early, final, strict=True):
            require(status(full) == state and specialize(resolution(partial), snapshot) == resolution(full),
                    ("actor role discrepancy", source, full))
            if state == "00000":
                require(full["catalogUnchanged"] and full["outputCatalog"] == snapshot,
                        ("implicit role successor", source))
            for text in (source, form):
                with conn.transaction(force_rollback=True):
                    try:
                        conn.execute(text, prepare=True)
                    except psycopg.Error as exc:
                        require(exc.sqlstate == state, ("actor role SQLSTATE", source, exc.sqlstate))
                    else:
                        require(state == "00000", ("actor role success", source))
    check_initial(conn)


def controls(conn, binary, path, snapshot):
    require(guard_receipt(binary, path, snapshot) == GUARD_PRIOR, "changed malformed snapshot metadata")
    names = {"tables": [], "schemaState": snapshot["schemaState"]}
    sources = [q for q, *_ in EXTRA] + [q for q, _ in ACTOR]
    forms, _ = paired(binary, path, EMPTY, sources)
    require(fingerprint(list(zip(sources, forms))) == EXTRA_PAIRS, "unreviewed actor controls")
    actor_forms = forms[len(EXTRA):]
    forms, sources = forms[:len(EXTRA)], sources[:len(EXTRA)]
    for index, env in enumerate((EMPTY, names), 1):
        rendered, answers = paired(binary, path, env, sources)
        require(rendered == forms, "role control renderings changed")
        for case, form, answer in zip(EXTRA, forms, answers, strict=True):
            require(status(answer) == case[index], ("partial actor judgment", case, answer))
            for text in (case[0], form):
                direct(binary, path, text, answer)
    rendered, complete = paired(binary, path, snapshot, sources)
    require(rendered == forms and [status(row) for row in complete] == [case[3] for case in EXTRA],
            "role precedence in a full snapshot")
    pairs = list(zip(range(len(sources)), sources, forms, strict=True))
    for ordinary in (False, True):
        actual = observe(conn, pairs, ordinary)
        require([state for state, _ in actual] == [case[3+ordinary] for case in EXTRA],
                ("role error precedence", ordinary, actual))
    actor_cases(conn, binary, path, actor_forms)


def main():
    import psycopg
    parser = argparse.ArgumentParser()
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory(prefix="sqlean-role-conditions-") as tmp:
        with psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1],
                             dbname="postgres", autocommit=True) as conn:
            check_initial(conn)
            path = Path(tmp) / "role-state.json"
            snapshot = cohort(conn, args.binary, path)
            controls(conn, args.binary, path, snapshot)
            check_initial(conn)
    print("PASS 486 role pairs, 11 tables-only and 434 names-only decisions, 486 preserved full reports. "
          "PostgreSQL 16.15 rollback on 484 pairs, Parse only on two literal-option pairs. "
          f"{len(EXTRA)+len(ACTOR)} precedence controls and {len(guards(snapshot))} snapshot guards.")


if __name__ == "__main__":
    main()
