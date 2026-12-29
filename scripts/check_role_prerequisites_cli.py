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
# These commands now have a symbolic effect, even before binding
# CURRENT_USER. Keep them in the historical ownership replays.
SELF_EDITS = {i: {"kind": "ownSettings", "change": "clearEncoding"}
              for i in (40, 250, 528, 534)}
SELF_EDITS[493] = {"kind": "clearOwnPassword"}
SELF_ACTIONS = {**SELF_EDITS, **{i: {"kind": "setOwnPassword"} for i in PARSE_ONLY}}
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


def reviewed(binary, path, conn=None):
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
    # The original proof trees remain usable for the independent
    # owner, actor and catalog specializations. Verify the new transitions
    # against their own catalogs before reconstructing those trees.
    from check_role_transitions_cli import additional, inspect, previous, probe
    from check_role_routine_lookup_cli import EXPECTED, restore
    if conn is not None:
        require(Counter(r["status"] for r in reports) == {"valid": 425, "invalid": 61},
                "table-list role outcomes changed")
    if any("roleRoutineLookup" in r for r in reports):
        resolved = {i for i, r in zip(IDS, reports, strict=True) if "roleRoutineLookup" in r}
        require(resolved == set(IDS) & EXPECTED.keys() and len(resolved) == 22, resolved)
        reports = [restore(r, EXPECTED[i]) if i in resolved else r
                   for i, r in zip(IDS, reports, strict=True)]
    if any("roleTransition" in r for r in reports):
        require(fingerprint(list(zip(IDS, reports))) ==
                "476920bb5b2f8969deda2e2bdde4064175c63cd8d40d0980360b1e01016ecd13",
                "conditional role decisions changed")
        if conn is not None:
            docs = batch(binary, path, sources)
            counts = Counter()
            for (i, q, form), doc, report in zip(pairs, docs, reports, strict=True):
                if "roleTransition" not in report:
                    continue
                require(i not in PARSE_ONLY and report == doc["static"], ("unexpected role command", i))
                names = additional(doc)
                result = probe(conn, q, names)
                require(result == probe(conn, form, names), ("conditional role forms", i))
                inspect(i, report, result, False)
                counts[result["state"]] += 1
            require(counts == {"00000": 405, "42704": 15}, ("conditional role coverage", counts))
        reports = [previous(r) if "roleTransition" in r else r for r in reports]
    else:
        require(conn is None, "missing conditional role coverage")
    require(fingerprint(list(zip(IDS, reports))) ==
            "ff4ea166ccbb83caae8d257b41f6af04d24c677c0d2644f7ace0a0c69d62aa89",
            "prior role obligations changed")
    return pairs, reports


def ownership_pairs(binary, path):
    """The original 449 nonliteral role pairs, including implicit self changes."""
    pairs, docs = reviewed(binary, path)
    rows = []
    for (i, q, form), report in zip(pairs, docs, strict=True):
        if i in SELF_EDITS and report["status"] == "valid":
            require(report.get("roleAction") == SELF_EDITS[i], ("implicit self effect", i))
            rows.append((i, q, form, None))
        elif i in (16191, 16197) and "roleEffect" in report:
            require(status(report) == "00000" and report["roleEffect"]["name"] == "witness_1",
                    "conditional role creation or removal")
            rows.append((i, q, form, resolution(report)))
        elif report["status"] == "unsupported" and i not in PARSE_ONLY:
            rows.append((i, q, form, report["staticContract"]["resolution"]))
    require(len(rows) == 449 and SELF_EDITS.keys() <= {i for i, *_ in rows}, len(rows))
    return rows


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
    excluded = answer.get("diagnostic", {}).get("code") == "role.no_transition"
    if excluded or answer["status"] == "unsupported":
        if excluded:
            require(answer["status"] == "invalid" and answer["evidence"] == "none"
                    and "outputCatalog" not in answer and "catalogUnchanged" not in answer,
                    "excluded role transition")
        else:
            require({k: v for k, v in answer.items() if k != "staticContract"} == PENDING,
                    "changed unresolved role metadata")
        contract = answer["staticContract"]
        require(contract["kind"] == "role-resolution" and contract["stage"] == "role-catalog"
                and contract["conditions"] and contract["obligations"]
                and all(row["field"] and row["type"] for row in contract["obligations"])
                and "value_1" not in json.dumps(contract), "role prerequisite shape")
        return "excluded" if excluded else "pending"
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
    if state in ("pending", "excluded"):
        return answer["staticContract"]["resolution"]
    if state == "00000":
        if "roleEffect" in answer:
            return answer["rolePrerequisites"]["resolution"]
        if "roleAction" in answer:
            return {"result": "self-action", "edit": answer["roleAction"]}
        return {"result": "unchanged"}
    return {"result": "reject", "sqlstate": state}


# The bootstrap actor reaches the cycle or expiration failure. Ordinary
# actors encounter an authorization failure first. The role lookup tree
# delegates these six cases even though it cannot have a valid successor.
NO_SUCCESS = {27: "0LP01", 497: "22007", 498: "0LP01", 502: "0LP01", 548: "0LP01", 551: "0LP01"}


def cohort(conn, binary, path):
    pairs, empty = reviewed(binary, path, conn)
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
    require(Counter(map(status, empty)) == {"00000": 15, "0LP01": 4, "42601": 1, "excluded": 24, "pending": 442},
            "tables-only role coverage")
    require(Counter(map(status, named)) == {"00000": 15, "0LP01": 4, "42601": 1, "42704": 421, "excluded": 25,
                                                 "pending": 20},
            "role-name coverage")
    delegated = 0
    for i, early, mid, late, (pg, after), (plain, _) in zip(IDS, empty, named, complete, stock, ordinary, strict=True):
        require(specialize(resolution(early), names) == resolution(mid), ("name specialization", i))
        final = specialize(resolution(early), snapshot)
        require(final == specialize(resolution(mid), snapshot), ("full specialization", i))
        if final.get("result") == "role-check":
            require(final["inputs"] and final["operation"], ("missing transition requirements", i))
            delegated += 1
        elif i in SELF_ACTIONS:
            require(final == {"result": "self-action", "edit": SELF_ACTIONS[i]} and status(late) == "00000",
                    ("self action specialization", i))
        else:
            require(final == resolution(late), ("terminal specialization", i))
        for row, env in ((early, EMPTY), (mid, names)):
            if i == 16191 and row is early:
                require(status(row) == pg == "00000" and plain == "42501" and
                        row["roleEffect"]["creatorFlagsOrSuperuser"] == ["CREATEROLE"] and
                        row["roleEffect"]["requiresAbsent"] and "outputCatalog" not in row,
                        "conditional CREATE GROUP")
                continue
            if i == 16197:
                require(status(early) == "00000" and early["roleEffect"]["whenAbsent"] == "excluded"
                        and "outputCatalog" not in early and status(mid) == "excluded"
                        and mid.get("roleExclusion") == "missing" and pg == "42704" and plain == "42501",
                        "missing DROP ROLE under the conditional effect")
                continue
            if status(row) == "excluded":
                require(status(early) == status(mid) == "excluded" and pg == NO_SUCCESS.get(i, "22023")
                        and plain == "42501", ("role exclusion", i, pg, plain))
                if i in NO_SUCCESS:
                    require(final["result"] == "role-check" and status(late) == pg, ("structural exclusion", i))
                else:
                    require(final == resolution(late), ("terminal exclusion", i))
                continue
            if status(row) == "pending":
                continue
            if i in PARSE_ONLY:
                require(pg == plain == "parse-only" and status(row) == status(late) == "00000",
                        ("literal option specialization", i))
            else:
                require(status(row) == pg and (row is mid or pg == plain), ("partial role decision", i, pg, plain))
            if i in SELF_ACTIONS:
                require(row.get("roleAction") == SELF_ACTIONS[i] and "outputCatalog" not in row
                        and "catalogUnchanged" not in row, ("symbolic self action", i))
            elif pg == "00000":
                require(row["outputCatalog"] == env and row["catalogUnchanged"] is True and after == INITIAL,
                        ("role no-op", i))
        if i in PARSE_ONLY:
            require(pg == "parse-only" and status(late) == "00000", ("literal role option", i))
        else:
            require(status(late) == pg, ("full role decision", i, pg))
            if pg == "00000":
                require(after == fingerprint(comparable(late["outputCatalog"]))
                        and late["catalogUnchanged"] is (after == INITIAL), ("role successor", i))
    require(delegated == 27, ("delegated role transitions", delegated))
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
    ("ALTER ROLE absent VALID UNTIL 'bad_1' LOGIN", "excluded", "42704", "42704", "42704"),
    ("ALTER ROLE CURRENT_USER WITH", "00000", "00000", "00000", "00000"),
    ("ALTER ROLE PUBLIC", "42704", "42704", "42704", "42704"),
    ("ALTER ROLE PUBLIC INHERIT INHERIT", "42601", "42601", "42601", "42601"),
    ("ALTER ROLE pg_missing INHERIT INHERIT", "42939", "42939", "42939", "42939"),
    ("ALTER ROLE pg_missing CONNECTION LIMIT -2", "42939", "42939", "42939", "42939"),
    ("ALTER ROLE pg_missing IN DATABASE absent SET NAMES", "42939", "42939", "42939", "42939"),
    ("ALTER ROLE absent SET NAMES", "pending", "42704", "42704", "42704"),
    ("ALTER ROLE absent INHERIT INHERIT", "42601", "42601", "42601", "42601"),
    ("ALTER ROLE absent CONNECTION LIMIT -2", "22023", "22023", "22023", "22023"),
    ("ALTER ROLE absent VALID UNTIL 'bad_1'", "excluded", "42704", "42704", "42704"),
    ("GRANT SELECT(x) TO PUBLIC", "42704", "42704", "42704", "42704"),
    ("GRANT SELECT(x) TO absent", "excluded", "42704", "42704", "42704"),
    ("GRANT SELECT(x) TO CURRENT_ROLE GRANTED BY absent", "excluded", "42704", "42704", "42704"),
    ("GRANT SELECT(x) TO CURRENT_USER", "0LP01", "0LP01", "0LP01", "0LP01"),
    ("DROP ROLE CURRENT_USER", "excluded", "excluded", "22023", "42501"),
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
            for key in ("diagnostic", "staticContract", "outputCatalog", "catalogUnchanged",
                        "roleEffect", "rolePrerequisites", "roleExclusion", "roleTransition"):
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


def control_status(query, answer):
    from check_role_routine_lookup_cli import restore
    initial = {
        "ALTER ROLE absent SET NAMES": "42704",
        "ALTER GROUP absent ADD USER CURRENT_ROLE": "42704",
        "ALTER GROUP CURRENT_USER ADD USER SESSION_USER": "0LP01",
        "ALTER GROUP CURRENT_USER DROP USER CURRENT_ROLE": "00000",
    }
    if query in initial:
        return status(restore(answer, initial[query]))
    if query not in ("REVOKE z FROM z", "ALTER ROLE SESSION_USER"):
        return status(answer)
    from check_role_transitions_cli import previous
    effect = answer["roleTransition"]
    require(effect["additionalRoles"] == [], ("unexpected control roles", effect))
    if query == "REVOKE z FROM z":
        require(answer["status"] == "invalid" and answer["diagnostic"]["code"] == "postgresql.42704"
                and effect["edits"] is None, ("missing principal", answer))
    else:
        require(answer["status"] == "valid" and not any(effect["edits"].values()), ("unchanged principal", answer))
    return status(previous(answer))


def membership_cycles(conn, binary, path):
    # A partial command can refer to the same principal more than once.
    # Distinct session identities and revocations are not self-grants.
    cases = [
        ("ALTER GROUP z ADD USER z", "excluded", "0LP01"),
        ("ALTER GROUP CURRENT_USER ADD USER z,CURRENT_ROLE", "excluded", "0LP01"),
        ("ALTER GROUP SESSION_USER ADD USER SESSION_USER", "excluded", "0LP01"),
        ("ALTER GROUP CURRENT_USER ADD USER SESSION_USER", "pending", "0LP01"),
        ("ALTER GROUP CURRENT_USER DROP USER CURRENT_ROLE", "pending", "00000"),
        ("GRANT z TO z", "excluded", "0LP01"),
        ("GRANT z TO x,z", "excluded", "0LP01"),
        ("GRANT z,x TO x", "excluded", "0LP01"),
        ("GRANT z TO z WITH ADMIN OPTION", "excluded", "0LP01"),
        ("REVOKE z FROM z", "pending", "00000"),
        ("ALTER ROLE z USER z", "excluded", "0LP01"),
        ("ALTER USER z USER x,z", "excluded", "0LP01"),
        ("CREATE ROLE m USER m", "excluded", "0LP01"),
        ("CREATE ROLE t ADMIN t", "excluded", "0LP01"),
        ("ALTER ROLE z VALID UNTIL 'value_1'", "excluded", "22007"),
        ("ALTER ROLE z VALID UNTIL '2025-02-29 00:00:00+00'", "excluded", "22008"),
        ("ALTER ROLE z VALID UNTIL '2024-02-29 00:00:00+00'", "pending", "00000"),
        ("ALTER ROLE z VALID UNTIL 'infinity'", "pending", "00000"),
    ]
    # The compact profile assumes the initial catalog in which z is absent.
    # Resolve this before creating z for the independent expiration checks.
    from check_stock_role_settings_cli import sha, stock_controls, tiers
    expiration = [q for q, _, _ in cases[-2:]]
    forms, docs = paired(binary, path, EMPTY, expiration)
    missing = dict(rule="error", sqlstate="42704", setting=None)
    earlier = stock_controls(binary, path, expiration, docs, [missing, missing])
    for q, form, prior in zip(expiration, forms, earlier, strict=True):
        require(native(conn, q) == native(conn, form) == ("42704", None)
                and status(prior) == "pending", "expiration before role creation")
    with conn.transaction(force_rollback=True):
        conn.execute("CREATE ROLE z NOLOGIN")
        conn.execute("CREATE ROLE x NOLOGIN")
        snapshot = inventory(conn)
        queries = [q for q, _, _ in cases]
        forms, early = paired(binary, path, EMPTY, queries)
        for (q, expected, _), form, row in zip(cases, forms, early, strict=True):
            if q in expiration:
                require(row == docs[expiration.index(q)] and expected == "pending", ("changed compact expiration", q))
                tiers(binary, path, dict(source=q, canonical=form, sqlSha256=sha(q), ordinal=1), row)
            else:
                require(control_status(q, row) == expected, ("open roles", q, row))
                for text in (q, form):
                    direct(binary, path, text, row)
        again, complete = paired(binary, path, snapshot, queries)
        require(again == forms, "role control rendering changed")
        for (q, _, expected), form, row in zip(cases, forms, complete, strict=True):
            require(status(row) == expected, ("resolved roles", q, row))
            for text in (q, form):
                state, _ = native(conn, text)
                require(state == expected, ("membership or expiration", text, state))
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
            require((control_status(case[0], answer) if index == 1 else status(answer)) == case[index],
                    ("partial actor judgment", case, answer))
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
            membership_cycles(conn, args.binary, path)
            check_initial(conn)
    print("PASS 486 role pairs, 425 valid and 61 invalid with the table list, "
          "466 names-only decisions, 486 preserved full reports. "
          "PostgreSQL 16.15 rollback on 484 pairs, Parse only on two literal-option pairs. "
          f"{len(EXTRA)+len(ACTOR)} precedence controls, 18 membership or expiration controls and {len(guards(snapshot))} snapshot guards.")


if __name__ == "__main__":
    main()
