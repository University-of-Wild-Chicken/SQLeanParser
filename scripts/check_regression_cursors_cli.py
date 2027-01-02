#!/usr/bin/env python3
"""Check supplied DECLARE requirements and cursor transitions against PostgreSQL 16.15."""
import argparse
from collections import Counter
from contextlib import nullcontext
from copy import deepcopy
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from audit_supplied_statements import population, sha
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import INPUT, INPUT_SHA, field
from check_sql_polymorphic_families_cli import assurance

FORMS = "673a090ef26f1c0a5a982964654704f08760deda9d77186aa8e2c54fda637c2b"
NATIVE = "540b0dfa96755e8a25623519b9324105af7c74245756e9cc08056c45e0499ada"
PRIOR_BINARY = "8ddc54704e278345ebf40581a67bf82507cafea6c783632e052c82def5fa5130"
OPENING_PRIOR = "311c483fa975172416388b3622710acd6d36e8b9092d3208229199d75112a747"
READ_ONLY_PRIOR = "75d3b335163902c5e6e7aa486733a50bf29c08d5b2d3726ac17569b2c51ee4b0"
OPENING_REPORTS = {
    "tables": "7caf0d999076e6dd9662ac375172a691f61874247e21627636d0fb197c655384",
    "closed": "cfb3ccf10478c01836cc176c3a7217bf1d292ff53dd8ff70a131e6103abd3182",
}
CLOSED_IMPLICIT = "4a7d92d333c842d4328cbb7a5635c71f5d78cdce1582582ee10a440f0068849d"
LIMIT_PRIOR_CONTROLS = "d418bc58eda6b186c15268c6ebc610713e3d9398242be3eaaaa1dd31bea2e652"
PRIOR_CONTROLS = "a212481eea6fbb8a9865eed2b7b3e52cdd8392dba6da362496541dc08d922ae0"
READ_ONLY = {
    "tables": "998117a9d2ceefd54dea7a678fc5896aeab220f45d8c8f2c4a117be22fe4d1d4",
    "closed": "8599c532f66905f55fced55c9ff1cc55e36fdb345b9d7df96c0ef1aadec82bd6",
}
OPENING_PROFILE = "sqlean-pg16-cursor-opening-v0.1"
OPENINGS = [i for i in range(55) if i not in (37, 51)]  # unresolved LIMIT and syntactically excluded INTO
READ_ONLY_ADDITIONS = {4, 35}  # FETCH WITH TIES and a direct table JOIN USING
FOR_SHARE = 34
PRIOR_REPORTS = {
    "none": "aa73b12da16da4d65cc8834544ff804a9acbc6fa096ae25f62cd25f534981bbc",
    "active": "d0d52256bb2df6ae676e375b803a9da10eab770b41c1a863d1a3e4f15b46f289",
    "idle": "1bdfb669d5d8d74a8993d613ce7aa5c9d063e00172c6d901eedd3887c856a50a",
}
RETAINED = {
    "active": "309c03bb68da9e7e9c86afb3ac9de56a10f430c68af7cd93eead19d9ae6be655",
    "idle": "194acea3fc046afe79e6a3a2b447516c4597ff2b3347766c827d0eed0db5756e",
}
PHASES = ("active", "idle")
PROFILE = "sqlean-pg16-cursor-v0.1"
MISSING = 37  # supplied non-SELECT #385, portals.sql:563
IMPLICIT = dict(assurance="declarative", status="unsupported", evidence="none", profile=PROFILE,
                diagnostic=dict(code="cursor_environment",
                                message="Supply cursorState with transaction phase and cursor registry"))
DEFERRED = dict(IMPLICIT, diagnostic=dict(code="cursor_read_only_shape",
                message="Nested read-only query effects require additional planning evidence"))
REQUIREMENTS = "f507084ef9b8f4d6d49b730de63f8dc8f1f49f3ad8e06fda97c102e425ad23df"
CLOSED_REPORTS = {
    "active": "d7f87f85b2c730b882e481f544b1bfcd8c63c6038fd0aa68286ec2197825f56e",
    "idle": "97db8d987507ac6e998cdcb69bb0745912c2a12ffa51bdfe6c85054da2dc21d7",
}
# Match the stable SQL function at portals.sql:561, spelling its schema explicitly.
FUNCTION = "CREATE FUNCTION public.nochange(int) RETURNS int AS 'select $1 limit 1' LANGUAGE sql STABLE"
OCCUPY = "DECLARE c CURSOR FOR SELECT * FROM int8_tbl"
ALTERNATIVES = (
    ("DECLARE aux CURSOR WITH HOLD FOR SELECT * FROM int8_tbl AS t LIMIT missing_limit(0)", "missing_limit"),
    ("DECLARE bound CURSOR FOR SELECT * FROM int8_tbl LIMIT nochange(2147483647)", "nochange"),
)


def select(report, schema):
    # Only the pinned DECLARE text may be executed, in a private cluster
    # containing the nine empty tables. No application SQL is accepted.
    pattern = re.compile(r"\b(?:" + "|".join(re.escape(t["name"]) for t in schema["tables"]) + r")\b", re.I)
    rows = [r for r in population(report).values()
            if r["nativeNodeOrState"] == "DeclareCursorStmt" and pattern.search(r["sql"])]
    require(len(rows) == 55 and fingerprint([[r["locations"][0][:2], r["sql"], r["canonical"]]
                                             for r in rows]) == FORMS, "Changed DECLARE cohort")
    return rows


def observe(db, query, phase):
    import psycopg
    from psycopg import sql
    require(db.autocommit and not db.execute("SELECT name FROM pg_cursors").fetchall(), query)
    # An idle declaration must run as a standalone command. A valid
    # WITH HOLD cursor survives its implicit commit until we close it.
    with db.transaction(force_rollback=True) if phase != "idle" else nullcontext():
        try:
            db.execute(query, prepare=False)
        except psycopg.Error as error:
            return dict(state=error.sqlstate)
        (name, hold, binary, scroll), = db.execute(
            "SELECT name, is_holdable, is_binary, is_scrollable FROM pg_cursors").fetchall()
        cursor = sql.Identifier(name)
        try:
            result = db.execute(sql.SQL("FETCH FORWARD 0 FROM {}").format(cursor)).pgresult
            require(result.ntuples == 0, query)
            fields = [[result.fname(i).decode(), result.ftype(i), result.fmod(i)] for i in range(result.nfields)]
            return dict(state="00000", name=name, hold=hold, binary=binary, scroll=scroll, fields=fields)
        finally:
            db.execute(sql.SQL("CLOSE {}").format(cursor))


def phase_result(db, query, phase):
    import psycopg
    with db.transaction(force_rollback=True) if phase != "idle" else nullcontext():
        if phase == "duplicate":
            db.execute(OCCUPY)
        if phase == "failed":
            try:
                db.execute("SELECT 1/0", prepare=False)
            except psycopg.Error as error:
                require(error.sqlstate == "22012", error)
            else:
                raise AssertionError("expected an aborted transaction")
        try:
            db.execute(query, prepare=False)
        except psycopg.Error as error:
            return error.sqlstate
        require(phase == "active", (query, phase))
        result = db.execute("FETCH ALL FROM c").pgresult
        require(result.ntuples == 3 and result.nfields == 2 and
                [(result.fname(i), result.ftype(i)) for i in range(2)] == [(b"q1", 20), (b"q2", 20)],
                (query, phase, result.ntuples))
        return "00000"


def routine_reference(db, row):
    # These observations are independent of the nine-empty-table portal pins.
    # In a live session query binding precedes the transaction and name checks.
    db.execute("CREATE ROLE cursor_reader NOSUPERUSER")
    db.execute("GRANT USAGE ON SCHEMA public TO cursor_reader")
    db.execute("GRANT SELECT ON ALL TABLES IN SCHEMA public TO cursor_reader")
    db.execute("INSERT INTO int8_tbl VALUES (1,2),(3,4),(5,6),(7,8)")
    db.execute("SET search_path TO public")
    answers = {}
    for registry, expected in (
            ("empty", dict(active="42883", idle="42883", duplicate="42883", failed="25P02")),
            ("installed", dict(active="00000", idle="25P01", duplicate="42P03", failed="25P02"))):
        if registry == "installed":
            db.execute(FUNCTION)
        db.execute("SET ROLE cursor_reader")
        require(db.execute("SELECT NOT rolsuper AND current_schemas(true) = "
                           "ARRAY['pg_catalog','public']::name[] FROM pg_roles WHERE rolname = current_user"
                           ).fetchone() == (True,), registry)
        signatures = db.execute("SELECT proname, proargtypes::text, prorettype FROM pg_proc "
                                "WHERE pronamespace = 'public'::regnamespace").fetchall()
        require(signatures == ([] if registry == "empty" else [("nochange", "23", 23)]), signatures)
        states = {}
        for phase, code in expected.items():
            a, b = [phase_result(db, row[key], phase) for key in ("sql", "canonical")]
            require(a == b == code and not db.execute("SELECT name FROM pg_cursors").fetchall(),
                    (registry, phase, code, a, b))
            states[phase] = a
        answers[registry] = states
        if registry == "empty":
            for query, _ in ALTERNATIVES:
                for phase in PHASES:
                    require(phase_result(db, query, phase) == "42883", (query, phase))
        db.execute("RESET ROLE")
    return answers


def occupied_names(rows):
    # Every distinct openable name gets its first declaration as the
    # existing portal, both in the native backend and in cursorState.
    first = {}
    for i in OPENINGS:
        name = rows[i]["name"]
        first.setdefault(name, i)
    require(len(first) == 35, "changed set of DECLARE names")
    return first


def duplicate_reference(db, rows, active):
    import psycopg
    first = occupied_names(active)
    for spelling in ("sql", "canonical"):
        with db.transaction(force_rollback=True):
            for i in first.values():
                db.execute(rows[i][spelling], prepare=False)
            for i in OPENINGS:
                try:
                    with db.transaction():
                        db.execute(rows[i][spelling], prepare=False)
                    raise AssertionError(("duplicate accepted", i))
                except psycopg.Error as error:
                    require(error.sqlstate == "42P03", (spelling, i, error.sqlstate))
                require({n for n, in db.execute("SELECT name FROM pg_cursors")} == first.keys(),
                        ("lost portal after duplicate", spelling, i))
    require(not db.execute("SELECT name FROM pg_cursors").fetchall(), "leaked portals")
    return dict(occupiedNames=len(first), setupStatements=2 * len(first),
                duplicateAttempts=2 * len(OPENINGS), sqlstate="42P03")


def guard_forms(binary, root, schema, rows):
    # Mutate only the two pinned declaration forms. The subquery with
    # FOR UPDATE must stay out of the read-only fragment in every position.
    ties = rows[4]["sql"].strip().removesuffix(";")
    join = rows[35]["sql"].strip().removesuffix(";")
    child = "(select q1 from int8_tbl for update)"
    tests = {
        "combined": join + " order by unique1 fetch first 2 rows with ties",
        "ties-lock": ties + " for share",
        "ties-project": ties.replace("for select *", "for select " + child),
        "ties-exists": ties.replace("order by", "where exists " + child + " order by"),
        "ties-order": ties.replace("order by q1", "order by " + child),
        "ties-cte": ties.replace("for select * from int8_tbl", f"for with x as {child} select * from x"),
        "ties-plain-subquery": ties.replace("for select *", "for select (select 1)"),
        "join-lock": join + " FOR SHARE",
        "join-derived": join.replace("JOIN tenk2", "JOIN (SELECT * FROM tenk2 FOR UPDATE) t"),
        "join-on": join.replace("USING (unique1)", "ON EXISTS " + child),
        "join-exists": join + " WHERE EXISTS " + child,
        "join-plain-subquery": join + " WHERE EXISTS (SELECT 1)",
        "join-plain-on": join.replace("USING (unique1)", "ON tenk1.unique1=tenk2.unique1"),
        "join-cte": join.replace("FOR SELECT * FROM tenk1",
                                 "FOR WITH t AS (SELECT * FROM tenk1 FOR UPDATE) SELECT * FROM t"),
        "ties-derived": ties.replace("from int8_tbl", "from (select * from int8_tbl for update) z"),
        "ties-limit": ties.replace("first 2 rows", "first " + child + " rows"),
    }
    path = root / "guards.json"
    path.write_text(json.dumps(schema))
    cases = [dict(sql=sql) for sql in tests.values()]
    implicit = list(roundtrip(binary, path, cases))
    require(fingerprint(cases) == "d6bb449aa6fbcce3154f1e3e75464b449764faa1f1581a0810f0117d6e2c3ae4",
            "changed native control text")
    return dict(zip(tests, cases, strict=True)), implicit


def reference(bins, schema, rows, guards):
    answers = {}
    with local_cluster(bins) as db:
        for table in schema["tables"]:
            require(all(c["nullable"] for c in table["columns"]), table)
            cols = ", ".join(c["name"] + " " + c["type"] for c in table["columns"])
            db.execute("CREATE TABLE " + table["name"] + "(" + cols + ")")
        for phase in (*PHASES, "readOnly"):
            db.read_only = phase == "readOnly"
            results = []
            for row in rows:
                one, two = [observe(db, row[key], phase) for key in ("sql", "canonical")]
                require(one == two, ("native round trip", phase, row["sql"], one, two))
                results.append(one)
            require(not db.execute("SELECT name FROM pg_cursors").fetchall(), phase)
            answers[phase] = results
        extra = {}
        successes = {"combined", "ties-plain-subquery", "join-plain-subquery", "join-plain-on"}
        for name, case in guards.items():
            one, two = [observe(db, case[key], "readOnly") for key in ("sql", "canonical")]
            require(one == two and one["state"] == ("00000" if name in successes else "25006"),
                    ("native read-only control", name, one, two))
            extra[name] = one
        db.read_only = False
        duplicates = duplicate_reference(db, rows, answers["active"])
        for i, (rw, ro) in enumerate(zip(answers["active"], answers["readOnly"], strict=True)):
            require(ro == ({"state": "25006"} if i == FOR_SHARE else rw), ("read-only observation", i, rw, ro))
        controls = routine_reference(db, rows[MISSING])
    return answers, controls, duplicates, extra


def normalize(result, text):
    # The typed script API saves the statement slice without its delimiter.
    # A direct invocation must save the exact input, including its delimiter.
    saved = deepcopy(result)
    if "outputCursorState" in saved:
        portal, = saved["outputCursorState"]["cursors"]
        require(portal.pop("sql") == text, ("saved declaration text", text, result))
    return saved


def direct(binary, path, text, result):
    contract = assurance(binary, text, "contract", path)
    checked = assurance(binary, text, "checked", path)
    expected = dict(contract, assurance="executable")
    if contract["status"] == "valid":
        expected.update(status="checked", evidence="checker-acceptance", typePrecision="family")
    elif contract["status"] == "invalid":
        expected.update(status="rejected")
    require(normalize(contract, text) == result and checked == expected,
            ("direct reports", text, result, contract, checked))
    return contract


def check_open(phase, decl, obs, condition, result, read_only=False):
    detail = phase, decl["name"], obs, condition, result
    require(result["status"] == "valid" and result["profile"] == PROFILE and result["catalogUnchanged"]
            and result["evidence"] == "declarative-derivation" and result["typePrecision"] == "exact"
            and result["outputColumns"] == [] and result["outputCollations"] == [], detail)
    state = result["outputCursorState"]
    portal, = state["cursors"]
    require(state["transaction"] == phase and state["readOnly"] == read_only
            and portal["position"] == "before" and portal["parameterTypes"] == ""
            and portal["committed"] == (phase == "idle"), detail)
    require(obs["name"] == decl["name"] == condition["unusedName"]
            and obs["hold"] == bool(decl["hold"]) == (not condition["needsActiveTransaction"])
            and obs["binary"] == ("binary" in decl["options"]), detail)
    # PostgreSQL may choose a scrollable plan when SCROLL was omitted.
    if "scroll" in decl["options"] or "noScroll" in decl["options"]:
        require(portal["scrollable"] == ("scroll" in decl["options"]), detail)
    if portal["scrollable"] is not None:
        require(portal["scrollable"] == obs["scroll"], detail)
    cols = portal["outputColumns"]
    require([field(c) for c in cols] == obs["fields"] and cols == condition["portalColumns"]
            and portal["outputCollations"] == condition["portalCollations"]
            and portal["outputCollations"] == ["C" if c["type"] == "name" else None for c in cols], detail)


def check_close(binary, path, schema, saved, name):
    # Pass the full emitted state back through the public decoder. CLOSE
    # must restore the original empty registry and preserve the phase.
    path.write_text(json.dumps(dict(schema, cursorState=saved)))
    sql = 'CLOSE "' + name.replace('"', '""') + '"'
    for tier, status in (("contract", "valid"), ("checked", "checked")):
        result = assurance(binary, sql, tier, path)
        require(result["status"] == status and result["outputColumns"] == []
                and result["outputCursorState"] == schema["cursorState"], (sql, tier, result))


def check_failure(closed, obs, result):
    code = result["diagnostic"]["code"]
    require(result["evidence"] == "none" and "outputCursorState" not in result
            and "outputColumns" not in result, (obs, result))
    if obs["state"] == "42883":
        if closed:
            require(result["status"] == "invalid" and code == "postgresql.42883" and result["externalConditions"]
                    and result["profile"] == "sqlean-pg16-supplied-absent-call-v0.1"
                    and result["missingCall"] == dict(name="nochange", arity=1, range=False), result)
        else:
            require(result["status"] == "unsupported" and code == "function_signature", result)
    else:
        expected = {"25P01": "cursor_transaction", "42601": "postgresql.42601"}
        require(result["status"] == "invalid" and code == expected[obs["state"]], (obs, result))


def roundtrip(binary, path, rows):
    source = typed(binary, path, [r["sql"] for r in rows])
    printed = typed(binary, path, [a["canonical"] for a in source])
    for row, a, b in zip(rows, source, printed, strict=True):
        canonical = a["canonical"]
        require(a["ast"] == b["ast"] and canonical == b["canonical"] == row.get("canonical", canonical),
                ("syntax round trip", row["sql"]))
        result = normalize(a["static"], row["sql"].removesuffix(";"))
        require(result == normalize(b["static"], canonical.removesuffix(";")),
                ("report round trip", row["sql"]))
        row.setdefault("canonical", canonical)
        yield a["ast"]["cursor"]["command"]["declare"]["definition"], result


def check_exclusion(decl, result, name):
    conditions = result["externalConditions"]
    expected = dict(kind="cursor-transition", command="declare", unusedName=decl["name"],
                    needsActiveTransaction=not decl["hold"], stage="catalog-check",
                    status="invalid", resolution="closed-routines",
                    missingCall=dict(name=name, arity=1, range=False), excluded="cursor.missing_routine",
                    obligations=[], conditions=conditions)
    require(result["status"] == "invalid" and result["diagnostic"]["code"] == expected["excluded"]
            and result["evidence"] == "none" and result["profile"] == PROFILE and conditions
            and result["refutation"] == "cursor-query-limit" and result["staticContract"] == expected
            and not {"outputCursorState", "outputColumns", "outputCollations", "catalogUnchanged",
                     "outputCatalog", "typePrecision"} & result.keys(), result)


def prior_opening(result, name, hold, scrollable):
    """Check the symbolic operation before restoring its exact earlier report."""
    expected = dict(kind="conditional-cursor-opening", command="declare", name=name, position="before",
                    hold=hold, scrollable=scrollable, commit="hold" if hold else "close",
                    otherPortals="preserve-order")
    contract = result["staticContract"]
    require(contract["kind"] == "cursor-transition" and contract["command"] == "declare"
            and contract["requiresLiveSession"] and contract["unusedName"] == name
            and contract["needsActiveTransaction"] == (not hold)
            and isinstance(contract["readOnlyAdmitted"], bool) and contract["conditions"]
            and len(contract["portalColumns"]) == len(contract["portalCollations"]), result)
    require(result["externalConditions"] and result == dict(
        assurance="declarative", status="valid", evidence="declarative-derivation", typePrecision="exact",
        profile=OPENING_PROFILE, outputColumns=[], outputCollations=[], catalogUnchanged=True,
        externalConditions=result["externalConditions"], cursorEffect=expected, staticContract=contract), result)
    return dict(IMPLICIT, staticContract=contract)


def previous(decl, result):
    # An unspecified scroll mode remains unknown, except for a locking
    # command, which does not admit a backward scan.
    scroll = (False if "noScroll" in decl["options"] or decl["query"]["locking"]
              else True if "scroll" in decl["options"] else None)
    return prior_opening(result, decl["name"], bool(decl["hold"]), scroll)


def prior_admission(result):
    contract = result["staticContract"]
    require(contract["readOnlyAdmitted"] is True, ("missing read-only premise", result))
    return dict(result, staticContract=dict(contract, readOnlyAdmitted=False))


def guard_controls(binary, root, schema, guards, implicit, native, prior):
    path = root / "guards.json"
    active = dict(transaction="active", readOnly=True, cursors=[])
    reports = {}
    for mode, env, pin in (
            ("implicit", schema, "3fd5e53061cc6628b79285e5a9936a07c9c17ff54205f2898217cfd9dab970aa"),
            ("readOnly", dict(schema, cursorState=active),
             "d4b0e3cc567468d572cb36fe3f2fb9e8cabbc034e61cdc72ba7b833ef5006001")):
        path.write_text(json.dumps(env))
        current = implicit if mode == "implicit" else list(roundtrip(binary, path, guards.values()))
        earlier = []
        for (name, case), (original, opening), (decl, result) in zip(guards.items(), implicit, current, strict=True):
            require(decl == original, ("guard syntax", name))
            earlier.append(result)
            if mode == "implicit":
                if name == "join-lock":
                    require(result == IMPLICIT, (name, result))
                else:
                    previous(decl, result)
                    require(result["staticContract"]["readOnlyAdmitted"] == (name == "combined"), (name, result))
                    if name == "combined":
                        earlier[-1] = prior_admission(result)
            elif name == "combined":
                check_open("active", decl, native[name], opening["staticContract"], result, read_only=True)
                earlier[-1] = DEFERRED
            else:
                expected = "cursor_lock_targets" if name == "join-lock" else "cursor_read_only_shape"
                require(result["status"] == "unsupported" and result["diagnostic"]["code"] == expected
                        and "outputCursorState" not in result, (name, result))
            for key in ("sql", "canonical"):
                direct(binary, path, case[key], result)
        require(fingerprint(earlier) == pin, ("read-only control baseline", mode, fingerprint(earlier)))
        if prior:
            old = list(roundtrip(prior, path, guards.values()))
            require(old == [(d, r) for (d, _), r in zip(current, earlier, strict=True)], ("control drift", mode))
        reports[mode] = dict(reportsSha256=fingerprint([r for _, r in current]), priorReportsSha256=pin)
    return dict(cases=len(guards), formsSha256=fingerprint(list(guards.values())), nativeChecks=2 * len(guards),
                nativeStates={k: v["state"] for k, v in native.items()},
                typedForms=4 * len(guards), directAssuranceChecks=8 * len(guards), **reports)


def portal_controls(binary, path, schema, rows, base, group, current):
    path.write_text(json.dumps(dict(schema, cursorPortals=dict(active=True, readOnly=True, cursors=[]))))
    reports, earlier = [], []
    for i, (decl, result) in enumerate(roundtrip(binary, path, rows)):
        require(decl == base[i][0], ("changed portal syntax", i))
        reports.append(result)
        earlier.append(result)
        if current and i in READ_ONLY_ADDITIONS:
            contract = base[i][1]["staticContract"]
            if group == "tables":
                # A compact inventory can admit a declaration without
                # manufacturing the SQL and positions of its other portals.
                require(result["externalConditions"] and result == dict(
                    assurance="declarative", status="valid", evidence="declarative-derivation",
                    typePrecision="exact", profile=PROFILE, outputColumns=[], outputCollations=[],
                    catalogUnchanged=True, externalConditions=result["externalConditions"], staticContract=contract),
                    ("compact inventory", i, result))
            else:
                # The compact decoder cannot consume a routine registry.
                require(result == dict(IMPLICIT, staticContract=contract), ("mixed context", i, result))
            earlier[i] = dict(IMPLICIT, staticContract=prior_admission(result)["staticContract"])
            for key in ("sql", "canonical"):
                direct(binary, path, rows[i][key], result)
    pin = ("f309128e8c192338be887a78598de0915848ec404b6231136be38c3a2e3be95c"
           if group == "tables" else PRIOR_REPORTS["none"])
    require(fingerprint(earlier) == pin, ("compact inventory drift", group, fingerprint(earlier)))
    return dict(counts=Counter(r["status"] for r in reports), reportsSha256=fingerprint(reports),
                priorReportsSha256=pin)


def concrete_controls(binary, root, schema, rows, native, group, base, active, current):
    path = root / "controls.json"
    state = dict(transaction="active", readOnly=True, cursors=[])
    path.write_text(json.dumps(dict(schema, cursorState=state)))
    reports = []
    checks = 0
    gaps = set() if current else READ_ONLY_ADDITIONS
    for i, (decl, result) in enumerate(roundtrip(binary, path, rows)):
        obs = native["readOnly"][i]
        require(decl == base[i][0] and "cursorEffect" not in result, ("read-only", i, result))
        if i in OPENINGS:
            condition = base[i][1]["staticContract"]
            require(condition["readOnlyAdmitted"] == (i not in gaps | {FOR_SHARE}), (i, condition))
        if i in gaps or i == FOR_SHARE:
            status, code = (("invalid", "cursor_read_only") if i == FOR_SHARE
                            else ("unsupported", "cursor_read_only_shape"))
            require(result["status"] == status and result["diagnostic"]["code"] == code
                    and "outputCursorState" not in result, (i, obs, result))
        elif obs["state"] == "00000":
            check_open("active", decl, obs, condition, result, read_only=True)
            require(result == dict(active[i], outputCursorState=dict(active[i]["outputCursorState"], readOnly=True)),
                    ("unexpected read-only state change", group, i))
        else:
            check_failure(group == "closed", obs, result)
        if current and i in READ_ONLY_ADDITIONS | {FOR_SHARE, 29, 53}:
            for key in ("sql", "canonical"):
                direct(binary, path, rows[i][key], result)
                checks += 2
        reports.append(result)
    earlier = reports.copy()
    if current:
        for i in READ_ONLY_ADDITIONS:
            require(native["readOnly"][i]["state"] == "00000" and reports[i]["status"] == "valid", (group, i))
            earlier[i] = DEFERRED
    require(fingerprint(earlier) == READ_ONLY[group], ("read-only drift", group, fingerprint(earlier)))

    # Reuse the actual portals emitted for a concrete active transaction.
    portals = []
    for name, i in occupied_names(native["active"]).items():
        portal, = active[i]["outputCursorState"]["cursors"]
        require(base[i][0]["name"] == name, ("different bound portal", i, name))
        portals.append(dict(portal, sql=rows[i]["sql"]))
    state.update(readOnly=False, cursors=portals)
    path.write_text(json.dumps(dict(schema, cursorState=state)))
    occupied = []
    for i, (decl, result) in zip(OPENINGS, roundtrip(binary, path, [rows[j] for j in OPENINGS]), strict=True):
        require(decl == base[i][0] and result["status"] == "invalid" and result["evidence"] == "none"
                and result["diagnostic"]["code"] == "cursor_duplicate"
                and "cursorEffect" not in result and "outputCursorState" not in result, (i, result))
        if current and i in (0, 29, FOR_SHARE):
            for key in ("sql", "canonical"):
                direct(binary, path, rows[i][key], result)
                checks += 2
        occupied.append(result)
    require(fingerprint(occupied) == "3c621e9c36a798a266adab3b2f844821dd2aadd49eaf91ee0476ef05ea2958ff",
            ("duplicate drift", group))
    compact = portal_controls(binary, path, schema, rows, base, group, current)
    return dict(readOnly=dict(counts=Counter(r["status"] for r in reports), reportsSha256=fingerprint(reports),
                              priorReportsSha256=fingerprint(earlier), deferredOpenings=sorted(gaps)),
                duplicate=dict(count=len(occupied), reportsSha256=fingerprint(occupied)),
                readOnlyPortals=compact, additionalDirectChecks=checks + (4 * len(READ_ONLY_ADDITIONS) if current else 0))


def replay(binary, root, group, schema, rows, native, prior=False, compact_prior=False,
           opening_prior=False, read_only_prior=False):
    path = root / "schema.json"
    path.write_text(json.dumps(schema))
    base = list(roundtrip(binary, path, rows))
    implicit = [r for _, r in base]
    has_openings = not (prior or compact_prior or opening_prior)
    current = has_openings and not read_only_prior
    restored = implicit.copy()
    if current:
        for i in READ_ONLY_ADDITIONS:
            restored[i] = prior_admission(implicit[i])
    if has_openings:
        require(fingerprint(restored) == OPENING_REPORTS[group], ("opening drift", group, fingerprint(restored)))
        for i in OPENINGS:
            decl, result = base[i]
            restored[i] = previous(decl, restored[i])
            if current:
                for key in ("sql", "canonical"):
                    direct(binary, path, rows[i][key], result)
    changed = group == "closed" and not (prior or compact_prior)
    expected_prior = CLOSED_IMPLICIT if changed else PRIOR_REPORTS["none"]
    require(fingerprint(restored) == expected_prior, ("changed opening baseline", group))
    decl, result = base[MISSING]
    require(native["active"][MISSING]["state"] == native["idle"][MISSING]["state"] == "42883", decl)
    if changed:
        check_exclusion(decl, result, "nochange")
        restored[MISSING] = IMPLICIT
    else:
        require(result == IMPLICIT, result)
    for key in ("sql", "canonical"):
        direct(binary, path, rows[MISSING][key], result)
    # The earlier implicit report had one deferral without a requirement,
    # plus 53 possible openings and one syntax exclusion. Preserve all 54.
    require(fingerprint(restored) == PRIOR_REPORTS["none"], ("Implicit state changed", group))
    conditions = []
    for result, answer in zip(restored, native["active"], strict=True):
        contract = result.get("staticContract")
        if answer["state"] == "00000":
            require(result["status"] == "unsupported" and result["diagnostic"]["code"] == "cursor_environment"
                    and contract["kind"] == "cursor-transition" and contract["command"] == "declare"
                    and contract["requiresLiveSession"] and "outputCursorState" not in result, result)
        elif answer["state"] == "42601":
            require(result["status"] == "invalid" and contract["excluded"] == "postgresql.42601", result)
        else:
            require(result["status"] == "unsupported" and not contract, result)
        conditions.append(contract)
    require(fingerprint(conditions) == REQUIREMENTS, "changed original requirements")
    if current:
        for i in READ_ONLY_ADDITIONS:
            conditions[i] = implicit[i]["staticContract"]
    summary = dict(syntaxSha256=fingerprint([d for d, _ in base]), requirementsSha256=fingerprint(conditions),
                   priorRequirementsSha256=REQUIREMENTS, priorOpeningsSha256=OPENING_REPORTS[group],
                   openingRequirements=sum(c is not None and "unusedName" in c for c in conditions),
                   conditionalOpenings=sum("cursorEffect" in r for r in implicit),
                   openingBaselineSha256=expected_prior,
                   implicit=dict(counts=Counter(r["status"] for r in implicit), reportsSha256=fingerprint(implicit),
                                 routineExclusions=int(changed), schemaSha256=fingerprint(schema)))
    require(summary["openingRequirements"] == 53 and summary["conditionalOpenings"] == (53 if has_openings else 0),
            summary)
    for phase in PHASES:
        env = dict(schema, cursorState=dict(transaction=phase, readOnly=False, cursors=[]))
        path.write_text(json.dumps(env))
        results = []
        for row, (decl, result), (original, _), condition, obs in zip(
                rows, roundtrip(binary, path, rows), base, conditions, native[phase], strict=True):
            require(decl == original, ("cursor syntax", row["sql"]))
            if current or obs["state"] == "42883":
                forms = [direct(binary, path, row[key], result) for key in ("sql", "canonical")]
            if obs["state"] == "00000":
                check_open(phase, decl, obs, condition, result)
                if current:
                    check_close(binary, root / "close.json", env, forms[1]["outputCursorState"], decl["name"])
            else:
                check_failure(group == "closed" and not prior, obs, result)
            results.append(result)
        if phase == "active" and (has_openings or opening_prior):
            summary.update(concrete_controls(binary, root, schema, rows, native, group, base, results, current))
        if prior or group == "tables":
            require(fingerprint(results) == PRIOR_REPORTS[phase], ("Baseline changed", phase, group))
        else:
            require(fingerprint(results) == CLOSED_REPORTS[phase], ("Explicit closed reports changed", phase))
        retained = [r for r, obs in zip(results, native[phase], strict=True) if obs["state"] != "42883"]
        require(len(retained) == 54 and fingerprint(retained) == RETAINED[phase], ("Earlier decisions", phase))
        summary[phase] = dict(counts=Counter(r["status"] for r in results), reportsSha256=fingerprint(results),
                              schemaSha256=fingerprint(env))
    return summary


def routine_controls(binary, root, closed, row, prior=None, opening_prior=None):
    path = root / "controls.json"
    active = dict(transaction="active", readOnly=False, cursors=[])
    path.write_text(json.dumps(dict(closed, cursorState=active)))
    # Obtain a real portal from the checker instead of hand-writing a descriptor.
    opened = assurance(binary, OCCUPY, "contract", path)
    require(opened["status"] == "valid", opened)
    occupied = opened["outputCursorState"]
    installed = dict(closed, routineRegistry=dict(searchPath=["public"], definitions=[FUNCTION]))
    results = {}

    def check(label, env, sql, code="cursor_environment", missing=None):
        path.write_text(json.dumps(env))
        case = dict(sql=sql)
        (decl, result), = roundtrip(binary, path, [case])
        for key in ("sql", "canonical"):
            direct(binary, path, case[key], result)
        old_result = result
        if label == "builtin":
            old_result = previous(decl, result)
        elif label == "registered":
            # This is the only installed-function case in the routine controls.
            # Keep its source distinct from the certified literal child. No
            # installed routine is supplied to the two 55-declaration cohorts.
            opening = dict(result, profile=OPENING_PROFILE)
            bound = opening.pop("registeredLimit")
            require(result["profile"] == "sqlean-pg16-supplied-cursor-limit-v0.1" and
                    bound == dict(declaration=case["canonical"], schema="public", name="nochange",
                                  literalChild='DECLARE "c" CURSOR FOR SELECT * FROM "int8_tbl" LIMIT 3;',
                                  argumentOid=23, resultOid=23, definition=FUNCTION, body="select $1 limit 1",
                                  volatility="stable", argument=3, limit=3), result)
            previous(decl, opening)
            contract = opening["staticContract"]
            require(contract["readOnlyAdmitted"] and contract["portalCollations"] == [None, None] and
                    contract["portalColumns"] == [dict(name=q, type="bigint", nullable=True)
                                                   for q in ("q1", "q2")], contract)
            old_result = IMPLICIT
        elif missing:
            check_exclusion(decl, result, missing)
        else:
            status = "unsupported" if code in ("cursor_environment", "function_signature") else "invalid"
            require(result["status"] == status and result["diagnostic"]["code"] == code
                    and result["profile"] == PROFILE and "refutation" not in result
                    and "outputCursorState" not in result, (label, result))
        if prior:
            (old, before), = roundtrip(prior, path, [case])
            require(old == decl and before == (IMPLICIT if missing else old_result), (label, before, result))
        if opening_prior:
            (old, before), = roundtrip(opening_prior, path, [case])
            require(old == decl and before == old_result, ("prior control", label, before, result))
        results[label] = result

    query = row["sql"]
    for sql, absent in ALTERNATIVES:
        check(absent, closed, sql, missing=absent)
    for label, expression in (("builtin", "abs(3)"), ("qualified", "public.nochange(3)"),
                              ("bigint", "nochange(2147483648)"), ("text", "nochange('3')"),
                              ("parameter", "nochange($1)")):
        check(label, closed, OCCUPY + " LIMIT " + expression)
    check("missing-table", closed, "DECLARE c CURSOR FOR SELECT * FROM unknown_src LIMIT nochange(3)")
    check("extra", dict(closed, extra=True), query)
    check("different-path", dict(closed, routineRegistry=dict(searchPath=["other"], definitions=[])), query)
    check("registered", installed, query)
    check("registered-active", dict(installed, cursorState=active), query, "function_signature")
    check("existing-portal", dict(closed, cursorState=occupied), query, "function_signature")
    check("duplicate", dict(closed, cursorState=occupied), OCCUPY, "cursor_duplicate")
    check("failed", dict(closed, cursorState=dict(active, transaction="failed")), query,
          "cursor_failed_transaction")
    check("damaged", dict(closed, cursorState=dict(active, transaction="bad")), query, "environment.cursorState")
    last = dict(results, registered=IMPLICIT)
    require(fingerprint(last) == LIMIT_PRIOR_CONTROLS, "changed controls preceding registered LIMIT")
    old = dict(last, builtin=dict(IMPLICIT, staticContract=last["builtin"]["staticContract"]))
    require(fingerprint(old) == PRIOR_CONTROLS, "changed earlier routine controls")
    return dict(cases=len(results), reportsSha256=fingerprint(results), priorReportsSha256=PRIOR_CONTROLS,
                limitPriorReportsSha256=LIMIT_PRIOR_CONTROLS, installedSchemaSha256=fingerprint(installed),
                typedForms=2 * len(results),
                directAssuranceChecks=4 * len(results) + 1,
                diagnostics={k: r.get("diagnostic", {}).get("code") for k, r in results.items()})


def opening_controls(binary, root, schema, row, registry, opening_prior):
    # Vary the supplied context for a single ordinary declaration. A real
    # cursorState or cursorPortals input must always take precedence.
    path = root / "controls.json"
    active = dict(active=True, readOnly=False, cursors=[])
    cases = {
        "variables": dict(schema, rawModeVariables=[]),
        "both": dict(schema, rawModeVariables=[], routineRegistry=registry),
        "registry-extra": dict(schema, routineRegistry=dict(registry, extra=True)),
        "registry-partial": dict(schema, routineRegistry=dict(definitions=[])),
        "empty": dict(tables=[]),
        "unknown": dict(schema, extra=True),
        "registered": dict(schema, routineRegistry=dict(registry, definitions=[FUNCTION])),
        "path": dict(schema, routineRegistry=dict(registry, searchPath=["other"])),
        "nonempty": dict(schema, rawModeVariables=["x"]),
        "fresh": dict(schema, cursorPortals=active),
        "occupied": dict(schema, cursorPortals=dict(active, cursors=[dict(name="c1", scrollable=False)])),
        "idle": dict(schema, cursorPortals=dict(active, active=False)),
        "failed": dict(schema, cursorState=dict(transaction="failed", readOnly=False, cursors=[])),
        "malformed": dict(schema, cursorState={}),
    }
    results, before = {}, {}
    for label, env in cases.items():
        path.write_text(json.dumps(env))
        (decl, result), = roundtrip(binary, path, [row])
        for key in ("sql", "canonical"):
            direct(binary, path, row[key], result)
        require(decl["name"] == "c1", decl)
        results[label] = result
        if label in ("variables", "both"):
            before[label] = previous(decl, result)
        else:
            require("cursorEffect" not in result, (label, result))
            before[label] = result
        if opening_prior:
            (old, prior), = roundtrip(opening_prior, path, [row])
            require(old == decl and prior == before[label], ("prior context", label, prior, result))
    require(results["variables"] == results["both"] and
            fingerprint(before) == "9017c75cc9fa845bd8abd975b82892445dbd3c646eac0be1de1dd7cfee4ad7f2",
            ("opening contexts", fingerprint(before)))
    return dict(cases=len(results), reportsSha256=fingerprint(results), priorReportsSha256=fingerprint(before),
                typedForms=2 * len(results), directAssuranceChecks=4 * len(results),
                outcomes={k: [r["status"], r.get("diagnostic", {}).get("code")] for k, r in results.items()})


def run(args, root):
    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    require(digest(INPUT) == INPUT_SHA, "Changed table inventory")
    schema = json.loads(INPUT.read_bytes())["schema"]
    rows = select(args.vendored_report, schema)
    guards, guarded = guard_forms(args.binary, root, schema, rows)
    native, routine_native, duplicates, extra = reference(args.local_bin, schema, rows, guards)
    # Compare known scrollability in check_open. A planner choice made
    # for an unspecified cursor must not become a cross-host fingerprint.
    pinned = {phase: deepcopy(native[phase]) for phase in PHASES}
    for results in pinned.values():
        for obs in results:
            obs.pop("scroll", None)
    require(fingerprint(pinned) == NATIVE, ("cursor observation changed", fingerprint(pinned)))
    prior_sha = digest(args.prior_binary) if args.prior_binary else None
    require(prior_sha in (None, PRIOR_BINARY, OPENING_PRIOR, READ_ONLY_PRIOR), ("Wrong prior executable", prior_sha))
    opening_prior = args.prior_binary if prior_sha == OPENING_PRIOR else None
    read_only_prior = args.prior_binary if prior_sha == READ_ONLY_PRIOR else args.read_only_prior_binary
    if read_only_prior:
        require(digest(read_only_prior) == READ_ONLY_PRIOR, "Wrong read-only baseline")
    previous = digest(args.compact_prior_binary) if args.compact_prior_binary else None
    registry = dict(searchPath=["public"], definitions=[])
    report = {}
    closed = dict(schema, routineRegistry=registry)
    for group, data in (("tables", schema), ("closed", closed)):
        if prior_sha == PRIOR_BINARY:
            replay(args.prior_binary, root, group, data, rows, native, prior=True)
        if args.compact_prior_binary:
            replay(args.compact_prior_binary, root, group, data, rows, native, compact_prior=True)
        report[group] = replay(args.binary, root, group, data, rows, native)
        current = report[group]
        for old, key, flags in ((opening_prior, "openingBaselineSha256", dict(opening_prior=True)),
                                (read_only_prior, "priorOpeningsSha256", dict(read_only_prior=True))):
            if old:
                before = replay(old, root, group, data, rows, native, **flags)
                require(before["implicit"]["reportsSha256"] == current[key]
                        and before["requirementsSha256"] == current["priorRequirementsSha256"]
                        and all(before[k]["reportsSha256"] == current[k]["priorReportsSha256"]
                                for k in ("readOnly", "readOnlyPortals"))
                        and all(before[k] == current[k] for k in (*PHASES, "duplicate", "syntaxSha256")),
                        ("prior replay", old, group))
        print(group, current["conditionalOpenings"], "conditional openings",
              {k: current[k]["counts"] for k in (*PHASES, "readOnly")}, flush=True)
    controls = routine_controls(args.binary, root, closed, rows[MISSING], args.compact_prior_binary, opening_prior)
    controls.update(native=routine_native, nativeChecks=16 + 2 * len(ALTERNATIVES))
    contexts = opening_controls(args.binary, root, schema, rows[0], registry, opening_prior)
    protected = guard_controls(args.binary, root, schema, guards, guarded, extra, read_only_prior)
    require(binary == digest(args.binary) and pg == digest(args.local_bin / "postgres")
            and (not previous or previous == digest(args.compact_prior_binary))
            and (not read_only_prior or digest(read_only_prior) == READ_ONLY_PRIOR)
            and (not prior_sha or prior_sha == digest(args.prior_binary)), "Binary changed")
    size = len(rows)
    opened = sum(a["state"] == "00000" for phase in PHASES for a in native[phase])
    return dict(serverVersion=160015, postgresCommit=COMMIT, binarySha256=binary, postgresSha256=pg,
                driverSha256=digest(Path(__file__)), inventorySha256=INPUT_SHA, formsSha256=FORMS,
                priorBinarySha256=PRIOR_BINARY, priorReportsSha256=PRIOR_REPORTS, retainedSha256=RETAINED,
                openingPriorSha256=OPENING_PRIOR, replayedPriorSha256=prior_sha, openingIndices=OPENINGS,
                readOnlyPriorSha256=READ_ONLY_PRIOR, replayedReadOnlyPrior=bool(read_only_prior),
                readOnlyAdditions=sorted(READ_ONLY_ADDITIONS), readOnlyControls=protected,
                statements=size, nativeSha256=NATIVE, nativeChecks=6 * size + duplicates["duplicateAttempts"],
                nativeStates={phase: Counter(a["state"] for a in data) for phase, data in native.items()},
                nativeDuplicate=duplicates, typedForms=20 * size + 4 * len(OPENINGS),
                directAssuranceChecks=16 * size + 8 + 8 * len(OPENINGS)
                    + sum(v["additionalDirectChecks"] for v in report.values()),
                closeAssuranceChecks=4 * opened,
                compactPriorBinarySha256=previous, routineControls=controls, openingControls=contexts,
                index=[[i, *r["locations"][0][:2], sha(r["sql"]), native["active"][i]["state"],
                        native["idle"][i]["state"]] for i, r in enumerate(rows)], **report)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--read-only-prior-binary", type=Path, help="also replay the conditional opening baseline")
    parser.add_argument("--compact-prior-binary", type=Path)
    parser.add_argument("--vendored-report", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(args, Path(tmp))
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
