#!/usr/bin/env python3
"""Compare PL/pgSQL registration, static body checks and first calls on nine supplied tables."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_language_routines_cli import PROC_ROW, SNAPSHOT_SQL
from check_plpgsql_catalog_bodies_cli import DECLARATIONS
from check_plpgsql_catalog_commands_cli import NAMESPACE
from check_plpgsql_creation_actions_cli import previous
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import INPUT, INPUT_SHA
from check_sql_polymorphic_families_cli import assurance

# Stable indices in the 572 non-SELECTs and original line ranges.
SOURCES = {334: (2020, 8), 335: (2030, 8), 336: (2041, 7), 337: (2053, 11), 338: (2067, 12),
           339: (2291, 8), 340: (2711, 14), 341: (2728, 14), 342: (2745, 14), 343: (2762, 14),
           344: (2779, 15), 345: (3881, 9), 346: (3893, 10), 347: (3906, 10), 469: (224, 16)}
FORMS = "ba267baffae782c8dd7b64768b0328fa3ead7b222b5c2e62fe3ce4ecdc5982f1"
NATIVE = "6f94b8f0742d17d4593dc9ce10f611673ad8b8e163e08e3935652a3d86655683"
BEFORE = "6fa7b4917dd04edb730fe5fa4feb24841d9c12843f07d9b1717f33393f105135"
RETAINED = "6210a8d880dbbe64dac2dc9704c08477f24ceae5fe342163e424190e75e8bf67"
# After FETCH, the compact creation judgment still awaited languageRoutineState.
REGISTRATION_PRIOR = "641d0b54899a66ee1c4cc1c897224485def2709671c36f0e8987a203e833a4d4"
REGISTERED = "2cdf60003d365cb7f53218c1eab06835e031de81f8b8d4194737ffb257e85dd6"
BOUNDARIES = "5eb8e78b4eba33339964e06eef222a8e7945ef87947daf9b9c9c83766f54c9dd"
NEW = {337, 338, "no-formals", "refcursor", "count-column", "maximum", "minimum", "above", "below",
       "null", "no-row", "offset-count"}
DEFER = {"not-null"}
SMALL = ("maximum", "minimum", "above", "below", "null", "no-row")
EXTRA = {"small-" + k for k in SMALL} | {"small-second"}
ASSIGNMENTS = {"two-slots", "smallint", "into"} | EXTRA
ASSIGNMENT_FORMS = "200d5de15c2fe5e9dd55208900c7917eda8bdd0e1ddecbbd97888f76e28aa7bd"
ASSIGNMENT_NATIVE = "47b2c26130c70d524b4594d3bb621b196f7d64928a6f7afa1843cfa748dd1037"
ASSIGNMENT_PRIOR = "f1243f5fad1a11ff269ee32d4182fde59fdaa3a717dd7c0aebed93a8b2716673"
CASTS = [(21, "a", "f", 714, "20", 21), (23, "a", "f", 480, "20", 23)]
CREATE_ERRORS = {334: "42601", 335: "42601", "constant": "22005", "many": "0A000"}
BODY_ERRORS = {334: "plpgsql_cursor_arguments", 335: "plpgsql_cursor_arguments", 345: "postgresql.42702",
               "constant": "plpgsql_constant", "many": "plpgsql_cursor_multifetch", "unknown": "column_binding"}
CALL_ERRORS = {336: "22012", 341: "55000", 345: "42702", "unknown": "42703", "not-null": "22004",
               "above": "22003", "below": "22003", "small-above": "22003", "small-below": "22003",
               "small-second": "22003"}
SEED = {337: ("00000", 2), 338: ("00000", 3), "offset-count": ("22003", None), "small-no-row": ("00000", 1)}


def samples(extended=False):
    fixtures = ROOT / "fixtures/statement_families/sources/postgres/src/test/regress/sql"
    rows = {}
    for label, (line, size) in SOURCES.items():
        lines = (fixtures / ("select_parallel.sql" if label == 469 else "plpgsql.sql")).read_text().splitlines()
        rows[label] = "\n".join(lines[line-1:line-1+size])
    base = rows[337]
    projection = "count(*) from tenk1 where thousand = p1 and tenthous = p2"
    for label, expr in (("maximum", "2147483647::bigint"), ("minimum", "(-2147483648)::bigint"),
                        ("above", "2147483648::bigint"), ("below", "(-2147483649)::bigint"),
                        ("null", "NULL::bigint")):
        rows[label] = base.replace(projection, expr)
    rows["no-formals"] = (base.replace("(p1 int, p2 int)", "").replace("thousand = p1", "thousand = 77")
                          .replace("tenthous = p2", "tenthous = 42").replace("(77 -- test\n  , 42)", ""))
    rows["count-column"] = base.replace("count(*)", "count(thousand)")
    rows["offset-count"] = base.replace("count(*)", "count(*) + 2147483647")
    rows["no-row"] = base.replace("count(*)", "1::bigint")
    rows["not-null"] = rows["no-row"].replace("n int4;", "n int4 not null := 0;")
    rows["constant"] = base.replace("n int4;", "n constant int4 := 0;")
    rows["smallint"] = base.replace("int4", "int2")
    rows["bigint"] = base.replace("int4", "bigint")
    rows["two-slots"] = (base.replace("count(*)", "count(*), count(*)")
                         .replace("n int4;", "n int4; m int4;").replace("into n;", "into n,m;"))
    rows["many"] = base.replace("fetch c1", "fetch all from c1")
    rows["unknown"] = base.replace("thousand = p1", "missing_column = p1")
    head = "create function namedparmcursor_test8() returns int4 as $$\n"
    tail = "return n;\nend $$ language plpgsql;"
    rows["refcursor"] = (head + "declare c1 refcursor; n int4;\nbegin open c1 for select count(*) from tenk1; "
                        "fetch c1 into n; " + tail)
    rows["into"] = head + "declare n int4;\nbegin select count(*) into n from tenk1; " + tail
    if extended:
        for k in SMALL:
            rows["small-" + k] = (rows[k].replace("int4", "int2").replace("2147483647", "32767")
                                  .replace("2147483648", "32768").replace("2147483649", "32769"))
        # Only the second destination overflows. A check of the returned
        # variable n alone would miss the error at FETCH.
        rows["small-second"] = (rows["two-slots"].replace("m int4;", "m int2;")
                                .replace("count(*), " + projection, "1::bigint, 32768::bigint"))
    return rows


def syntax(binary, path, rows):
    items = typed(binary, path, list(rows.values()))
    printed = typed(binary, path, [x["canonical"] for x in items])
    for label, a, b in zip(rows, items, printed, strict=True):
        require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"], ("round trip", label))
    forms = [[k, rows[k], doc["canonical"], doc["ast"]] for k, doc in zip(rows, items, strict=True)]
    require(fingerprint([r for r in forms if r[0] not in EXTRA]) == FORMS, "Prior PL/pgSQL syntax changed")
    if EXTRA.intersection(rows):
        require(fingerprint(forms) == ASSIGNMENT_FORMS, ("Unreviewed assignment syntax", fingerprint(forms)))
    return [[a["static"], b["static"]] for a, b in zip(items, printed, strict=True)], [x["canonical"] for x in items]


def catalog(db, schema, names):
    db.execute("SET search_path=public")
    casts = db.execute("""SELECT c.casttarget,c.castcontext,c.castmethod,c.castfunc,p.proargtypes::text,p.prorettype
        FROM pg_catalog.pg_cast c JOIN pg_catalog.pg_proc p ON p.oid=c.castfunc
        WHERE c.castsource='bigint'::regtype AND c.casttarget IN ('smallint'::regtype,'integer'::regtype)
          AND p.pronamespace='pg_catalog'::regnamespace ORDER BY c.casttarget""").fetchall()
    require(casts == CASTS, ("Expected stock bigint assignment functions for int2 and int4", casts))
    for table in schema["tables"]:
        cols = ", ".join(c["name"] + " " + c["type"] for c in table["columns"])
        db.execute("CREATE TABLE " + table["name"] + "(" + cols + ")")
    state = db.execute(SNAPSHOT_SQL.format(existing="p.proname = ANY(%s)"), (sorted(set(names)),)).fetchone()[0]
    require(state["checkFunctionBodies"] and state["existing"] == [] and state["creationSchema"] == "public",
            "Stock PL/pgSQL validator and unused names required")
    state.update(closedLanguages=["sql", "plpgsql"], closedRoutines=sorted(set(names)), absentInternal=[],
                 absentLibraries=[], libraries=state["libraries"] or [])
    query = DECLARATIONS.replace("AND c.relname IN ('hslot','found_test_tbl','rngfunc')", "")
    state["declarationRelations"] = [dict(schema=ns, name=name, rowType=oid, columns=columns)
                                     for ns, name, oid, columns in db.execute(query)]
    namespace = db.execute(NAMESPACE).fetchone()[0]
    require(len(namespace["relations"]) == len(state["declarationRelations"]) == 9, "Changed declarations")
    require(state["searchPath"] == ["pg_catalog", "public"] and "public" in state["createSchemas"]
            and any(t["name"] == "plpgsql" and t["usage"] and t["trusted"]
                    and t["validator"] == state["plpgsqlValidator"] for t in state["languages"]),
            "Expected trusted PL/pgSQL and CREATE in public")
    return dict(schema, tableNamespace=namespace, languageRoutineState=state)


def invoke(db, label, name, sql, seed=False):
    import psycopg
    reg = None
    stage = "create"
    try:
        with db.transaction(force_rollback=True):
            db.execute("SET LOCAL statement_timeout='3s'")
            if seed:
                db.execute("""INSERT INTO tenk1(thousand,tenthous,four) VALUES
                    (77,42,0),(77,42,1),(1,1006,2),(1,1006,2),(1,1006,2),(1,1006,3)""")
            db.execute(sql, prepare=False)
            reg = db.execute(PROC_ROW + " WHERE n.nspname='public' AND p.proname=%s", (name,)).fetchone()[0]
            stage = "call"
            arg = "1" if label in (338, 339) else ""
            result = db.execute(f"SELECT * FROM public.{name}({arg})", prepare=False)
            if label == 469:
                # This function returns EXPLAIN ANALYZE text. Plan details are cluster-specific.
                lines = result.fetchall()
                require(lines and all(len(row) == 1 and isinstance(row[0], str) for row in lines), lines)
                values = "text plan"
            else:
                values = [list(row) for row in result.fetchall()]
            obs = ["00000", "00000", values]
    except psycopg.Error as exc:
        if exc.sqlstate in ("22003", "22004"):
            require(stage == "call" and "at FETCH" in (exc.diag.context or ""), (label, exc.diag.context))
        obs = [exc.sqlstate, None, None] if stage == "create" else ["00000", exc.sqlstate, None]
    require(db.execute("SELECT count(*) FROM pg_proc WHERE pronamespace='public'::regnamespace").fetchone() == (0,)
            and db.execute("SELECT count(*) FROM tenk1").fetchone() == (0,), "Registration or data leaked")
    return reg, obs


def reference(bins, schema, rows, printed, *, ordinary=False):
    names = [re.search(r"function (\w+)\(", q)[1] for q in rows.values()]
    answers, registration = [], {}
    with local_cluster(bins) as db:
        if ordinary:
            db.execute("CREATE ROLE test_plpgsql_author NOSUPERUSER NOINHERIT NOCREATEDB NOCREATEROLE")
            db.execute("GRANT USAGE, CREATE ON SCHEMA public TO test_plpgsql_author")
            db.execute("SET ROLE test_plpgsql_author")
        full = catalog(db, schema, names)
        if ordinary:
            require(not full["languageRoutineState"]["superuser"], "Expected an ordinary creator")
        for (label, sql), canonical, name in zip(rows.items(), printed, names, strict=True):
            pair = (sql, canonical)
            first, second = [invoke(db, label, name, q) for q in pair]
            registration[label] = [first[0], second[0]]
            if ordinary:
                require(all(reg is None or reg["owner"] == "test_plpgsql_author" for reg in registration[label]),
                        ("unexpected owner", label))
            state = CREATE_ERRORS.get(label, "00000")
            call = CALL_ERRORS.get(label, "00000") if state == "00000" else None
            require(first[1] == second[1] and first[1][:2] == [state, call], (label, first[1], second[1]))
            seeded = None
            if label in SEED:
                error, value = SEED[label]
                seeded = ["00000", error, [[value]] if error == "00000" else None]
                for q, reg in zip(pair, registration[label], strict=True):
                    require(invoke(db, label, name, q, True) == (reg, seeded), ("seeded", label))
            answers.append([label, first[1], seeded])
    require(fingerprint([row for row in answers if row[0] not in EXTRA]) == NATIVE, "Prior first calls changed")
    require(fingerprint(answers) == ASSIGNMENT_NATIVE, ("Changed first calls", fingerprint(answers), answers))
    return full, registration, answers


def split(doc, direct_closed=False):
    # The single-command interface promotes the body when the language
    # catalog is absent. Typed scripts keep creation as the outer report.
    require(("creationAssurance" in doc) == direct_closed and ("bodyAssurance" in doc) != direct_closed,
            ("wrong registration or body scope", direct_closed, doc))
    if direct_closed:
        return doc["creationAssurance"], {k: v for k, v in doc.items() if k != "creationAssurance"}
    return {k: v for k, v in doc.items() if k != "bodyAssurance"}, doc["bodyAssurance"]


def checked(doc):
    result = dict(doc, assurance="executable")
    if doc["status"] == "valid":
        result.update(status="checked", evidence="checker-acceptance", typePrecision="family")
    elif doc["status"] == "invalid":
        result["status"] = "rejected"
    return result


def verify(doc, stage, status, code):
    profile = "language-routines" if stage == "creation" else "routine-body"
    require(doc["stage"] == "plpgsql-" + stage and doc["profile"] == "sqlean-pg16-" + profile + "-v0.1"
            and doc["assurance"] == "declarative" and doc["status"] == status
            and doc.get("diagnostic", {}).get("code") == code, (stage, status, code, doc))
    if status == "valid":
        require(doc["outputColumns"] == doc["outputCollations"] == [] and doc["typePrecision"] == "exact"
                and doc["evidence"] == "declarative-derivation" and doc["externalConditions"], doc)
        if stage == "body":
            require(any("execution" in text for text in doc["externalConditions"]), doc)
    else:
        require(doc["evidence"] == "none" and not doc.keys() & {"outputColumns", "outputRoutine"}, doc)


def compiled(label, proc, state):
    """Resolve each application row identity against this installation, never a pinned OID."""
    result = proc["result"]
    if label in (345, 346, 347):
        relation, = [t for t in state["declarationRelations"] if t["rowType"] == result]
        require((relation["schema"], relation["name"], relation["columns"]) ==
                ("public", "int8_tbl", [["q1", 20], ["q2", 20]]), ("row identity", label, relation))
        result = dict(schema=relation["schema"], name=relation["name"])
    else:
        require(result in (16, 20, 21, 23, 25, 2278), ("unexpected scalar result", label, result))
    return dict(schema=proc["schema"], name=proc["name"], kind=proc["kind"],
                args=proc["args"], result=result, set=proc["setResult"])


def boundaries(binary, root, closed, rows, printed):
    """Hold the exact paired reports around a compiler refusal, a scalar and a row result."""
    tables, registry = closed["tables"], closed["routineRegistry"]
    extra = "CREATE FUNCTION public.extra_fn() RETURNS int LANGUAGE sql AS $$SELECT 1$$"
    cases = {
        "bare": dict(tables=tables),
        "empty": dict(closed, tables=[]),
        "path": dict(closed, routineRegistry=dict(registry, searchPath=["other"])),
        "occupied": dict(closed, routineRegistry=dict(registry, definitions=[extra])),
        "drop": dict(closed, routineRegistry=dict(registry, dropConditions=dict(mayDropAll=True, noDependents=True))),
        "extra": dict(closed, extra=True),
        "hidden": dict(closed, tables=[dict(tables[0], schema="public", exposeUnqualified=False), *tables[1:]]),
        "array": dict(closed, tables=tables + [dict(tables[0], name="_int8_tbl")]),
        "no-row": dict(closed, tables=[t for t in tables if t["name"] != "int8_tbl"]),
    }
    canonical = dict(zip(rows, printed, strict=True))
    receipts = []
    for name, env in cases.items():
        labels = (345,) if name == "no-row" else (334, 337, 345)
        forms = [text for key in labels for text in (rows[key], canonical[key])]
        path = root / "boundary.json"
        path.write_text(json.dumps(env))
        for text, doc in zip(forms, typed(binary, path, forms), strict=True):
            creation, body = split(doc["static"])
            require(creation == previous(creation), ("boundary", name, text, creation))
            receipts.append([name, text, creation, body])
    require(fingerprint(receipts) == BOUNDARIES, ("boundary reports changed", fingerprint(receipts)))
    return receipts


def replay(binary, root, rows, full, registration, prior=False, direct=True, reviewed=None,
           registration_prior=False, assignment_prior=False):
    body_reports = {}
    receipts = []
    for mode, schema in (("closed", {k: full[k] for k in ("tables", "routineRegistry")}), ("full", full)):
        path = root / "schema.json"
        path.write_text(json.dumps(schema))
        docs, printed = reviewed if reviewed and mode == "closed" else syntax(binary, path, rows)
        for (label, sql), canonical, pair in zip(rows.items(), printed, docs, strict=True):
            for text, doc, proc in zip((sql, canonical), pair, registration[label], strict=True):
                creation, body = split(doc)
                if mode == "closed" and (prior or registration_prior):
                    verify(creation, "creation", "unsupported", "plpgsql.creation_catalog")
                elif label in CREATE_ERRORS:
                    verify(creation, "creation", "invalid", "postgresql." + CREATE_ERRORS[label])
                    require(proc is None and "routineCompilation" not in creation, (label, creation))
                else:
                    verify(creation, "creation", "valid", None)
                    if mode == "full":
                        require(creation["outputRoutine"] == proc, ("pg_proc row", label, text, proc, creation))
                    else:
                        expected = compiled(label, proc, full["languageRoutineState"])
                        require(creation["routineCompilation"] == expected and "outputRoutine" not in creation,
                                ("compact signature", label, text, expected, creation))
                if label in DEFER or (prior and label in NEW) or (
                        (prior or registration_prior or assignment_prior) and label in ASSIGNMENTS):
                    verify(body, "body", "unsupported", "plpgsql_query_assignment")
                elif label in BODY_ERRORS:
                    verify(body, "body", "invalid", BODY_ERRORS[label])
                else:
                    verify(body, "body", "valid", None)
                    if label in ASSIGNMENTS:
                        require(body == body_reports[337], ("unexpected assignment contract", mode, label, body))
                require(body_reports.setdefault(label, body) == body, ("body drift", mode, label))
                if direct:
                    require(split(assurance(binary, text, "contract", path), mode == "closed") == (creation, body),
                            ("direct contract", label, mode, text))
                    require(split(assurance(binary, text, "checked", path), mode == "closed") ==
                            (checked(creation), checked(body)),
                            ("checked", label, mode, text))
                # Verify each pg_proc row against this server above. Do not pin generated OIDs.
                receipts.append([mode, label, {k: v for k, v in creation.items() if k != "outputRoutine"}, body])
    return receipts, body_reports


def assignment_projection(now, before):
    """Restore just the old assignment gap, including both renderings in both supplied environments."""
    pending = dict(assurance="declarative", evidence="none", status="unsupported",
                   profile="sqlean-pg16-routine-body-v0.1", stage="plpgsql-body",
                   diagnostic=dict(code="plpgsql_query_assignment",
                                   message="Query column needs another PL/pgSQL assignment conversion"))
    prior = [[mode, k, c, pending if k in ASSIGNMENTS else b] for mode, k, c, b in now]
    require(fingerprint(prior) == ASSIGNMENT_PRIOR, ("changed pre-assignment reports", fingerprint(prior)))
    changed = Counter((a[0], a[1]) for a, b in zip(now, prior, strict=True) if a != b)
    expected = Counter() if before else Counter({(m, k): 2 for m in ("closed", "full") for k in ASSIGNMENTS})
    require(changed == expected, ("unexpected assignment changes", changed))
    return prior


def check_registration_change(now, assignment_prior):
    """The compact compiler and the full catalog must agree on the same stored definition."""
    closed = [entry for entry in now if entry[0] == "closed"]
    full = [entry for entry in now if entry[0] == "full"]
    conditions = closed[0][2]["externalConditions"]
    require(isinstance(conditions, list) and conditions and all(isinstance(c, str) and c for c in conditions),
            "Missing compiler assumptions")
    statuses = {}
    for (_, label, creation, body), (_, key, exact, other) in zip(closed, full, strict=True):
        require((label, body) == (key, other), ("creation/body misalignment", label, key))
        # Both signatures have already been compared with the matching live pg_proc row.
        expected = dict(exact, externalConditions=conditions)
        if label in CREATE_ERRORS:
            expected["refutation"] = "plpgsql-registration"
        metadata = {k: v for k, v in creation.items() if k != "routineCompilation"}
        require(metadata == expected, ("changed compact registration", label, creation, expected))
        statuses[label] = creation["status"]
    # Project the earlier 33 statements without losing either rendering,
    # then restore the missing-catalog report for the pre-registration pins.
    original = [row for row in assignment_prior if row[1] not in EXTRA]
    require(fingerprint(original) == REGISTERED, ("changed registration reports", fingerprint(original)))
    old = [[mode, key, previous(c) if mode == "closed" else c, b] for mode, key, c, b in original]
    require(fingerprint(old) == REGISTRATION_PRIOR, ("changed reports outside registration", fingerprint(old)))
    require(fingerprint([row for row in old if row[1] not in NEW]) == RETAINED, "Unrelated static changes")
    return statuses


def run(args, root):
    binary, postgres, driver = digest(args.binary), digest(args.local_bin / "postgres"), digest(Path(__file__))
    previous_binary = digest(args.assignment_prior_binary) if args.assignment_prior_binary else None
    require(digest(INPUT) == INPUT_SHA, "Changed table inventory")
    closed = dict(json.loads(INPUT.read_bytes())["schema"], routineRegistry=dict(searchPath=["public"], definitions=[]))
    rows = samples(extended=True)
    path = root / "closed.json"
    path.write_text(json.dumps(closed))
    reviewed = syntax(args.binary, path, rows)
    full, registration, answers = reference(args.local_bin, closed, rows, reviewed[1])
    # The full-state baseline includes the bootstrap owner. Exercise the
    # compact profile independently under its actual privilege assumptions.
    ordinary, installed, calls = reference(args.local_bin, closed, rows, reviewed[1], ordinary=True)
    require(calls == answers, "Ordinary role changed native results")
    for label, pair in installed.items():
        for proc, original in zip(pair, registration[label], strict=True):
            if label in CREATE_ERRORS:
                require(proc is None and original is None, ("unexpected registration", label))
            else:
                require(compiled(label, proc, ordinary["languageRoutineState"]) ==
                        compiled(label, original, full["languageRoutineState"]), ("role signature", label))
    if args.prior_binary:
        before, _ = replay(args.prior_binary, root, samples(), full, registration, prior=True, direct=False)
        require(fingerprint(before) == BEFORE, "Changed prior static reports")
    if args.registration_prior_binary:
        prior, _ = replay(args.registration_prior_binary, root, samples(), full, registration,
                          registration_prior=True, direct=False)
        require(fingerprint(prior) == REGISTRATION_PRIOR, "Changed reports before compact registration")
        boundaries(args.registration_prior_binary, root, closed, rows, reviewed[1])
    now, bodies = replay(args.binary, root, rows, full, registration, reviewed=reviewed,
                         assignment_prior=args.before_assignments)
    restored = assignment_projection(now, args.before_assignments)
    if args.assignment_prior_binary:
        prior, _ = replay(args.assignment_prior_binary, root, rows, full, registration,
                          assignment_prior=True, direct=False)
        require(prior == restored and previous_binary == digest(args.assignment_prior_binary),
                "Live prior executable disagrees with the assignment projection")
    registrations = check_registration_change(now, restored)
    held = boundaries(args.binary, root, closed, rows, reviewed[1])
    require(binary == digest(args.binary) and postgres == digest(args.local_bin / "postgres")
            and driver == digest(Path(__file__)), "Changed executable or driver")
    cases = {}
    added = set() if args.before_assignments else ASSIGNMENTS
    for cohort, regression in (("regression", True), ("controls", False)):
        part = [row for row in answers if (row[0] in SOURCES) == regression]
        cases[cohort] = dict(statements=len(part), creation=Counter(c[0] for _, c, _ in part),
                             closedCreation=Counter(registrations[k] for k, _, _ in part),
                             firstUse=Counter(c[1] for _, c, _ in part if c[1]),
                             body=Counter(bodies[k]["status"] for k, _, _ in part),
                             resolved=[k for k, _, _ in part if k in NEW or k in added])
    return dict(serverVersion=160015, postgresCommit=COMMIT, postgresSha256=postgres, binarySha256=binary,
                driverSha256=driver, inventorySha256=INPUT_SHA, formsSha256=ASSIGNMENT_FORMS,
                assignmentPriorBinarySha256=previous_binary, assignmentPriorStaticSha256=ASSIGNMENT_PRIOR,
                beforeAssignments=args.before_assignments, assignmentCasts=CASTS,
                changedAssignments=[k for k in rows if k in added],
                deferredAssignments=sorted(DEFER if added else DEFER | ASSIGNMENTS),
                historical=dict(formsSha256=FORMS, nativeSha256=NATIVE, staticSha256=REGISTERED),
                priorBinarySha256=digest(args.prior_binary) if args.prior_binary else None, priorStaticSha256=BEFORE,
                registrationPriorBinarySha256=(digest(args.registration_prior_binary)
                                               if args.registration_prior_binary else None),
                registrationPriorStaticSha256=REGISTRATION_PRIOR,
                boundaryChecks=len(held), boundarySha256=BOUNDARIES,
                retainedSha256=RETAINED, staticSha256=fingerprint(now), nativeSha256=ASSIGNMENT_NATIVE, outcomes=answers,
                ordinaryRole=dict(nativeSha256=fingerprint(calls), registrationAttempts=2*(len(rows)+len(SEED)),
                                  firstCalls=2*(len(rows)-len(CREATE_ERRORS)+len(SEED))),
                registrationAttempts=2*(len(rows)+len(SEED)), firstCalls=2*(len(rows)-len(CREATE_ERRORS)+len(SEED)),
                directAssuranceChecks=8*len(rows), typedChecks=len(now), **cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path, help="Checkpoint before scalar FETCH coverage")
    parser.add_argument("--registration-prior-binary", type=Path, help="Checkpoint after FETCH before compact registration")
    parser.add_argument("--assignment-prior-binary", type=Path, help="Checkpoint before additional query assignments")
    parser.add_argument("--before-assignments", action="store_true", help="Verify pre-assignment body deferrals")
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(args, Path(tmp))
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("PL/pgSQL registration and FETCH", report["regression"], report["controls"])


if __name__ == "__main__":
    main()
