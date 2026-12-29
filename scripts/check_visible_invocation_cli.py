#!/usr/bin/env python3
"""Check unique visible routine lookup and ordered target lists on supplied registries."""
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_concrete_invocation_cli as single
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

PRIOR_BINARY = "8a8a5cdbcd380c96498a50305ced61648531d22129bdb8c0488294d0213491ef"
INPUTS = "e4422255341a48d70c9e8ab1a731b89e1efea2b3b331edf496dd4b2ced48bf3f"
PRIOR = "8a2de01121600ea18df6b3cb0d482022e2284f86c3cf4387a05003f1bf387391"
NATIVE = "7dc76b3b61c891c1e9cd01aadf5af084cd27cd896f8d1b9ea3eccfcdc62e13d4"
CHECKPOINT = "89eee89a19e8d33612b0c04ac903f2c03fa98dbd099f20e6583b40f03c1c81ba"
CHECKPOINT_REPORTS = "f69770ce3a99f70074dd46dec5a4c8e87e83e1b2e897d1f04a1545ce419bb7eb"
EXTRA = "dcac4115cf2672c1f000dd9c8cf9a2a82e3fc7c359c6250d4275081107912673"
EXTRA_PRIOR = "c3af4ebf0bbb02e58f96fb769590b515b3c89a81e64fc3ad95edcdfd3a813745"
EXTRA_NATIVE = "6947a252bd9507148c06aa3658b40058ae591ce2f823e881a6770d0ca2b0e8eb"


CREATION_INPUTS = "8081fd774fc8665b8f57ef43339b1b7723ba811825dea26703f0f54046df6199"
CREATION_EXTRA_PRIOR = "8e31f49c005e008ba0b328270c64f1886e827d41ddc01c288aa74865188f1e5c"
CREATION_BINARY = "1774aa23ff5143a374d96a178dffdfbad82dae61e6e878868b00e0f2cd5f40f8"
CREATION_PRIOR = "97cf7aa5964a04c9d6632fb26ac23c753108cfd943594c7ada85bea0c4c38829"
CREATION_NATIVE = "54dbe6c3f9e8737ba86bfea87670262cf14c7d46d453a4bc8f77c9d622f0913a"


def helper(name):
    return f"CREATE FUNCTION {name}(x integer) RETURNS integer LANGUAGE sql AS 'SELECT $1'"


def cases(binary, path):
    pairs = single.reviewed(binary, path)
    require(fingerprint(pairs) == single.CALLS, "changed declaration or caller")
    tests = []
    for i, pair in enumerate(pairs):
        query = pair["query"]
        extras = ["unrelated"] if i % 2 == 0 else ["unrelated", "independent"]
        tests.append((pair, "one", query, extras))
        if query.startswith("SELECT ") and "FROM" not in query:
            twice = query + ", " + query[7:]
            tests.extend((pair, "repeated", twice, more) for more in ([], extras))
    for query in ("SELECT test(7) a, public.test(true) b", "SELECT test(), test(NULL)",
                  "SELECT test(NULL), test()", "SELECT test(x => 1), test(1), test(true)"):
        tests.append((pairs[5], "mixed", query, ["independent"]))
    originals = typed(binary, path, [q for _, _, q, _ in tests], None)
    rendered = typed(binary, path, [d["canonical"] for d in originals], None)
    rows = []
    for (pair, family, query, extras), a, b in zip(tests, originals, rendered, strict=True):
        require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"], query)
        defs = [helper(pair["schema"] + "." + name) for name in extras]
        defs[1:1] = pair["registry"]["definitions"]
        rows.append(dict(pair=pair, family=family, source=query, canonical=a["canonical"],
                         extras=extras, registry=dict(pair["registry"], definitions=defs)))
    return rows


def additional(binary, path, rows):
    """Mixed OIDs, independent strictness and error precedence within the new forms."""
    tests = [
        ("packedTypes", "myleast", "SELECT myleast(VARIADIC ARRAY[1,2]), public.myleast(VARIADIC ARRAY[true])"),
        ("packedError", "formarray", "SELECT formarray(1, VARIADIC ARRAY[1]), formarray(1, VARIADIC ARRAY[true])"),
        ("strict", "emit", "SELECT emit(NULL::integer), emit(3)"),
        ("namedError", "test", "SELECT test(x => 1), test(wrong => 2)"),
        ("namedFirst", "test", "SELECT test(wrong => 2), test(NULL)"),
        ("unknownFirst", "test", "SELECT test(NULL), test(wrong => 2)"),
    ]
    originals = typed(binary, path, [q for _, _, q in tests], None)
    rendered = typed(binary, path, [d["canonical"] for d in originals], None)
    more = []
    for (variant, name, query), a, b in zip(tests, originals, rendered, strict=True):
        require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"], query)
        row = next(r for r in rows if r["family"] == "one" and r["pair"]["name"] == name)
        more.append(dict(row, family="mixed", variant=variant, source=query, canonical=a["canonical"]))
    return more


def registration_cases(binary, path, rows):
    base = next(r for r in rows if r["family"] == "one" and r["pair"]["name"] == "emit")
    texts = ["SELECT emit(NULL), emit(3)", "SELECT emit(), emit(NULL)",
             "SELECT emit(3), emit(NULL::integer), public.emit(TRUE)", "SELECT emit(3, 4)"]
    calls = typed(binary, path, texts, None)
    canonical = typed(binary, path, [d["canonical"] for d in calls], None)
    cases = []
    for q, original, other in zip(texts, calls, canonical, strict=True):
        require(original["canonical"] == other["canonical"] and original["ast"] == other["ast"], q)
        cases.append(dict(base, family="mixed", source=q, canonical=original["canonical"]))
    return cases


def context(row, spelling):
    return dict(tables=[], routineNamedCall=row[spelling], routineRegistry=row["registry"])


def observe(db, row, spelling, capture=None, stored=False):
    """Only the SHA-reviewed installations and callers run, each in a separate rollback."""
    import psycopg
    from psycopg import sql
    pair = row["pair"]
    ns = pair["schema"]
    with db.transaction(force_rollback=True):
        if ns != "public":
            db.execute(sql.SQL("CREATE SCHEMA {}").format(sql.Identifier(ns)))
        if stored:
            spelling = "source"
            definition, = pair["registry"]["definitions"]
            require(definition in row["registry"]["definitions"], row)
        else:
            definition = pair[spelling]
        ddl = db.execute(definition, prepare=True)
        if capture is not None:
            require(ddl.statusmessage == "CREATE FUNCTION", definition)
            capture.update(registration_snapshot(db, row))
        for name in row["extras"]:
            db.execute(helper(ns + "." + name), prepare=True)
        db.execute(sql.SQL("SET LOCAL search_path TO pg_catalog, {}").format(sql.Identifier(ns)))
        path, = db.execute("SELECT current_schemas(true)").fetchone()
        require(path == row["registry"]["searchPath"], path)
        names = [pair["name"], *row["extras"]]
        visible = db.execute("""
            SELECT n.nspname, p.proname FROM pg_proc p JOIN pg_namespace n ON n.oid=p.pronamespace
            WHERE n.nspname=ANY(current_schemas(true)) AND p.proname=ANY(%s)
            AND pg_function_is_visible(p.oid)""", (names,)).fetchall()
        require(sorted(visible) == sorted((ns, name) for name in names), (visible, names))
        try:
            cur = db.execute(row[spelling], prepare=True)
            result = cur.pgresult
            values = [[result.get_value(i, j) for j in range(result.nfields)] for i in range(result.ntuples)]
            return dict(sqlstate="00000", columns=[(c.name, c.type_code) for c in cur.description],
                        rows=[[cell.decode() if cell is not None else None for cell in line] for line in values])
        except psycopg.Error as err:
            require((err.sqlstate == "42P01" and "sqlean_missing_relation" in str(err)) or
                    (row["family"] == "mixed" and err.sqlstate in ("42804", "42883")), (row, err))
            return dict(sqlstate=err.sqlstate)


def native(bins, rows):
    results, installed = [], {}
    with local_cluster(bins) as db:
        for index, row in enumerate(rows):
            if row["pair"]["name"] == "emit":
                snapshots = [{}, {}, {}]
                left, right, stored = (observe(db, row, spelling, capture, spelling == "stored")
                    for spelling, capture in zip(("source", "canonical", "stored"), snapshots, strict=True))
                first, second, third = snapshots
                require(left == right == stored and second == third and
                        dict(first, outputRoutine=dict(first["outputRoutine"],
                             source=second["outputRoutine"]["source"])) == second, (row, snapshots))
                installed[index] = snapshots[:2]
            else:
                left, right = (observe(db, row, spelling) for spelling in ("source", "canonical"))
            require(left == right, ("changed native result", row, left, right))
            results.append(left)
    require(fingerprint([o for r, o in zip(rows, results, strict=True) if r["family"] == "one"])
            == single.NATIVE, "unrelated installation changed a native result")
    return results, installed


def registration_snapshot(db, row):
    from check_language_routines_cli import PROC_ROW
    pair = row["pair"]
    (record,), = db.execute(PROC_ROW + " WHERE n.nspname=%s AND p.proname=%s",
                            (pair["schema"], pair["name"])).fetchall()
    validator, enabled, path = db.execute("""
        SELECT lanvalidator, current_setting('check_function_bodies')::bool, current_schemas(true)
        FROM pg_language WHERE oid=%s AND lanname='plpgsql'""", (record["language"],)).fetchone()
    require(enabled and validator != 0 and path == ["pg_catalog", "public"], (enabled, validator, path))
    return dict(outputRoutine=record, validatorOid=validator, creationPath=path)


def pending(docs):
    for doc in docs:
        body = single.body(doc)
        require(body["status"] == "unsupported" and body["diagnostic"]["code"] == "routine_named_call"
                and not {"targetList", "routineLookup", "namedCall", "concreteInvocation"}.intersection(body), doc)


def pending_direct(binary, path, pair, docs):
    from check_sql_polymorphic_families_cli import assurance
    for spelling, doc in zip(("source", "canonical"), docs, strict=True):
        for tier, mode in (("contract", "declarative"), ("checked", "executable")):
            expected = dict(single.body(doc), assurance=mode)
            if "bodyAssurance" in doc:
                creation = {k: v for k, v in doc.items() if k != "bodyAssurance"}
                require(creation["diagnostic"]["code"] == "plpgsql.creation_catalog", creation)
                expected["creationAssurance"] = dict(creation, assurance=mode)
            got = assurance(binary, pair[spelling], tier, path)
            require(got == expected, (pair, tier, got, expected))


def verify_lookup(row, decision, caller):
    pair = row["pair"]
    path = row["registry"]["searchPath"]
    expected = dict(suppliedPath=path, caller=caller, candidateCount=1)
    if row["extras"]:
        expected.update(otherRoutineNames=row["extras"])
    lookup = decision["routineLookup"]
    require(decision["concreteInvocation"] == expected and
            (lookup["searchPath"], lookup["schema"], lookup["name"]) == (path, pair["schema"], pair["name"]),
            (row, decision))


def verify_single(binary, path, row, spelling, body, outcome):
    pair = row["pair"]
    query = row[spelling]
    verify_lookup(row, body, query)
    # Reuse the independent singleton check for all binding, descriptor and body fields.
    singleton = single.body(single.both(binary, path, pair,
        dict(tables=[], routineRegistry=pair["registry"], routineNamedCall=query))[0])
    normalized = deepcopy(body)
    del normalized["concreteInvocation"]["otherRoutineNames"]
    normalized["externalConditions"][0] = singleton["externalConditions"][0]
    require(normalized == singleton, ("unrelated function changed the selected call", pair, body, singleton))
    selected = single.both(binary, path, pair, dict(tables=[], routineNamedCall=pair["qualified"]))[0]
    vector = single.both(binary, path, pair, pair["vector"])[0]
    single.compare(pair, singleton, selected, vector, outcome, query, pair["registry"])


def verify_targets(row, body, result, previous):
    report = body["targetList"]
    targets = report["targets"]
    variant = row.get("variant")
    require(len(targets) == (3 if previous == "namedTarget" else 2), report)
    for target in targets:
        caller = target["concreteInvocation"]["caller"]
        verify_lookup(row, target, caller)
        if row["family"] == "repeated":
            require(caller == row["pair"]["queryCanonical"] and
                    target["namedCall"]["inputTypes"] == row["pair"]["vector"]["routineInvocationTypes"], target)
    bindings = [t["namedCall"] for t in targets]
    if previous == "variadic" or variant in ("packedTypes", "packedError"):
        require(all(b["variadic"] == "explicit" for b in bindings) and
                any("already packed" in text for text in body["externalConditions"]), body)
    if result["sqlstate"] == "42P01":
        require(previous == "multipleBodyFailures" and body["status"] == "invalid"
                and body["diagnostic"]["code"] == "relation_binding"
                and "sqlean_missing_relation" in body["diagnostic"]["message"]
                and report["stage"] == "bodies" and targets[0] == targets[1]
                and all(b["stage"] == "bound" and not t["strictSkip"]
                        for b, t in zip(bindings, targets, strict=True)), (result, body))
        return
    if result["sqlstate"] != "00000":
        errors = [b.get("sqlstate") for b in bindings]
        if variant in ("packedError", "namedError"):
            require(errors == [None, "42883"] and bindings[0]["stage"] == "bound", body)
        else:
            require(set(errors) == {"42804", "42883"} and errors[0] == result["sqlstate"], body)
        require(body["status"] == "invalid" and body["diagnostic"]["code"] == "postgresql." + result["sqlstate"]
                and report["stage"] == "arguments", (result, body))
        return
    expected_skips = [True, False] if variant == "strict" else [False] * len(targets)
    require(body["status"] == "valid" and report["stage"] == "bodies" and
            all(b["stage"] == "bound" for b in bindings)
            and [t["strictSkip"] for t in targets] == expected_skips, body)
    oids = {"integer": 23, "integer[]": 1007, "boolean": 16, "text": 25, "record": 2249,
            "int4range": 3904, "int4multirange": 4451}
    cols = [t["selectedCall"] for t in targets]
    require([(c["name"], oids[c["type"]]) for c in cols] == result["columns"], (cols, result))
    if row["family"] == "mixed":
        if variant == "packedTypes":
            types = [["integer[]"], ["boolean[]"]]
        elif variant == "strict":
            types = [["integer"], ["integer"]]
            require(result["rows"] == [[None, "f"]], result)
        elif previous == "namedTarget":
            types = [["integer"], ["integer"], ["boolean"]]
            require(all(b["positions"] == [0] for b in bindings), bindings)
        else:
            types = [["integer"], ["boolean"]]
        require([b["inputTypes"] for b in bindings] == types, report)


def previous_boundary(row, outcome):
    """Identify the exact 17 earlier deferrals in the pinned 85-case replay."""
    if row["family"] == "repeated":
        if "VARIADIC" in row["source"]:
            return "variadic"
        if "LANGUAGE plpgsql" in row["pair"]["source"]:
            return "plpgsql"
        if outcome["sqlstate"] == "42P01":
            return "multipleBodyFailures"
    if row["family"] == "mixed" and "=>" in row["source"]:
        return "namedTarget"


def controls(binary, path, row):
    pair = row["pair"]
    ctx = context(row, "source")
    reg = row["registry"]
    defs = reg["definitions"]
    variants = [dict(ctx, routineRegistry=dict(reg, definitions=[*defs, other])) for other in
                (helper("public.test"), helper("shadow.test"), helper("public.abs"),
                 helper("public.unrelated"), helper("pg_catalog.extra_fn"))]
    variants.extend([dict(ctx, routineRegistry=dict(reg, searchPath=search)) for search in
                     (["public", "pg_catalog"], ["shadow", "public"])])
    variants.extend(dict(ctx, routineNamedCall=q) for q in (
        "SELECT test(unrelated(1))", "SELECT test(1), test(unrelated(2))",
        "SELECT test(1), unrelated(2)", "SELECT test(1), test(2) LIMIT 0",
        "SELECT test(1), test(2); SELECT 3"))
    variants.extend([dict(ctx, routineInvocationTypes=["integer"]), dict(ctx, rawModeVariables=[])])
    for variant in variants:
        docs = single.both(binary, path, pair, variant)
        pending(docs)
        pending_direct(binary, path, pair, docs)
    return len(variants)


def validate_registration(binary, path, row, docs, rich, installed, result):
    """Both assurance levels expose independent creation and invocation judgments."""
    from check_sql_polymorphic_families_cli import assurance
    original, = typed(binary, path, [row["source"]], None)
    count = len(original["ast"]["query"]["query"]["body"]["select"]["items"])
    previous = []
    for form, doc, old, observation in zip(("source", "canonical"), docs, rich, installed, strict=True):
        body = doc["bodyAssurance"]
        creation = {k: v for k, v in doc.items() if k != "bodyAssurance"}
        previous.append(dict(old, bodyAssurance=body))
        require(old["status"] == "unsupported" and old["diagnostic"]["code"] == "plpgsql.creation_catalog"
                and creation["priorDiagnostic"] == old["diagnostic"] and creation["status"] == "valid"
                and creation["stage"] == "plpgsql-creation" and creation["typePrecision"] == "exact"
                and creation["evidence"] == "declarative-derivation" and "diagnostic" not in creation
                and creation["outputRoutine"] == observation["outputRoutine"], (doc, old, observation))
        attrs = creation["registryRegistration"]
        targets = body["targetList"]["targets"] if "targetList" in body else [body]
        require(len(targets) == count, ("missing target", row, doc))
        expected = dict(site="public", schema=row["pair"]["schema"], name=row["pair"]["name"],
                        compiled=True, registryCompiled=True, validatorOid=observation["validatorOid"],
                        creationPath=observation["creationPath"], callerPath=row["registry"]["searchPath"],
                        candidateCount=1, targetCount=count, otherRoutineNames=row["extras"])
        require(attrs == expected and all(t["concreteInvocation"]["candidateCount"] == 1 for t in targets),
                (expected, doc))
        conditions = " ".join(creation["externalConditions"])
        require(all(t in conditions for t in ("16.15", "sqlean_test", "check_function_bodies on",
                "initially empty", "After creation", "caller is checked separately")), creation)
        if result["sqlstate"] == "00000":
            require(body["status"] == "valid" and result["columns"] == [(attrs["name"], 16)] * count, doc)
            if count > 1:
                require(body["targetList"]["stage"] == "bodies" and
                        result["rows"] == [[None if t["strictSkip"] else "f" for t in targets]], (doc, result))
        else:
            require(body["status"] == "invalid" and body["diagnostic"]["code"] == "postgresql." + result["sqlstate"]
                    and targets[0]["namedCall"]["sqlstate"] == result["sqlstate"], (doc, result))
        checked = dict(body, assurance="executable", status="rejected")
        if body["status"] == "valid":
            checked.update(status="checked", evidence="checker-acceptance", typePrecision="family")
        registered = dict(creation, assurance="executable", status="checked",
                          typePrecision="family", evidence="checker-acceptance")
        for tier, expected in (("contract", dict(body, creationAssurance=creation)),
                               ("checked", dict(checked, creationAssurance=registered))):
            got = assurance(binary, row["pair"][form], tier, path)
            require(got == expected, ("registration framing", tier, got, expected))
    return previous


def registration_controls(binary, path, row):
    pair = row["pair"]
    reg = row["registry"]
    ctx = context(row, "source")
    ddl, = pair["registry"]["definitions"]
    variants = [dict(ctx, routineRegistry=dict(reg, definitions=defs)) for defs in
                ([ddl, ddl], [ddl, helper("public.emit")], [ddl, helper("public.abs")],
                 [ddl.replace("RETURN FALSE", "RETURN TRUE")], [ddl.replace(" STRICT ", " ")])]
    variants.extend((dict(ctx, routineRegistry=dict(reg, searchPath=["public", "pg_catalog"])),
                     dict(ctx, routineNamedCall=row["source"] + " LIMIT 1"),
                     dict(ctx, routineInvocationTypes=["integer"])))
    for variant in variants:
        docs = single.both(binary, path, pair, variant)
        pending(docs)
        require(all(d["status"] == "unsupported" and d["diagnostic"]["code"] == "plpgsql.creation_catalog"
                    and "registryRegistration" not in d for d in docs), docs)
        pending_direct(binary, path, pair, docs)
    # A helper outside the creation schema cannot satisfy this installation rule.
    # Its unrelated name still permits the prior caller judgment.
    separate = dict(ctx, routineRegistry=dict(reg, definitions=[ddl, helper("other.unrelated")]))
    docs = single.both(binary, path, pair, separate)
    require(all(d["status"] == "unsupported" and d["diagnostic"]["code"] == "plpgsql.creation_catalog"
                and d["bodyAssurance"]["status"] == "valid" for d in docs), docs)
    single.direct(binary, path, pair, docs)
    return len(variants) + 1


def run(args, path):
    binary = args.binary.resolve()
    before = digest(binary)
    rows = cases(binary, path)
    require(fingerprint(rows) == INPUTS, "changed visible call fixtures")
    more = additional(binary, path, rows)
    require(fingerprint(more) == EXTRA, "changed additional callers")
    probes = registration_cases(binary, path, rows)
    require(fingerprint(probes) == CREATION_INPUTS, "changed installation probes")
    observed, installed = native(args.local_bin.resolve(), rows + more + probes)
    results = observed[:len(rows) + len(more)]
    require(len(installed) == 8 and fingerprint([observed[len(results):], installed]) == CREATION_NATIVE,
            "changed pg_proc, validator or caller")
    require(fingerprint(results[:len(rows)]) == NATIVE and fingerprint(results[len(rows):]) == EXTRA_NATIVE,
            "changed native outcomes")
    decisions, retained, checkpoint = [], [], []
    extended, resolved = Counter(), Counter()
    prior = []
    for index, (row, result) in enumerate(zip(rows + more + probes, observed, strict=True)):
        pair = row["pair"]
        previous = previous_boundary(row, result) if index < len(rows) else None
        if previous:
            extended[previous] += 1
        if index < len(rows):
            resolved[row["family"]] += 1
        for spelling in ("source", "canonical"):
            ctx = context(row, spelling)
            rich = single.both(binary, path, pair, dict(ctx, rawModeVariables=["v"]))
            pending(rich)
            if index < len(results):
                retained.append(rich)
            if previous or index >= len(rows):
                pending_direct(binary, path, pair, rich)
            docs = single.both(binary, path, pair, ctx)
            decisions.append(docs)
            require(single.body(docs[0])["status"] in ("valid", "invalid"), (row, docs))
            if index in installed:
                restored = validate_registration(binary, path, row, docs, rich, installed[index], result)
            else:
                single.direct(binary, path, pair, docs)
                restored = docs
            prior.append(restored)
            # Preserve every earlier invocation result. Substitute only the
            # independently observed prior creation refusal where applicable.
            if index < len(rows):
                checkpoint.append(rich if previous else restored)
            if index >= len(results):
                continue
            body = single.body(docs[0])
            if row["extras"]:
                require("disjoint, unreferenced names" in body["externalConditions"][0], body)
            if row["family"] == "one":
                verify_single(binary, path, row, spelling, body, result)
            else:
                verify_targets(row, body, result, previous)
    require(fingerprint(prior[:2 * len(results)]) == CREATION_PRIOR and
            fingerprint(prior[2 * len(results):]) == CREATION_EXTRA_PRIOR, "prior caller changed")
    require(fingerprint(checkpoint) == CHECKPOINT_REPORTS, "earlier decisions or richer controls changed")
    require(fingerprint(retained[:len(checkpoint)]) == PRIOR and fingerprint(retained[len(checkpoint):]) == EXTRA_PRIOR,
            "richer caller deferrals changed")
    require(resolved == dict(one=29, repeated=52, mixed=4) and extended == dict(
        variadic=12, plpgsql=2, multipleBodyFailures=2, namedTarget=1), (extended, resolved))
    negative = controls(binary, path, next(r for r in rows if r["family"] == "one" and r["pair"]["name"] == "test"))
    registration_negative = registration_controls(binary, path, next(r for r in rows if r["family"] == "repeated"
                                                 and r["pair"]["name"] == "emit" and r["extras"]))
    require(digest(binary) == before, "binary changed during replay")
    return dict(binarySha256=before, priorBinarySha256=PRIOR_BINARY, serverVersion=160015,
                postgresSha256=digest(args.local_bin / "postgres"), driverSha256=digest(Path(__file__)),
                nativeSha256=NATIVE, inputsSha256=INPUTS, priorPendingSha256=PRIOR, declarations=29,
                checkpointBinarySha256=CHECKPOINT, checkpointReportsSha256=CHECKPOINT_REPORTS,
                extraInputsSha256=EXTRA, extraNativeSha256=EXTRA_NATIVE, extraPriorSha256=EXTRA_PRIOR,
                decisionsSha256=fingerprint(decisions), resolved=resolved, newlyResolved=extended,
                additionalCases=len(more), retained={},
                creationBinarySha256=CREATION_BINARY, creationPriorSha256=CREATION_PRIOR,
                creationInputsSha256=CREATION_INPUTS, creationExtraPriorSha256=CREATION_EXTRA_PRIOR,
                creationNativeSha256=CREATION_NATIVE, registrationContexts=len(installed),
                registrationProbes=len(probes), registrationBoundaryControls=registration_negative,
                invocationOutcomes=Counter(observed[i]["sqlstate"] for i in installed),
                nativeOutcomes=Counter(o["sqlstate"] for o in observed), nativeCalls=len(observed) * 2 + len(installed),
                assuranceChecks=(len(decisions) + negative + registration_negative +
                                 2 * (sum(extended.values()) + len(more) + len(probes))) * 4,
                boundaryControls=negative, richerDeferrals=len(retained) + 2 * len(probes))


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as tmp:
        report = run(opts, Path(tmp) / "schema.json")
    if opts.report_json:
        opts.report_json.parent.mkdir(exist_ok=True, parents=True)
        opts.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["resolved"], "resolved,", report["registrationContexts"], "PL/pgSQL registrations,",
          report["nativeCalls"], "calls")
