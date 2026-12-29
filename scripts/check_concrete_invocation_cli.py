#!/usr/bin/env python3
"""Resolve reviewed singleton registry calls with concrete PostgreSQL 16.15 callers."""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

BASE = Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37/2026-12-28-routine-entry"
INDEX = "9de5979b3e53a406a0136a423663c5d127bbc8d670e7fce5b79d9fe149848cdb"
PRIOR_BINARY = "05c0bab59f220e2e5fa790526534d72dba8a21650c98e0cee2a0e8ed8512ce5f"
CALLS = "3dbd389a466230f764d467bade042b657825d909658dcb258b28e751c4a30619"
RETAINED = "5d4b0f6a98c4e92ae3ecea21e9a62adc3d9aff382b2be5783c7f3b506ca50d2d"
PENDING = "4cf02f7cf41c510bbb7a45430bf47e2e32e81a28f16cfc0bad40b04e5b91ecdd"
NATIVE = "53f51c7be84cded0c01e8ea70a06bff594fac8d0c0f9171c6e4de4b0304fb081"


def fixture(statement, definition):
    """Supply an explicit integer-family call and, independently, a concrete input vector."""
    name, ns = definition["name"], definition["schema"] or "public"
    expressions = {"integer": "3", "integer[]": "ARRAY[1,2]", "int4range": "int4range(1,3)",
                   "int4multirange": "int4multirange(int4range(1,3))"}
    slots = {"anyelement": "integer", "anycompatible": "integer", "anyarray": "integer[]",
             "anyrange": "int4range", "anycompatiblerange": "int4range",
             "anymultirange": "int4multirange", "anycompatiblemultirange": "int4multirange"}
    types, args = [], []
    for arg in definition["arguments"]:
        if arg["mode"] == "output":
            args.append("NULL")
            continue
        t = slots[arg["type"]["name"]["named"]["identifier"]]
        types.append(t)
        args.append(("VARIADIC " if arg["mode"] == "variadic" else "") + expressions[t])
    call = f"{name}({','.join(args)})"
    result = definition["result"]
    vector = dict(tables=[], routineInvocationTypes=types)
    if result == "procedure":
        query = "CALL " + call
    elif result.get("setOf", {}).get("element", {}).get("name", {}).get("named", {}).get("identifier") == "record":
        query = f"SELECT * FROM {call} AS t(pos int,v int)"
        vector["plpgsqlExpectedRecord"] = [dict(name=n, type="integer", nullable=True) for n in ("pos", "v")]
    else:
        query = "SELECT " + call
    installed = statement["canonical"]
    if definition["schema"] is None:
        installed = installed.replace(f'"{name}"(', f'public."{name}"(', 1)
    registry = dict(searchPath=["pg_catalog", ns], definitions=[installed])
    return dict(name=name, schema=ns, source=statement["source"], canonical=statement["canonical"],
                vector=vector, registry=registry, query=query, qualified=query.replace(call, ns + "." + call))


def reviewed(binary, path):
    index = BASE / "open-statements.json"
    require(digest(index) == INDEX, "unreviewed inventory")
    old = json.loads(index.read_bytes())
    rows = [r for r in old["records"] if "routine_polymorphic_invocation" in r["open"].values()]
    require(old["binarySha256"] == PRIOR_BINARY and len(rows) == 29, "changed declaration inventory")
    pairs = []
    left, right = [typed(binary, path, [r[f] for r in rows], None) for f in ("source", "canonical")]
    for r, a, b in zip(rows, left, right, strict=True):
        require(sha(a["source"]) == r["statementSha256"] and a["ast"] == b["ast"]
                and fingerprint(a["ast"]) == r["astSha256"] and a["canonical"] == b["canonical"] == r["canonical"],
                ("changed declaration", r["statementSha256"]))
        pairs.append(fixture(r, a["ast"]["routine"]["definition"]))
    for key in ("query", "qualified"):
        docs = typed(binary, path, [p[key] for p in pairs], None)
        for pair, doc in zip(pairs, docs, strict=True):
            pair[key + "Canonical"] = doc["canonical"]
    return pairs


def observe(db, pair, definition, caller):
    """Each installation starts under the default search path, then the caller sets its own."""
    import psycopg
    from psycopg import sql
    ns = pair["schema"]
    with db.transaction(force_rollback=True):
        if ns != "public":
            db.execute(sql.SQL("CREATE SCHEMA {}").format(sql.Identifier(ns)))
        db.execute(definition, prepare=True)
        db.execute(sql.SQL("SET LOCAL search_path TO pg_catalog, {}").format(sql.Identifier(ns)))
        names, = db.execute("SELECT current_schemas(true)").fetchone()
        require(names == pair["registry"]["searchPath"], names)
        matches = db.execute("""
            SELECT n.nspname, p.proname, p.provariadic, p.prorettype
            FROM pg_proc p JOIN pg_namespace n ON p.pronamespace=n.oid
            WHERE p.proname=%s AND n.nspname=ANY(current_schemas(true))""", (pair["name"],)).fetchall()
        require(len(matches) == 1 and matches[0][:2] == (ns, pair["name"]), matches)
        variadic, result_oid = matches[0][2:]
        try:
            cur = db.execute(caller, prepare=True)
            if variadic:
                require(variadic == 2283 and [c.type_code for c in cur.description] ==
                        [{2283: 23, 2277: 1007}[result_oid]], (matches, cur.description))
            result = cur.pgresult
            rows = [[result.get_value(i, j) for j in range(result.nfields)] for i in range(result.ntuples)]
            return dict(sqlstate="00000", columns=[(c.name, c.type_code) for c in cur.description],
                        rows=[[cell.decode() if cell is not None else None for cell in row] for row in rows])
        except psycopg.Error as err:
            require(err.sqlstate == "42P01" and "sqlean_missing_relation" in str(err), (caller, err))
            return dict(sqlstate=err.sqlstate)


def native(bins, pairs):
    outcomes = []
    with local_cluster(bins) as db:
        for p in pairs:
            observations = [observe(db, p, p[form], p[call]) for form, call in
                            (("source", "query"), ("canonical", "queryCanonical"), ("canonical", "qualifiedCanonical"))]
            require(observations[0] == observations[1] == observations[2], (p, observations))
            outcomes.append(observations[0])
    return outcomes


def body(s):
    return s.get("bodyAssurance", s)


def both(binary, path, pair, ctx):
    docs = typed(binary, path, [pair["source"], pair["canonical"]], ctx)
    left, right = [d["static"] for d in docs]
    require(docs[0]["ast"] == docs[1]["ast"], ("round trip", pair, docs))
    if "registryRegistration" in left:
        # Both literal spellings must be registered exactly as submitted.
        # The independent creation replay retains the two different prosrc values.
        originals = typed(binary, path, [pair["source"], pair["canonical"]], None)
        for doc, original in zip((left, right), originals, strict=True):
            require(doc["status"] == "valid" and doc["registryRegistration"]["compiled"]
                    and doc["registryRegistration"]["registryCompiled"]
                    and doc["outputRoutine"] == original["static"]["outputRoutine"], doc)
        require(dict(left, outputRoutine=dict(left["outputRoutine"], source=right["outputRoutine"]["source"])) ==
                right, ("registration round trip", pair, docs))
    else:
        require(left == right, ("round trip", pair, docs))
    return [left, right]


def direct(binary, path, pair, docs):
    """The PL/pgSQL command and body are two distinct judgments in the CLI."""
    for spelling, doc in zip(("source", "canonical"), docs, strict=True):
        contract = body(doc)
        if "bodyAssurance" in doc:
            creation = {k: v for k, v in doc.items() if k != "bodyAssurance"}
            if "registryRegistration" in creation:
                require(creation["status"] == "valid" and creation["registryRegistration"]["candidateCount"] == 1
                        and "concreteInvocation" in contract, doc)
            else:
                require(creation["status"] == "unsupported" and
                        creation["diagnostic"]["code"] == "plpgsql.creation_catalog", doc)
            contract = dict(contract, creationAssurance=creation)
        checked = dict(contract, assurance="executable",
                       status={"valid": "checked", "invalid": "rejected"}[contract["status"]])
        if contract["status"] == "valid":
            checked.update(evidence="checker-acceptance", typePrecision="family")
        if "creationAssurance" in contract:
            checked.update(creationAssurance=dict(contract["creationAssurance"], assurance="executable"))
            if "registryRegistration" in contract["creationAssurance"]:
                checked["creationAssurance"].update(status="checked", evidence="checker-acceptance",
                                                     typePrecision="family")
        for tier, expected in (("contract", contract), ("checked", checked)):
            got = assurance(binary, pair[spelling], tier, path)
            require(got == expected, ("direct assurance", pair["name"], spelling, tier, got, expected))


def compare(pair, typed_call, selected, vector, outcome, query, registry):
    call = body(typed_call)
    evidence = call["concreteInvocation"]
    lookup = call["routineLookup"]
    require(evidence == dict(suppliedPath=registry["searchPath"], candidateCount=1, caller=query)
            and lookup["schema"] == pair["schema"] and lookup["name"] == pair["name"]
            and lookup["searchPath"] == ["pg_catalog", pair["schema"]]
            and lookup["qualifiedCall"].rstrip(";") == pair["qualifiedCanonical"].rstrip(";"), (pair, call))
    projected = {k: v for k, v in call.items() if k not in ("concreteInvocation", "routineLookup")}
    condition, *remaining = projected["externalConditions"]
    require("sole user routine" in condition and "stock pg_catalog first" in condition, condition)
    projected["externalConditions"] = remaining
    require(projected == body(selected), ("qualified call differs", pair, projected, body(selected)))
    binding = call["namedCall"]
    require(binding["stage"] == "bound" and binding["inputTypes"] == pair["vector"]["routineInvocationTypes"]
            and not any(binding["nullInputs"]), binding)
    require(body(vector)["status"] == call["status"] and
            body(vector).get("routineOutputColumns") == call.get("routineOutputColumns"), (pair, vector, call))
    if outcome["sqlstate"] == "42P01":
        require(call["status"] == "invalid" and call["diagnostic"] == body(vector)["diagnostic"]
                and call["diagnostic"]["code"] == "relation_binding"
                and "sqlean_missing_relation" in call["diagnostic"]["message"], call)
        return
    require(call["status"] == "valid" and outcome["sqlstate"] == "00000", (pair, call, outcome))
    oids = dict(integer=23, int32=23, record=2249, boolean=16, text=25, int4range=3904, int4multirange=4451)
    oids["integer[]"] = 1007
    if "selectedCall" in call:
        columns = [call["selectedCall"]]
    elif "procedureCall" in call:
        columns = call["procedureCall"]["fields"]
    elif "recordCall" in call:
        columns = call["recordCall"]["visibleColumns"]
    else:
        # Explicitly packed variadic calls report the bound array, not a target descriptor.
        require(binding["variadic"] == "explicit" and binding["inputTypes"][-1] == "integer[]", call)
        require(outcome["columns"][0][0] == pair["name"] and outcome["columns"][0][1] in (23, 1007), outcome)
        return
    require([(c["name"], oids[c["type"]]) for c in columns] == outcome["columns"], (columns, outcome))


def controls(binary, path, pair):
    registry = pair["registry"]
    ns = pair["schema"]
    ctx = dict(tables=[], routineNamedCall=pair["query"], routineRegistry=registry)
    variants = [
        dict(ctx, routineRegistry=dict(registry, definitions=[])),
        dict(ctx, routineRegistry=dict(registry, definitions=registry["definitions"] * 2)),
        dict(ctx, routineRegistry=dict(registry, searchPath=[ns, "pg_catalog"])),
        dict(ctx, routineRegistry=dict(registry, searchPath=["other", ns])),
        dict(ctx, routineNamedCall=pair["query"] + "; " + pair["query"]),
        dict(ctx, routineInvocationTypes=["text"]),
    ]
    for variant in variants:
        doc = body(both(binary, path, pair, variant)[0])
        require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "routine_named_call"
                and "concreteInvocation" not in doc and "namedCall" not in doc, (variant, doc))
    return len(variants)


def run(args, path):
    binary = args.binary.resolve()
    before = digest(binary)
    pairs = reviewed(binary, path)
    require(fingerprint(pairs) == CALLS, "changed declaration or caller")
    outcomes = native(args.local_bin.resolve(), pairs)
    require(fingerprint(outcomes) == NATIVE, "changed native calls")
    retained, pending, decisions = [], [], []
    checks = 0
    for pair, outcome in zip(pairs, outcomes, strict=True):
        bare = both(binary, path, pair, dict(tables=[]))
        obligation = body(bare[0])["invocationAssurance"]
        require(obligation["status"] == "unsupported" and
                obligation["diagnostic"]["code"] == "routine_polymorphic_invocation", bare[0])
        vector = both(binary, path, pair, pair["vector"])
        direct(binary, path, pair, vector)
        checks += 4
        selected = both(binary, path, pair, dict(tables=[], routineNamedCall=pair["qualified"]))
        retained.extend([bare, vector, selected])
        context = dict(tables=[], routineNamedCall=pair["query"], routineRegistry=pair["registry"])
        extra = both(binary, path, pair, dict(context, rawModeVariables=["v"]))
        require(body(extra[0])["status"] == "unsupported" and
                body(extra[0])["diagnostic"]["code"] == "routine_named_call", extra[0])
        pending.append(extra)
        for spelling in ("query", "queryCanonical"):
            query = pair[spelling]
            docs = both(binary, path, pair, dict(context, routineNamedCall=query))
            doc = docs[0]
            require(("registryRegistration" in doc) == ("bodyAssurance" in doc), doc)
            if "registryRegistration" in doc:
                require(doc["priorDiagnostic"] == vector[0]["diagnostic"] == selected[0]["diagnostic"]
                        and doc["priorDiagnostic"]["code"] == "plpgsql.creation_catalog", doc)
            compare(pair, doc, selected[0], vector[0], outcome, query, pair["registry"])
            direct(binary, path, pair, docs)
            checks += 4
            decisions.append(doc)
    require(fingerprint(retained) == RETAINED, ("prior unbound, vector and qualified reports", fingerprint(retained)))
    require(fingerprint(pending) == PENDING, ("prior deferrals not retained for richer inputs", fingerprint(pending)))
    negative = controls(binary, path, pairs[0])
    require(digest(binary) == before and checks == 348, "incomplete caller replay")
    return dict(binarySha256=before, priorBinarySha256=PRIOR_BINARY, serverVersion=160015,
                postgresSha256=digest(args.local_bin / "postgres"), driverSha256=digest(Path(__file__)),
                nativeSha256=NATIVE, callsSha256=CALLS, retainedSha256=RETAINED, priorPendingSha256=PENDING,
                openStatementsSha256=INDEX, declarations=len(pairs), decisionsSha256=fingerprint(decisions),
                outcomes=Counter(o["sqlstate"] for o in outcomes), nativeCalls=3 * len(pairs),
                assuranceChecks=checks, boundaryControls=negative, richerDeferrals=len(pending))


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as tmp:
        report = run(opts, Path(tmp) / "schema.json")
    if opts.report_json:
        opts.report_json.parent.mkdir(exist_ok=True, parents=True)
        opts.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["declarations"], "declarations,", report["nativeCalls"], "calls,", report["assuranceChecks"], "checks")
