#!/usr/bin/env python3
"""Check unary application overloads competing with every stock system-column match.

Each registry installs just one declaration. Its date result distinguishes
the application from every possible stock result. Parse and describe only,
including the canonical SQL. No routine in the inventory is executed.
"""
import argparse
from collections import Counter
from itertools import groupby
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_visible_system_row_calls_cli as calls
import generate_postgresql_oid_stock as oid
import generate_postgresql_system_stock as system
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct
from check_visible_scalar_catalog_cli import PROFILE
from check_visible_table_expressions_cli import table_snapshot

PRIOR = "0ca80eedda6a3e8b31d909ea5854b6da95c4873fe364d9af3a44cf27b91f2e30"
SOURCES = "b98a246776d7c46d35201b156177a7112edb4a806d67ab59aeae871842a9ca4e"
CONTEXTS = "f1e8d5f9fb4600648faf36f159d0ad38048a992d9134d6a259c356bd715c3729"
SYNTAX = "52b889d813e36500c47ea008b18373fe92ad03b0693af168aa519d9564af6702"
FACTS = "d30558c07c0885ac190eb8665162d152baa7fd7a13d8938ef2dd9cc517bb6f91"
BEFORE = "10146212418dd857ba5e05018a0f673eccbde64f09bc0291963adde0f8ebb7e2"
RETAINED = "89c9e72ea12be03dbca289fea30d374d9634f392c53963264b09c8471fa3c453"
NATIVE = "df015488bc2cf1a33af7922dce7c7e2f024cec14ba21139e7c670856cb127943"
REASONS = {"whole_row_function": 9464, "function_signature": 2144}
# Effective unary type and complete stored input types, before expansion.
SIGNATURES = {
    "tid": (27, [27]), "xid": (28, [28]), "cid": (29, [29]),
    "oid": (26, [26]), "regclass": (2205, [2205]), "regtype": (2206, [2206]),
    "integer": (23, [23]), "anyelement": (2283, [2283]), "anycompatible": (5077, [5077]),
    "anynonarray": (2776, [2776]), "anycompatiblenonarray": (5079, [5079]),
    "VARIADIC anyarray": (2283, [2277]), "VARIADIC tid[]": (27, [1010]),
    "xid, integer DEFAULT 2": (28, [28, 23]),
}
PATHS = (["public"], ["public", "pg_catalog"])
ATTRS = {"ctid": 27, "xmin": 28, "xmax": 28, "cmin": 29, "cmax": 29, "tableoid": 26}


def definition(name, signature):
    return f'CREATE FUNCTION public."{name}"({signature}) RETURNS date LANGUAGE SQL AS $$ SELECT NULL::date $$'


def programs(facts):
    for signature in SIGNATURES:
        for name in sorted({name for name, _ in facts}):
            for search in PATHS:
                for attr, arg in ATTRS.items():
                    if (name, arg) in facts:
                        sql = f'SELECT "{name}"(m.{attr}) AS v FROM public.measurements AS m'
                        yield signature, name, search, attr, sql


def context(table, item):
    signature, name, search, _, _ = item
    return dict(tables=[table], routineRegistry=dict(searchPath=search, definitions=[definition(name, signature)]))


def replay(binary, path, table, items):
    for i in range(0, len(items), 256):
        batch = items[i:i+256]
        schema = dict(statementContexts=[context(table, item) for item in batch])
        yield from calls.replay(binary, path, schema, [item[-1] for item in batch])


def winner(item, fact):
    """Earliest path for identical signatures, exact input, cast, then coercion."""
    signature, _, search, attr, _ = item
    formal, _ = SIGNATURES[signature]
    arg = ATTRS[attr]
    if fact["kind"] == "cast":
        return "public" if arg == formal else "pg_catalog"
    if formal == fact["input"]:
        return "public" if search == ["public", "pg_catalog"] else "pg_catalog"
    if formal == arg:
        return "public"
    if fact["input"] == arg:
        return "pg_catalog"
    if formal in (2283, 2776, 5077, 5079) or (arg == 26 and formal in oid.IMPLICIT.values()):
        return "ambiguous"
    return "pg_catalog"


def observe(db, items, rows, facts):
    # Keep the server registry identical to the statement-specific snapshot.
    results = []
    for (signature, name), batch in groupby(zip(items, rows, strict=True), lambda pair: pair[0][:2]):
        with db.transaction(force_rollback=True):
            db.execute(definition(name, signature))
            installed = db.execute("""
                SELECT proargtypes::oid[], prorettype, provariadic, pronargdefaults
                  FROM pg_catalog.pg_proc
                 WHERE pronamespace = 'public'::regnamespace AND proname = %s""", (name,)).fetchall()
            formal, declared = SIGNATURES[signature]
            require(installed == [(declared, 1082, formal if signature.startswith("VARIADIC") else 0,
                                   len(declared) - 1)], (signature, name, installed))
            for item, row in batch:
                _, _, search, attr, sql = item
                db.execute("SET LOCAL search_path TO " + ", ".join(search))
                fact = facts[name, ATTRS[attr]]
                choice = winner(item, fact)
                actual = calls.observe(db, sql)
                if choice == "ambiguous":
                    expected = ("42725", [])
                elif choice == "public":
                    expected = ("00000", [("v", 1082)])
                elif fact["kind"] in ("window", "ordered", "hypothetical"):
                    expected = ("42809", [])
                else:
                    expected = ("00000", [("v", fact["result"])])
                require(actual == expected == calls.observe(db, row["canonical"]),
                        (item, fact, actual, expected))
                results.append(actual)
    return results


def previously_decided(item):
    # Only four signatures could be ruled out by the predecessor. It
    # required a concrete input and no outgoing implicit casts.
    signature, _, _, attr, _ = item
    return ATTRS[attr] != 26 and SIGNATURES[signature][0] in (23, 26, 28) and ATTRS[attr] != SIGNATURES[signature][0]


def verify(item, fact, report, native, labels):
    signature, name, search, attr, _ = item
    state, fields = native
    effective = search if "pg_catalog" in search else ["pg_catalog"] + search
    choice = winner(item, fact)
    formal, declared = SIGNATURES[signature]
    require(report["profile"] == PROFILE and report["assurance"] == "declarative"
            and report.get("externalConditions") and report.get("visibleRoutines") == []
            and "visibleMissing" not in report, (item, report))
    common = dict(name=name, callSchema=None, systemColumn=attr, inputs=[calls.TYPES[attr]], searchPath=effective)
    if choice == "ambiguous":
        tie = dict(common, variadicNotation=False, candidates=2, candidateInputOids=sorted([formal, fact["input"]]))
        require(report.get("visibleAmbiguity") == tie and "visibleSystemCalls" not in report, (item, tie, report))
    else:
        if choice == "public":
            witness = dict(common, schema=choice, kind="function", stockOid=None, inputOid=formal,
                           resultOid=1082, declaredResultOid=1082, returnsSet=False,
                           variadic=signature.startswith("VARIADIC"), declaredInputs=declared,
                           omittedDefaults=len(declared) - 1)
        else:
            kind = "function" if fact["kind"] == "scalar" else fact["kind"]
            witness = dict(common, schema=choice, kind=kind, stockOid=fact["oid"] or None, inputOid=fact["input"],
                           resultOid=fact["result"], declaredResultOid=fact["output"], returnsSet=fact["many"],
                           variadic=fact["variadic"])
        require(report.get("visibleSystemCalls") == [witness] and "visibleAmbiguity" not in report,
                (item, witness, report))
    if state == "00000":
        result = fields[0][1]
        column = dict(name="v", type=labels[result], nullable=True)
        coll = "C" if result == 19 else "default" if result in (25, 1042, 1043, 1009) else None
        require(report["status"] == "valid" and report["evidence"] == "declarative-derivation"
                and report["typePrecision"] == "exact" and report["catalogUnchanged"]
                and report["outputColumns"] == [column] and report["outputCollations"] == [coll]
                and "diagnostic" not in report, (item, report, native))
    else:
        require(report["status"] == "invalid" and report["evidence"] == "none"
                and report["diagnostic"]["code"] == "postgresql." + state
                and "outputColumns" not in report and "outputCollations" not in report, (item, report, native))
    return choice


def tiers(binary, path, table, item, row):
    path.write_text(json.dumps(context(table, item)))
    report = row["static"]
    if report["status"] == "valid":
        expected = dict(report, assurance="executable", status="checked",
                        evidence="checker-acceptance", typePrecision="family")
    else:
        expected = dict(report, assurance="executable", status="rejected")
    for sql in (row["source"], row["canonical"]):
        require(direct(binary, path, sql, "contract") == report
                and direct(binary, path, sql, "checked") == expected, ("assurance mismatch", item, sql))


def syntax(rows):
    return fingerprint([fingerprint([r["ast"], r["canonical"]]) for r in rows])


def previous(prior, path, table, items):
    rows = list(replay(prior, path, table, items))
    reports = [row["static"] for row in rows]
    require(syntax(rows) == SYNTAX and fingerprint(reports) == BEFORE, "predecessor drift")
    reasons = Counter()
    kept = []
    for item, report in zip(items, reports, strict=True):
        if previously_decided(item):
            require(report["status"] in ("invalid", "valid"), (item, report))
            kept.append(report)
        else:
            require(report["status"] == "unsupported", (item, report))
            reasons[report["diagnostic"]["code"]] += 1
    require(reasons == REASONS and fingerprint(kept) == RETAINED, ("changed earlier decisions", reasons))


def audit(binary, bins, path, prior=None):
    start, postgres = digest(binary), digest(bins / "postgres")
    require(not prior or digest(prior) == PRIOR, "unexpected predecessor")
    facts = system.inventory() | oid.inventory()
    items = list(programs(facts))
    distinct = {item[-1] for item in items}
    names = {name for name, _ in facts}
    outputs = {f["result"] for f in facts.values()}
    require(len(facts) == 375 and fingerprint(list(facts.values())) == FACTS and 1082 not in outputs
            and len(names) == 253 and "date" not in names, "stock inventory changed")
    require(fingerprint(items) == SOURCES and len(distinct) == 466 and len(items) == 13048,
            "unexpected system overload inventory")
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        oid.validate_catalog(db)
        db.execute("CREATE TABLE public.measurements(i integer,flag boolean,label text,n smallint)")
        require(db.execute("SELECT count(*) FROM pg_proc WHERE pronamespace='public'::regnamespace")
                .fetchone() == (0,), "expected empty public routine registry")
        table = table_snapshot(db)
        require(fingerprint([context(table, item) for item in items]) == CONTEXTS, "changed table or registry")
        labels = dict(db.execute("""
            SELECT oid, pg_catalog.format_type(oid, NULL) FROM pg_catalog.pg_type WHERE oid=ANY(%s)""",
                                 (sorted(outputs | {1082}),)).fetchall())
        labels.update({16: "bool", 23: "int32", 1042: "bpchar", 1043: "varchar"})
        if prior:
            previous(prior, path, table, items)
        rows = list(replay(binary, path, table, items))
        require(syntax(rows) == SYNTAX, "syntax or rendering drift")
        native = observe(db, items, rows, facts)
        require(fingerprint(native) == NATIVE, "native result drift")

    resolved, retained, choices = Counter(), Counter(), Counter()
    kept, sample = [], set()
    for item, row, result in zip(items, rows, native, strict=True):
        signature, name, search, attr, _ = item
        fact = facts[name, ATTRS[attr]]
        report = row["static"]
        choice = verify(item, fact, report, result, labels)
        state = result[0]
        choices[choice] += 1
        if previously_decided(item):
            kept.append(report)
            retained[state] += 1
        else:
            resolved[state] += 1
        # One example of each outcome per signature and effective path.
        key = signature, tuple(search), choice, state
        if key not in sample:
            tiers(binary, path, table, item, row)
            sample.add(key)
    require(fingerprint(kept) == RETAINED and retained == {"00000": 1152, "42809": 288}
            and resolved == {"00000": 8660, "42725": 2402, "42809": 546}, (retained, resolved))
    require(digest(binary) == start and digest(bins / "postgres") == postgres
            and (not prior or digest(prior) == PRIOR), "changed executable")
    return dict(serverVersion=160015, binarySha256=start, priorBinarySha256=PRIOR, postgresSha256=postgres,
                driverSha256=digest(Path(__file__)), sharedDriverSha256=digest(Path(calls.__file__)),
                sourcesSha256=SOURCES, syntaxSha256=SYNTAX, contextsSha256=CONTEXTS, nativeSha256=NATIVE,
                candidatesSha256=FACTS, priorReportsSha256=BEFORE, retainedReportsSha256=RETAINED,
                reportsSha256=fingerprint([r["static"] for r in rows]), contexts=len(items), stockNames=len(names),
                distinctSources=len(distinct), signatures=list(SIGNATURES), searchPaths=PATHS, table=table,
                nativeStates=resolved + retained, priorReasons=REASONS, resolvedStates=resolved,
                retainedStates=retained, deferred=0, choices=choices, typedChecks=2*len(rows),
                nativeChecks=2*len(native), assuranceChecks=4*len(sample))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        result = audit(args.binary, args.local_bin, Path(tmp) / "context.json", args.prior_binary)
    if args.report_json:
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print(result["contexts"], "competing system-column calls,", result["resolvedStates"], "new decisions")
