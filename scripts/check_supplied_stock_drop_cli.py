#!/usr/bin/env python3
"""Check stock DROP FUNCTION and DROP PROCEDURE signatures with an explicitly empty public routine registry."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from audit_supplied_statements import population
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import INPUT, INPUT_SHA
from check_sql_polymorphic_families_cli import assurance

REGISTRY = dict(searchPath=["public"], definitions=[])
BASE = dict(tables=[], routineRegistry=REGISTRY)
PRIOR_BINARY = "8234607c4ec7e4eddd767d361b59de4a3d76f2045d13388ae136cd277bf34f84"
FORMS = "b0604b748a2426e7a95fe9b5959cd015c184a35b6ed011824c4269f347b897c5"
SELECTED = "d225cc02d38aee8427b35fd0fd78ea112679259a67bc1e361c7c033074671c76"
SYNTAX = "4f72ef3e4204975034e8dd02152c26caef195bae42d5b7bf776ac4213f54c1c7"
PRIOR = "69e7404cab0b5b29c26380c3e31536e1ec137f040ff1d0b18758cef2c59d74bc"
RETAINED = {
    "empty-closed": "870362fbe21b6eca0e8a26b1aaa32222fa5742b1137c4f01ac90755eb9b6419d",
    "closed": "d12de32db059435a0df76ef1746f5317e6c119801dcc5f6036cf99370ec2e366",
}
HISTORICAL = {
    "empty-closed": "3b671d91f37fa8f793e1056890971d0aa9754fcb8e920fdbba25a7704b44cdf9",
    "closed": "947cf2e308998ca66a9a907fd2dfb661d446cf2db94b8c1b19ddb3836842fed8",
}
CONTROL_FORMS = "d1a17d547743bea62b3b0439dfac1961bad0d59d2cd3a2a2a8989f1942a21687"
CONTROL_PRIOR = "7ceee7296f04b1f5c32f5e61501427a60e45ce78e33b39995013f937d0b3311a"
NATIVE = "72a6e49493990fcebe15bb7cd26623138eb9e93836a6023f3ad3721e20a39f3d"
OIDS = {
    "bool": 16, "int8": 20, "int4": 23, "text": 25, "oid": 26, "float8": 701, "_int4": 1007,
    "regclass": 2205, "record": 2249, "cstring": 2275, "anyarray": 2277, "internal": 2281,
    "anyelement": 2283, "anynonarray": 2776, "anyenum": 3500, "anyrange": 3831, "anymultirange": 4537,
    "anycompatiblemultirange": 4538, "anycompatible": 5077, "anycompatiblearray": 5078,
    "anycompatiblenonarray": 5079, "anycompatiblerange": 5080,
}
PROFILES = {
    "dropRoutine": ("sqlean-pg16-drop-routine-v0.1", "drop_routine_type",
                    "Exact concrete input types without typmods are required"),
    "routineRemoval": ("sqlean-pg16-routine-drop-catalog-v0.1", "routine_drop.catalog",
                       "Supply PostgreSQL routine and dependency addresses"),
}
# These eight statements have stock input types outside the polymorphic families.
# In particular op_leak(record,record) and the already decided op_leak(int,int)
# are different pg_proc identities.
OTHER = {1, 2, 34, 36, 77, 298, 305, 350}
# These have explicit OUT, INOUT or VARIADIC arguments. The written
# parameter list and pg_proc.proargtypes need not have the same length.
MODES = {62: ("ptest10", [23, 23]), 221: ("dfunc", [1007]),
         269: ("rngfuncr", [23]), 270: ("rngfuncb", [23, 23])}
POLY = re.compile(r"\bany(?:compatible)?(?:element|nonarray|enum|array|range|multirange)?\b", re.I)


def select(report):
    rows = [r for r in population(report).values()
            if re.match(r"^DROP\s+(?:FUNCTION|PROCEDURE|ROUTINE)\b", r["canonical"], re.I)]
    require(len(rows) == 354 and fingerprint([[r["locations"][0][:2], r["sql"], r["canonical"]]
                                               for r in rows]) == FORMS, "routine DROP population changed")
    ids = [i for i, r in enumerate(rows) if i in MODES or i in OTHER or POLY.search(r["sql"])]
    for i, (name, inputs) in MODES.items():
        require(identity(rows[i]["sql"]) == dict(name=name, inputOids=inputs), ("mode identity", i))
    require(len(ids) == 64 and fingerprint([[i, rows[i]["locations"][0][:2], rows[i]["sql"],
                                           rows[i]["canonical"]] for i in ids]) == SELECTED,
            "changed signature cohort")
    return rows, ids


def guarded(sql):
    return re.sub(r"^drop (function|procedure) ", lambda m: m[0].upper() + "IF EXISTS ", sql, flags=re.I)


def identity(sql):
    # Independent of the typed parser. These pinned statements use simple names
    # and input types, with optional argument labels and a few explicit modes.
    match = re.fullmatch(r"drop (?:function|procedure) (?:if exists )?(?:public\.)?(\w+)\(([^()]*)\)(?: cascade)?;?", sql, re.I)
    require(match, sql)
    aliases = {"int": "int4", "integer": "int4", "int[]": "_int4", "integer[]": "_int4"}
    inputs = []
    for arg in match[2].lower().split(","):
        tokens = arg.split()
        if "out" not in tokens[:-1]:
            name = tokens[-1].removeprefix("pg_catalog.")
            inputs.append(OIDS[aliases.get(name, name)])
    return dict(name=match[1].lower(), inputOids=inputs)


def previous(ast):
    profile, code, message = PROFILES[next(iter(ast))]
    return dict(assurance="declarative", profile=profile, evidence="none", status="unsupported",
                diagnostic=dict(code=code, message=message))


def direct(binary, path, sql, row):
    pairs = [[assurance(binary, text, level, path) for level in ("contract", "checked")]
             for text in (sql, row["canonical"])]
    require(pairs[0] == pairs[1] and pairs[0][0] == row["static"], ("direct round trip", sql, pairs))
    return pairs[0]


def verify(sql, row, pair, baseline):
    left, right = pair
    old = previous(row["ast"])
    if baseline:
        require(left == old and right == dict(old, assurance="executable"), (sql, pair))
        return
    require(left["profile"] == old["profile"] and left["externalConditions"] and
            left["dropSignature"] == identity(sql), (sql, left))
    common = dict(assurance="declarative", profile=old["profile"], externalConditions=left["externalConditions"],
                  dropSignature=identity(sql))
    if "IF EXISTS" in sql.upper():
        require(left == dict(common, status="valid", evidence="declarative-derivation",
                             typePrecision="exact", outputColumns=[], outputCollations=[], catalogUnchanged=True,
                             routineDropped=False, outputRoutineRegistry=REGISTRY), (sql, left))
        require(right == dict(left, status="checked", evidence="checker-acceptance",
                              assurance="executable", typePrecision="family"), (sql, right))
    else:
        require(left["diagnostic"]["code"] == "postgresql.42883" and left["diagnostic"]["message"] and
                left == dict(common, status="invalid", evidence="none", diagnostic=left["diagnostic"],
                             refutation="missing-stock-signature"), (sql, left))
        require(right == dict(left, assurance="executable", status="rejected"), (sql, right))


def replay(args, pool, key, metadata, path, rows, ids):
    path.write_text(json.dumps(metadata))
    sqls = [r["sql"] for r in rows]
    source = [sqls[i] for i in ids]
    skips = [guarded(s) for s in source]
    all_docs = typed(args.binary, path, sqls + skips)
    original = all_docs[:len(rows)]
    require(all(r["canonical"] == d["canonical"] for r, d in zip(rows, original, strict=True)),
            ("changed printer", key))
    data = [original[i] for i in ids] + all_docs[len(rows):]
    printed = typed(args.binary, path, [d["canonical"] for d in data])
    for a, b in zip(data, printed, strict=True):
        require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"] and a["static"] == b["static"],
                ("round trip", key, a["canonical"]))
    require(fingerprint([[s, d["canonical"], d["ast"]] for s, d in zip(source+skips, data, strict=True)])
            == SYNTAX, "unreviewed SQL or signature")
    kept = [[i, d["static"]] for i, d in enumerate(original) if i not in ids]
    require(len(kept) == 290 and fingerprint(kept) == RETAINED[key], ("other DROPs changed", key))
    pairs = list(pool.map(lambda item: direct(args.binary, path, *item), zip(source+skips, data, strict=True)))
    for s, doc, pair in zip(source+skips, data, pairs, strict=True):
        verify(s, doc, pair, args.baseline_only)
    old = [previous(d["ast"]) for d in data]
    restored = [d["static"] for d in original]
    for i, before in zip(ids, old[:len(ids)], strict=True):
        restored[i] = before
    require(fingerprint(old) == PRIOR and fingerprint(restored) == HISTORICAL[key], ("prior reports", key))
    report = dict(schemaSha256=fingerprint(metadata), retained=len(kept), retainedSha256=RETAINED[key],
                  priorStaticSha256=HISTORICAL[key], staticSha256=fingerprint([d["static"] for d in original]),
                  counts=Counter(d["static"]["status"] for d in original),
                  source=Counter(r["status"] for r, _ in pairs[:len(ids)]),
                  guarded=Counter(r["status"] for r, _ in pairs[len(ids):]), pairsSha256=fingerprint(pairs),
                  typedForms=len(all_docs)+len(printed), directAssuranceChecks=4*len(pairs))
    return report, [[s, d["canonical"]] for s, d in zip(source+skips, data, strict=True)]


PROBES = [
    "DROP FUNCTION public.absent(pg_catalog.anynonarray)",
    "DROP FUNCTION absent(IN a pg_catalog.anyelement)",
    "DROP FUNCTION public.absent(anyelement, VARIADIC anyarray)",
    "DROP FUNCTION public.concat(text,anyarray)",
    "DROP FUNCTION public.absent(IN n int, OUT t text)",
    "DROP FUNCTION absent(INOUT n int)",
    "DROP FUNCTION absent(VARIADIC integer[])",
    "DROP PROCEDURE public.absent(OUT p int, integer, integer)",
]
OUTSIDE = {
    "DROP FUNCTION pg_catalog.concat(text,anyarray)": "42883",
    'DROP FUNCTION concat("any")': "2BP01",
    "DROP FUNCTION unnest(anyarray)": "2BP01",
    "DROP FUNCTION pg_catalog.unnest(anyarray)": "2BP01",
    "DROP FUNCTION public.unnest(anyarray)": "42883",
    "DROP FUNCTION absent(public.anyelement)": "42704",
    "DROP FUNCTION absent(other.anyelement)": "3F000",
    "DROP FUNCTION absent(anyelement[])": "42704",
    "DROP FUNCTION absent(anyelement(1))": "42601",
    "DROP FUNCTION absent(OUT p anyelement)": "42883",
    "DROP FUNCTION absent(OUT int)": "42883",
    "DROP FUNCTION absent(INOUT text)": "42883",
    "DROP PROCEDURE absent(OUT p anyelement, int)": "42883",
    "DROP FUNCTION absent(IN int, OUT missingtype)": "42883",
    "DROP FUNCTION absent(VARIADIC text[])": "42883",
    "DROP FUNCTION absent(VARIADIC int)": "42883",
    "DROP FUNCTION absent(VARIADIC int[], int)": "42883",
    "DROP FUNCTION absent(VARIADIC int[2])": "42883",
    "DROP FUNCTION absent(VARIADIC int[][])": "42883",
    "DROP FUNCTION absent(OUT text, int[])": "42883",
    "DROP ROUTINE absent(OUT int, int)": "42883",
    "DROP PROCEDURE pg_catalog.absent(OUT int, int)": "42883",
    "DROP FUNCTION absent(INOUT int), secondfn(int)": "42883",
    "DROP FUNCTION abs(INOUT int)": "2BP01",
    "DROP PROCEDURE abs(OUT int, int)": "42809",
    "DROP FUNCTION absent(" + ",".join(["OUT int"]*100 + ["int"]) + ")": "42883",
    "DROP FUNCTION absent(anyelement), otherfn(anyarray)": "42883",
    "DROP PROCEDURE absent(anyelement)": "42883",
    "DROP ROUTINE absent(anyelement)": "42883",
    "DROP FUNCTION absent(" + ",".join(["anyelement"]*101) + ")": "54023",
}
INSTALLED = "CREATE FUNCTION public.polyf(anyelement) RETURNS int LANGUAGE sql AS 'SELECT 1'"


def controls(args, pool, path, schema, rows):
    path.write_text(json.dumps(BASE))
    decided = PROBES + [guarded(q) for q in PROBES]
    sqls = decided + list(OUTSIDE)
    docs = typed(args.binary, path, sqls)
    printed = typed(args.binary, path, [d["canonical"] for d in docs])
    for a, b in zip(docs, printed, strict=True):
        require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"] and a["static"] == b["static"],
                ("control round trip", a["canonical"]))
    pairs = list(pool.map(lambda item: direct(args.binary, path, *item), zip(sqls, docs, strict=True)))
    saved = pairs.copy()
    for i, sql in enumerate(decided):
        verify(sql, docs[i], pairs[i], args.baseline_only)
        before = previous(docs[i]["ast"])
        saved[i] = [before, dict(before, assurance="executable")]
    for sql, pair in zip(OUTSIDE, pairs[len(decided):], strict=True):
        require(all("dropSignature" not in d and "outputRoutineRegistry" not in d for d in pair), (sql, pair))
    contexts = {
        "no-registry": dict(tables=[]), "tables": schema, "extra": dict(BASE, other=True),
        "variables": dict(BASE, rawModeVariables=[]),
        "path": dict(BASE, routineRegistry=dict(REGISTRY, searchPath=["other"])),
        "stored": dict(BASE, routineRegistry=dict(REGISTRY, definitions=[INSTALLED])),
        "authority": dict(BASE, routineRegistry=dict(REGISTRY, dropConditions=dict(mayDropAll=True,
                                                                                  noDependents=True))),
    }
    target = ["DROP FUNCTION polyf(anyelement)", "DROP FUNCTION polyf(x anyelement)"]
    target.extend(rows[i]["sql"] for i in MODES)
    retained = {}
    for name, env in contexts.items():
        path.write_text(json.dumps(env))
        retained[name] = []
        for sql, row in zip(target, typed(args.binary, path, target), strict=True):
            pair = direct(args.binary, path, sql, row)
            require(all("dropSignature" not in d for d in pair), (name, sql, pair))
            retained[name].append(pair)
    historical = fingerprint([saved, contexts, retained])
    forms = [[s, r["canonical"]] for s, r in zip(sqls, docs, strict=True)]
    require(fingerprint(forms) == CONTROL_FORMS and historical == CONTROL_PRIOR,
            ("control drift", fingerprint(forms), historical))
    meta = len(target)*len(contexts)
    return dict(generated=len(decided), outside=len(OUTSIDE), catalog=meta, priorSha256=historical,
                reportsSha256=fingerprint([pairs, contexts, retained]), typedForms=2*len(sqls)+meta,
                directAssuranceChecks=4*(len(sqls)+meta)), forms


def public_routines(db):
    return db.execute("SELECT proname,prokind,proargtypes::text,proargmodes,proallargtypes,provariadic "
                      "FROM pg_proc WHERE pronamespace='public'::regnamespace ORDER BY proname,pronargs").fetchall()


def execute(db, sql, survivors=()):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql, prepare=False)
            found = public_routines(db)
            require(found == list(survivors), ("unexpected routine survivors", sql, found, survivors))
        return "00000"
    except psycopg.Error as e:
        return e.sqlstate


def installed_modes(db, forms):
    # Server-only witnesses. These actual installations are deliberately
    # outside the Lean contract for the explicitly empty registry.
    two = ("ptest10", "p", "23 23", ["o", "i", "i"], [23, 23, 23], 0)
    three = ("ptest10", "p", "23 23 23", None, None, 0)
    expected = [
        ("dfunc", "f", "1007", ["v"], [1007], 23),
        two, three,
        ("rngfuncb", "f", "23 23", ["i", "b", "o"], [23, 23, 25], 0),
        ("rngfuncr", "f", "23", ["i", "o", "o"], [23, 23, 25], 0),
    ]
    checks = []
    with db.transaction(force_rollback=True):
        db.execute("CREATE PROCEDURE ptest10(OUT a int, IN b int, IN c int) LANGUAGE SQL AS $$ SELECT b - c $$")
        db.execute("CREATE PROCEDURE ptest10(IN a int, IN b int, IN c int) LANGUAGE SQL AS $$ SELECT a + b - c $$")
        db.execute("CREATE FUNCTION dfunc(a variadic int[] default array[]::int[]) RETURNS int "
                   "AS $$ SELECT array_upper($1, 1) $$ LANGUAGE SQL")
        db.execute("CREATE FUNCTION rngfuncb(in f1 int, inout f2 int, out text) "
                   "AS $$ SELECT $2-1, $1::text || 'z' $$ LANGUAGE SQL")
        db.execute("CREATE FUNCTION rngfuncr(in f1 int, out f2 int, out text) "
                   "AS $$ SELECT $1-1, $1::text || 'z' $$ LANGUAGE SQL")
        require(public_routines(db) == expected, ("installed signatures", public_routines(db)))

        def check(sql, state, survivors):
            actual = execute(db, sql, survivors)
            require(actual == state, ("installed routine", sql, actual, state))
            checks.append([sql, actual])

        for source, canonical in forms:
            sig = identity(source)
            keep = [r for r in expected if r[0] != sig["name"] or r[2] != " ".join(map(str, sig["inputOids"]))]
            require(len(keep) == len(expected) - 1, ("missing installed signature", sig))
            for sql in (source, canonical):
                check(sql, "00000", keep)
        check("DROP PROCEDURE ptest10(int, int, int)", "42725", expected)
        check("DROP PROCEDURE ptest10(in int, int, int)", "00000", [r for r in expected if r != three])
        require(public_routines(db) == expected, "rollback did not restore mode signatures")
        # With the two-input routine gone, explicit OUT never falls back to
        # the three-input overload, even though it has three matching types.
        db.execute("DROP PROCEDURE ptest10(int, int)")
        for source, canonical in forms:
            if identity(source)["name"] == "ptest10":
                for sql in (source, canonical):
                    check(sql, "00000" if "IF EXISTS" in source.upper() else "42883",
                          [r for r in expected if r != two])
    require(len(checks) == 22 and not public_routines(db), ("installed mode checks", checks))
    return checks


def native(bins, metadata, forms, controls, mode_forms):
    with local_cluster(bins) as db:
        db.execute("SET search_path=public")
        for t in metadata["tables"]:
            fields = ", ".join(c["name"] + " " + c["type"] for c in t["columns"])
            db.execute("CREATE TABLE " + t["name"] + "(" + fields + ")")
        require(db.execute("SELECT current_schemas(true), NOT EXISTS (SELECT FROM pg_proc "
                           "WHERE pronamespace='public'::regnamespace)").fetchone() ==
                (["pg_catalog", "public"], True), "wrong search path or nonempty registry")
        types = dict(db.execute("SELECT typname,oid FROM pg_type WHERE typnamespace='pg_catalog'::regnamespace "
                                "AND typname=ANY(%s)", (list(OIDS),)).fetchall())
        require(types == OIDS, ("stock OIDs", types))
        names = sorted({identity(s)["name"] for s, _ in forms})
        stock = db.execute("SELECT proname,oid,proargtypes::text FROM pg_proc WHERE pronamespace="
                           "'pg_catalog'::regnamespace AND proname=ANY(%s)", (names,)).fetchall()
        require(stock == [("concat", 3058, "2276")], ("unexpected stock competitor", stock))
        observations = []
        for a, b in forms + controls:
            state = OUTSIDE.get(a, "00000" if "IF EXISTS" in a.upper() else "42883")
            one, two = execute(db, a), execute(db, b)
            require(one == two == state, (a, state, one, two))
            observations.append(one)
        installed = installed_modes(db, mode_forms)
        # Same written identity as a former miss, now present in the server.
        db.execute(INSTALLED)
        hit = db.execute("SELECT oid,proargtypes::text FROM pg_proc WHERE pronamespace='public'::regnamespace"
                         " AND proname='polyf'").fetchall()
        require(len(hit) == 1 and hit[0][1] == "2283", hit)
        for sql in ("DROP FUNCTION polyf(anyelement)", "DROP FUNCTION polyf(x anyelement)"):
            require(execute(db, sql) == "00000", sql)
            require(db.execute("SELECT oid FROM pg_proc WHERE oid=%s", (hit[0][0],)).fetchone()
                    == (hit[0][0],), "rollback did not restore routine")
        return dict(knownTypes=types, stock=stock, states=observations, installed=installed)


def run(args, root):
    binary, pg, driver = digest(args.binary), digest(args.local_bin / "postgres"), digest(Path(__file__))
    require(not args.baseline_only or binary == PRIOR_BINARY, "baseline binary changed")
    require(digest(INPUT) == INPUT_SHA, "changed table inventory")
    schema = json.loads(INPUT.read_bytes())["schema"]
    rows, ids = select(args.vendored_report)
    groups, live = {}, {}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        path = root / "schema.json"
        controls_report, probes = controls(args, pool, path, schema, rows)
        for key, data in [("empty-closed", BASE), ("closed", dict(schema, routineRegistry=REGISTRY))]:
            groups[key], forms = replay(args, pool, key, data, path, rows, ids)
            mode_forms = [form for i, form in zip(ids + ids, forms, strict=True) if i in MODES]
            live[key] = native(args.local_bin, data, forms, probes, mode_forms)
    require(live["empty-closed"] == live["closed"] and fingerprint(live["closed"]) == NATIVE,
            ("native reports", fingerprint(live["closed"])))
    require(binary == digest(args.binary) and pg == digest(args.local_bin / "postgres")
            and driver == digest(Path(__file__)), "binary or driver changed")
    return dict(binarySha256=binary, driverSha256=driver, postgresSha256=pg, serverVersion=160015,
                postgresCommit=COMMIT, inventorySha256=INPUT_SHA, baselineOnly=args.baseline_only,
                priorBinarySha256=PRIOR_BINARY, priorSelectedSha256=PRIOR, nativeSha256=NATIVE,
                nativeStatesPerSchema=Counter(live["closed"]["states"]),
                installedModeChecksPerSchema=live["closed"]["installed"],
                nativeChecks=2*(2*(len(forms)+len(probes))+2+len(live["closed"]["installed"])),
                formsSha256=FORMS, syntaxSha256=SYNTAX,
                sourcesSha256=SELECTED, statements=len(rows), selected=len(ids), controls=controls_report,
                signatures=[[i, *rows[i]["locations"][0][:2], identity(rows[i]["sql"])] for i in ids],
                **groups)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--vendored-report", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    parser.add_argument("--baseline-only", action="store_true")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="sqlean-stock-drop-") as tmp:
        result = run(args, Path(tmp))
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Stock routine drops", result["selected"], result["closed"]["source"],
          result["closed"]["guarded"], result["nativeChecks"])


if __name__ == "__main__":
    main()
