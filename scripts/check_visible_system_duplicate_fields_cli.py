#!/usr/bin/env python3
"""Check duplicate labels, alias lists and field notation on PostgreSQL 16.15.

Use each of the six system attribute names in a two-column derived table.
Qualification, sibling hint lookup and the presence of a same-name routine
can each change which diagnostic PostgreSQL emits first.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import check_visible_system_applications_cli as matrix
import check_visible_system_correlated_notation_cli as notation
import check_visible_system_correlated_scopes_cli as scopes
import check_visible_system_row_calls_cli as calls
from check_assurance_cli import EXE
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_scalar_catalog_cli import PROFILE
from check_visible_system_application_population import key

PRIOR = "fd9025ce31eacc03af0362ff374c24d1af4dd02c9335b7e6a550d0231421c7ab"
CONTEXTS = "e3d63432f840b0443cc2cee01b8e6a6d66c0451b00277043f2478b4a69c2eab0"
SOURCES = "5368100be6aca4f265e6038bd92d52fcf65cc7e3f108a7d5d3b6fa650b4a77be"
NATIVE = "697f5c40dd4e65d493fc0d529e67a1c330d4b8e7ca63e6d2121103c07a154c6c"
SYNTAX = "c571a180029cef4f08d8e54c3ee83ba35e6ca20f7165637344ac1f3d0e38be14"
BEFORE = "7368695b1d959a30fd9ff8e790871023785864a86d7092ceb588afde2477f5be"
RETAINED_IDS = "e288f2b2669fe8d8e6d3adaee8224e618ccf2ba083992bd3bb652b3de9b0f0ab"
PENDING_IDS = "1ef21adf2e0ede26e0088baae8399d95bdc6daf2c4c44b0cbd117b2df445fa96"
RETAINED_REPORTS = "97abc56abf3f1fbf8e070790733a3d71cdea75846f7ff0b8ae3ddfb8447c8b49"
BINDINGS = "0c21e81f4d5fd89ed5446052e1c26d165bcdd0fd4a20326a93e2abdd00b22618"
VIEWS = "c1550a275491cf5871b3aad7df30a1386398b160e45ece3a2ea581145de6264e"
REASONS = {"correlated_exists": 1278, "whole_row_function": 252, "function_signature": 36}
RETAINED = {"00000": 240, "42702": 108, "42703": 324, "42883": 66, "42P01": 288}
RESOLVED = {"00000": 216, "42702": 756, "42703": 216, "42883": 18, "42P01": 360}
ENRICHED = {"42702": 108, "42703": 36, "42P01": 72}
STATES = Counter(RETAINED) + Counter(RESOLVED)

TABLE = "public.measurements AS t"
SIBLING = "(SELECT 3 AS i) AS s"
DUPLICATE = {"duplicate", "partial", "full"}
ARGS = ("d", "bare", "q", "s")
MODES = ("plain", "computed", "hidden")


def derived(attr):
    yield "duplicate", f"(SELECT 11 AS {attr}, 12 AS {attr}) AS d"
    yield "partial", f"(SELECT 11 AS k, 12 AS {attr}) AS d({attr})"
    yield "full", f"(SELECT 11 AS k, 12 AS j) AS d({attr}, {attr})"
    yield "masked", f"(SELECT 11 AS {attr}, 12 AS {attr}) AS d(other)"
    yield "unrelated", "(SELECT 11 AS xyz, 12 AS xyz) AS d"
    yield "hidden", f"(SELECT 11 AS {attr}, 12 AS {attr}) AS d(x, y)"


def programs(attr):
    for shape, d in derived(attr):
        for arg in ARGS:
            call = f"sys_score({attr if arg == 'bare' else arg + '.' + attr})"
            remote = f"EXISTS (SELECT 1 WHERE {call})"
            inside = f"EXISTS (SELECT 1 FROM {SIBLING} WHERE {call})"
            for form, sql in (
                ("direct", f"SELECT {call} AS v FROM {d}, {SIBLING}"),
                ("outer", f"SELECT {remote} AS v FROM {d}, {SIBLING}"),
                ("local", f"SELECT EXISTS (SELECT 1 FROM {d} WHERE {call}) AS v FROM {TABLE} CROSS JOIN {SIBLING}"),
                ("reverse", f"SELECT {inside} AS v FROM {TABLE} CROSS JOIN {d}"),
                ("nested", f"SELECT EXISTS (SELECT 1 FROM {d} WHERE {inside}) AS v FROM {TABLE}"),
                ("negative", f"SELECT NOT EXISTS (SELECT 1 FROM {SIBLING} WHERE {remote}) AS v FROM {TABLE} CROSS JOIN {d}"),
            ):
                yield f"{shape}/{arg}/{form}", sql


def batches(table):
    items = [(attr, label, sql) for attr in calls.TYPES for label, sql in programs(attr)]
    for mode in MODES:
        schema = "pg_catalog" if mode == "hidden" else "public"
        definitions = matrix.definitions("anyelement")
        if mode != "plain":
            definitions += scopes.extra_functions()
        reg = dict(searchPath=[schema], definitions=definitions)
        yield mode, dict(tables=[dict(table, exposeUnqualified=schema == "public")], routineRegistry=reg), items


def inventory(table):
    for _, ctx, items in batches(table):
        for _, _, sql in items:
            yield ctx, sql


def state(mode, label):
    shape, arg, form = label.split("/")
    # A missing qualifier fails before PostgreSQL searches for a column.
    if arg == "q":
        return "42P01"
    if shape in DUPLICATE:
        # d.attr and bare attr are ambiguous. For a missing s.attr,
        # looking for a hint can also encounter d's duplicate. A visible
        # attr(s) supplies the value before that hint search is needed.
        if arg != "s" or mode != "computed":
            return "42702"
    elif not ((shape == "masked" and arg in ("d", "bare"))
              or (arg == "bare" and form == "nested")
              or (arg in ("d", "s") and mode == "computed")):
        return "42703"
    return "42883" if mode == "hidden" else "00000"


def legacy(label, attr):
    """Exact diagnostics emitted before the field-lookup rules."""
    shape, arg, form = label.split("/")
    if form != "direct":
        return None
    if shape in DUPLICATE and arg in ("d", "bare"):
        code, message = "column_binding", f"Column '{attr}' must resolve to exactly one visible binding"
    elif shape in ("unrelated", "hidden") and arg == "bare":
        code, message = "column_binding", f"Column '{attr}' has no visible binding"
    elif (shape in DUPLICATE or shape == "unrelated") and arg == "q":
        code, message = "relation_reference", "No visible relation has this qualified name"
    else:
        return None
    return dict(assurance="declarative", diagnostic=dict(code=code, message=message), evidence="none",
                profile="sqlean-basic-select-v0.37", status="invalid")


def is_retained(label):
    shape, arg, form = label.split("/")
    if shape == "hidden":
        return True
    if shape == "masked":
        return form != "direct" or arg not in ("d", "bare")
    return legacy(label, "ctid") is not None


# (range table position, query levels up) for d and s respectively.
OWNERS = {
    "direct": ((1, 0), (2, 0)),
    "outer": ((1, 1), (2, 1)),
    "local": ((1, 0), (2, 1)),
    "reverse": ((2, 1), (1, 0)),
    "nested": ((1, 1), (1, 0)),
    "negative": ((2, 2), (1, 1)),
}


def binding(mode, attr, label, native):
    shape, arg, form = label.split("/")
    status = state(mode, label)
    require(native == (status, [("v", 16)] if status == "00000" else []), (mode, attr, label, native))
    facts = dict(visibleRoutines=[])
    if status not in ("00000", "42883"):
        return facts, None
    if arg == "bare" and shape != "masked":
        require(form == "nested", label)
        result = matrix.binding("anyelement", ["pg_catalog" if mode == "hidden" else "public"],
                                "sys_score", attr, None, native)
        if status == "42883":
            facts.update(visibleMissing=dict(result["visibleMissing"], relationAlias="t", correlationDepth=2))
        else:
            call, = result["visibleSystemCalls"]
            facts.update(visibleSystemCalls=[dict(call, relationAlias="t", correlationDepth=2)])
        return facts, (1, calls.SYSTEM[attr], matrix.ATTR_TYPES[calls.TYPES[attr]], 2)
    alias = "s" if arg == "s" else "d"
    varno, depth = OWNERS[form][int(alias == "s")]
    if shape == "masked" and alias == "d":
        # Only the second original label survives the partial alias list.
        if status == "42883":
            missing = dict(name="sys_score", callSchema=None, searchPath=["pg_catalog"], variadicNotation=False,
                           argumentKind="column", argumentOid=23, columnName=attr, relationAlias="d", correlationDepth=depth)
            facts.update(visibleMissing=missing)
        else:
            facts.update(visibleArgumentCalls=[
                notation.argument("sys_score", "column", 23, alias=alias, depth=depth, column=attr)])
        return facts, (varno, 2, 23, depth)
    require(mode == "computed" and status == "00000", (mode, label))
    facts.update(visibleArgumentCalls=[
        notation.argument(attr, "record", 2249, alias=alias, depth=depth),
        notation.argument("sys_score", "result", 16, alias=alias, depth=depth)])
    return facts, (varno, 0, 2249, depth)


def view(db, apps, attr, label, sql, variable, hidden):
    if hidden:
        # Keep the two relation namespaces fixed. Qualify only the missing
        # function so PostgreSQL will store the argument it already found.
        sql, count = re.subn(r'("sys_score"|sys_score)\(', r'public.\1(', sql)
        require(count == 1, sql)
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW observed AS " + sql)
        tree, = db.execute("""
            SELECT ev_action::pg_catalog.text FROM pg_catalog.pg_rewrite
             WHERE ev_class='pg_temp.observed'::regclass AND rulename='_RETURN'""").fetchone()
        columns = db.execute("""
            SELECT attname, atttypid, attcollation FROM pg_catalog.pg_attribute
             WHERE attrelid='pg_temp.observed'::regclass AND attnum>0 ORDER BY attnum""").fetchall()
        rows = db.execute("SELECT v FROM observed").fetchall()
    variables = [tuple(map(int, m)) for m in re.findall(
        r":varno (\d+) :varattno (-?\d+) :vartype (\d+) [^{}]*?:varlevelsup (\d+) "
        r":varnosyn \d+ :varattnosyn -?\d+ :location \d+", tree)]
    procedures = [int(n) for n in re.findall(r":funcid (\d+) :funcresulttype 16 :funcretset false", tree)]
    names = ["sys_score"] + ([attr] if variable[1] == 0 else [])
    form = label.split("/")[-1]
    result = [(form != "negative",)] * (1 if form in ("direct", "outer") else 2)
    require(columns == [("v", 16, 0)] and variables == [variable] and procedures == [apps[n] for n in names]
            and rows == result, (sql, columns, variables, variable, procedures, rows))
    return columns, variables, names, rows


def verify(row, label, result, expected):
    sql, doc = row["source"], row["static"]
    visible = {k: v for k, v in doc.items() if k.startswith("visible")}
    require(doc["profile"] == PROFILE and doc["assurance"] == "declarative"
            and doc.get("externalConditions") and visible == expected, ("changed binding", sql, expected, doc))
    if result[0] == "00000":
        column = dict(name="v", type="bool", nullable=label.endswith("/direct"))
        require(doc["status"] == "valid" and doc["evidence"] == "declarative-derivation"
                and doc["typePrecision"] == "exact" and doc["catalogUnchanged"] and "diagnostic" not in doc
                and doc["outputColumns"] == [column] and doc["outputCollations"] == [None], (sql, doc))
    else:
        require(doc["status"] == "invalid" and doc["evidence"] == "none"
                and doc["diagnostic"]["code"] == "postgresql." + result[0]
                and "outputColumns" not in doc and "outputCollations" not in doc, (sql, result, doc))


def run(binary, bins, tmp, prior, jobs):
    start, pg = digest(binary), digest(bins / "postgres")
    require(not prior or digest(prior) == PRIOR, "unexpected duplicate field predecessor")
    inputs, syntax, native, bindings, views, checks = [], [], [], [], [], []
    before, previous, kept, new = [], [], [], []
    retained, resolved, enriched, reasons = Counter(), Counter(), Counter(), Counter()
    modes = {}
    with calls.local_cluster(bins) as db, db.transaction(force_rollback=True):
        table = notation.setup(db)
        apps = matrix.install(db, "anyelement", matrix.definitions("anyelement"))
        for mode, ctx, items in batches(table):
            if mode == "computed":
                for ddl in scopes.extra_functions():
                    db.execute(ddl)
                names = dict(db.execute("""
                    SELECT proname, oid FROM pg_catalog.pg_proc
                     WHERE pronamespace='public'::regnamespace AND prokind='f'
                       AND pronargs=1 AND proargtypes[0]=2283 AND prorettype=16
                       AND pronargdefaults=0 AND provariadic=0 AND NOT proretset""").fetchall())
                require(set(names) == set(apps) | set(calls.TYPES) and apps.items() <= names.items(), names)
                apps = names
            schema, = ctx["routineRegistry"]["searchPath"]
            db.execute("SET LOCAL search_path TO " + schema)
            effective, = db.execute("SELECT current_schemas(true)").fetchone()
            require(effective == (["pg_catalog", "public"] if schema == "public" else ["pg_catalog"])
                    and calls.table_snapshot(db) == ctx["tables"][0], (mode, effective))
            modes[mode] = Counter()
            catalog = tmp / f"{mode}.json"
            texts = [sql for _, _, sql in items]
            rows = calls.replay(binary, catalog, ctx, texts)
            old = calls.replay(prior, catalog, ctx, texts) if prior else None
            for i, ((attr, label, sql), row) in enumerate(zip(items, rows, strict=True)):
                ident = key(ctx, sql)
                inputs.append((ident, mode, attr, label, sql))
                syntax.append((row["ast"], row["canonical"]))
                result = calls.observe(db, sql)
                require(calls.observe(db, row["canonical"]) == result, ("native round trip", mode, sql))
                native.append(result)
                status = result[0]
                modes[mode][status] += 1
                expected, variable = binding(mode, attr, label, result)
                verify(row, label, result, expected)
                bindings.append(expected)
                if variable:
                    left, right = [view(db, apps, attr, label, q, variable, mode == "hidden")
                                   for q in (sql, row["canonical"])]
                    require(left == right, ("rendering changed ownership", sql))
                    views.append(left)
                if is_retained(label):
                    earlier = legacy(label, attr)
                    if earlier:
                        enriched[status] += 1
                    previous.append(earlier or row["static"])
                    retained[status] += 1
                    kept.append(ident)
                else:
                    resolved[status] += 1
                    new.append(ident)
                if old:
                    doc = old[i]["static"]
                    require(old[i]["ast"] == row["ast"] and old[i]["canonical"] == row["canonical"],
                            ("predecessor syntax changed", sql))
                    if is_retained(label):
                        require(doc == previous[-1], ("lost decision", sql, doc))
                    else:
                        require(doc["status"] == "unsupported" and doc["evidence"] == "none"
                                and "outputColumns" not in doc, ("unexpected predecessor", sql, doc))
                        reasons[doc["diagnostic"]["code"]] += 1
                    before.append(doc)
                checks.append((catalog, row))
    size, unique = len(inputs), len({item[4] for item in inputs})
    ids = sorted(kept + new)
    require(size == len(set(ids)) == 2592 and unique == 864 and fingerprint(ids) == CONTEXTS
            and fingerprint(sorted(kept)) == RETAINED_IDS and fingerprint(sorted(new)) == PENDING_IDS,
            "changed duplicate-field population")
    hashes = tuple(map(fingerprint, [inputs, native, syntax, bindings, views]))
    require(hashes == (SOURCES, NATIVE, SYNTAX, BINDINGS, VIEWS) and len(views) == 540,
            ("changed duplicate-field evidence", hashes))
    require(retained == RETAINED and resolved == RESOLVED and enriched == ENRICHED
            and fingerprint(previous) == RETAINED_REPORTS,
            ("changed decisions", retained, resolved, enriched, fingerprint(previous)))
    require(not prior or (reasons == REASONS and fingerprint(before) == BEFORE),
            ("changed predecessor reports", reasons, fingerprint(before)))
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for _ in pool.map(lambda pair: matrix.tiers(binary, *pair), checks):
            pass
    require(digest(binary) == start and digest(bins / "postgres") == pg and (not prior or digest(prior) == PRIOR),
            "executable changed during duplicate-field replay")
    return dict(serverVersion=160015, postgresSha256=pg, binarySha256=start, priorBinarySha256=PRIOR,
                driverSha256=digest(Path(__file__)), notationDriverSha256=digest(Path(notation.__file__)),
                scopesDriverSha256=digest(Path(scopes.__file__)), matrixDriverSha256=digest(Path(matrix.__file__)),
                sharedDriverSha256=digest(Path(calls.__file__)), contexts=size, contextsSha256=CONTEXTS,
                distinctSources=unique, sourcesSha256=SOURCES, nativeSha256=NATIVE, syntaxSha256=SYNTAX,
                bindingsSha256=BINDINGS, viewsSha256=VIEWS, priorReportsSha256=BEFORE, priorReasons=REASONS,
                retainedContextsSha256=RETAINED_IDS, resolvedContextsSha256=PENDING_IDS,
                retainedReportsSha256=RETAINED_REPORTS, reportsSha256=fingerprint([row["static"] for _, row in checks]),
                nativeStates=retained+resolved, retainedStates=retained, resolvedStates=resolved, deferred=0,
                enriched=sum(enriched.values()), enrichedStates=enriched, byMode=modes,
                canonicalStateDifferences=0, priorCanonicalStateDifferences=0,
                typedChecks=2*size, nativeChecks=2*size, assuranceChecks=4*size,
                viewChecks=2*STATES["00000"], qualifiedViewChecks=2*STATES["42883"], rowChecks=2*len(views))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        result = run(args.binary, args.local_bin, Path(tmp), args.prior_binary, args.jobs)
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "duplicate field contexts,", sum(result["resolvedStates"].values()),
          "new decisions,", result["enriched"], "precise diagnostics")
