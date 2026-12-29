#!/usr/bin/env python3
"""Replay reviewed cast/transform production pairs and their catalog transitions on PostgreSQL 16.15."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_conversion_cli import PROFILE, normalized, snapshot_query
from check_definition_prerequisites_cli import code, digest, direct, paired
from check_initial_database_transitions_cli import local_cluster
from check_initial_standalone_objects_cli import restore as restore_object
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import EMPTY, probes

IDS = (58, 80, 93, 100, 291, 292, *range(4140, 4152), *range(4153, 4203), 4204, 4205,
       4207, 4208, 4210, 4211, 4213, 4214, 4216, 4217, *range(4219, 4227))
PAIR_DIGEST = "5b2a2f27ac6a2fe14583527907f36b519d938156fd0c4c104d6a68524dedf6b0"
CONTROL_DIGEST = "a4b282323083d1a182cd8057ad371bea3b12985ad115a354aada2d98d86979f4"
TYPES = ["int4", "_int4", "int8", "bool", "internal", "void", "text", "numeric"]
PROCS = ["authorization", "witness_1", "absent"]
CONTROL_TYPES = TYPES + ["varchar", "missing", "regclass", "regtype", "oid", "name"]
CONTROL_PROCS = PROCS + ["count", "sum", "row_number", "varchar_support", "hashvarlena",
                         "render_pair", "length", "read_pair", "arrayarg"]
STOCK_MISSING = {0: "42704", **dict.fromkeys([6, 7, 8, 30, 31, 35, 39], "42883")}
STOCK_CAST = dict(source=2205, target=2206, method="b", context="i", function=None,
                  dependencies=[], dependents=False, extension=False, pinned=False)
STOCK_EFFECTS = {
    34: ("cast", "outputInitialChange", {"cast": {"row": STOCK_CAST}}),
    50: ("skipped", "outputInitialObject", dict(kind="absent", name="", detail="", skipped=True)),
}


def function(arguments, result="integer", value="1", name="authorization"):
    return (f'CREATE FUNCTION public."{name}"({arguments}) RETURNS {result} '
            f'LANGUAGE sql IMMUTABLE AS $$SELECT {value}$$')


READER = ["CREATE ROLE reader NOLOGIN", "SET LOCAL ROLE reader"]
LANGUAGE = ["ALTER LANGUAGE plpgsql RENAME TO witness_1"]
LENGTH = [function("int,int"), function("int,int,bool", name="witness_1")]
REGISTERED = ['CREATE CAST (int AS int) WITH FUNCTION public."authorization"(int,int)',
              "CREATE CAST (int AS int[]) WITH INOUT", "CREATE CAST (int[] AS int) WITH INOUT"]
# Exercise the installed extension's real INTERNAL signatures. No conversion
# procedure is invoked, and each setup is local to a rollback-only fixture.
ADAPTER = ["CREATE EXTENSION hstore_plpython3u CASCADE",
           "ALTER LANGUAGE plpython3u RENAME TO witness_1",
           'ALTER FUNCTION public.hstore_to_plpython3(internal) RENAME TO "authorization"',
           "ALTER FUNCTION public.plpython3_to_hstore(internal) RENAME TO witness_1"]
# Match each transform direction under a bare name. These renames are
# rolled back before any catalog is reused, and no handler ever runs.
FORWARD = ['ALTER FUNCTION pg_catalog.varchar_support(internal) RENAME TO "authorization"',
           "ALTER FUNCTION pg_catalog.hashvarlena(internal) RENAME TO witness_1"]
REVERSE = ["ALTER FUNCTION pg_catalog.varchar_support(internal) RENAME TO witness_1",
           'ALTER FUNCTION pg_catalog.hashvarlena(internal) RENAME TO "authorization"']
SETUP = {
    "empty": [],
    "reader": READER,
    "lang": LANGUAGE,
    "single": LANGUAGE + [function("int"), function("", name="witness_1")],
    "direct": LANGUAGE + LENGTH,
    "occupied": LANGUAGE + LENGTH + REGISTERED,
    "denied": LANGUAGE + LENGTH + REGISTERED +
              ["CREATE TRANSFORM FOR int LANGUAGE witness_1 "
               "(FROM SQL WITH FUNCTION pg_catalog.varchar_support(internal))"] + READER,
    "forward": LANGUAGE + FORWARD,
    "reverse": LANGUAGE + REVERSE + ["CREATE TRANSFORM FOR int[] LANGUAGE witness_1 "
                                     "(FROM SQL WITH FUNCTION pg_catalog.witness_1(internal))"],
    "src": LANGUAGE + [function("integer[]")],
    "dst": LANGUAGE + [function("integer", "integer[]", "ARRAY[1]")],
    "overload": LANGUAGE + LENGTH + [function("int"), function("", name="witness_1")],
    "adapter": ADAPTER,
    "trf": ADAPTER + ['CREATE TRANSFORM FOR int LANGUAGE witness_1 '
                      '(FROM SQL WITH FUNCTION public."authorization"(internal))'],
}
OVERLOADS = [function(args) for args in ("", "int", "int,text", "int,int", "int,int,int", "int,int,int,int")]
AUXILIARY = [function("int", "text", "'ok'::text", "render_pair"),
             function("varchar", "int", "1", "read_pair"),
             function("regtype", "integer[]", "ARRAY[1]", "arrayarg")]
CONTROL_SETUP = {"blank": [], "overloaded": OVERLOADS + AUXILIARY, "nonowner": OVERLOADS + AUXILIARY + READER}
CONTROLS = [
    "CREATE CAST (void AS missing) WITH INOUT",
    "CREATE CAST (void AS int) WITH INOUT",
    "CREATE CAST (int AS void) WITH INOUT",
    "CREATE CAST (int AS int[]) WITH FUNCTION authorization()",
    "CREATE CAST (int AS int[]) WITH FUNCTION authorization",
    "CREATE CAST (int AS int[]) WITH FUNCTION authorization(int)",
    "CREATE CAST (int AS int[]) WITH FUNCTION authorization(int, text)",
    "CREATE CAST (int AS int) WITH FUNCTION authorization(int, int)",
    "CREATE CAST (int AS int) WITH FUNCTION authorization(int, int, int)",
    "CREATE CAST (int AS int) WITH FUNCTION authorization(int,int,int,int)",
    "CREATE CAST (int AS int[]) WITH FUNCTION pg_catalog.count()",
    "CREATE CAST (int AS bigint) WITH FUNCTION pg_catalog.sum(int)",
    "CREATE CAST (int AS int) WITH FUNCTION pg_catalog.row_number()",
    "CREATE TRANSFORM FOR void LANGUAGE missing (FROM SQL WITH FUNCTION authorization)",
    "CREATE TRANSFORM FOR void LANGUAGE plpgsql (FROM SQL WITH FUNCTION authorization)",
    "CREATE TRANSFORM FOR int LANGUAGE plpgsql (FROM SQL WITH FUNCTION authorization)",
    "CREATE TRANSFORM FOR int LANGUAGE plpgsql (FROM SQL WITH FUNCTION authorization())",
    "CREATE TRANSFORM FOR int LANGUAGE plpgsql (FROM SQL WITH FUNCTION authorization(int))",
    "CREATE TRANSFORM FOR int LANGUAGE plpgsql (FROM SQL WITH FUNCTION authorization(), TO SQL WITH FUNCTION absent)",
    "CREATE TRANSFORM FOR int LANGUAGE plpgsql (TO SQL WITH FUNCTION absent, FROM SQL WITH FUNCTION authorization())",
    "CREATE TRANSFORM FOR int LANGUAGE plpgsql (FROM SQL WITH FUNCTION pg_catalog.varchar_support(internal))",
    "CREATE TRANSFORM FOR int LANGUAGE plpgsql (TO SQL WITH FUNCTION pg_catalog.hashvarlena(internal))",
    "CREATE TRANSFORM FOR int LANGUAGE missing (FROM SQL WITH FUNCTION authorization())",
    "DROP TRANSFORM FOR int LANGUAGE missing",
    "DROP TRANSFORM IF EXISTS FOR int LANGUAGE missing",
    "DROP TRANSFORM IF EXISTS FOR missing LANGUAGE missing",
    "DROP CAST (int AS bigint) CASCADE",
    "DROP CAST IF EXISTS (int AS bigint)",
    "DROP CAST IF EXISTS (void AS missing)",
    "CREATE CAST (varchar AS int) WITH FUNCTION pg_catalog.length(text)",
    "CREATE CAST (int AS varchar) WITH FUNCTION render_pair(int)",
    "CREATE CAST (text AS int) WITH FUNCTION read_pair(varchar)",
    "CREATE CAST (name AS int) WITH FUNCTION pg_catalog.length(text)",
    "CREATE CAST (varchar AS varchar) WITH FUNCTION pg_catalog.length(text)",
    "CREATE CAST (regclass AS regtype) WITHOUT FUNCTION AS IMPLICIT",
    "CREATE CAST (regclass AS int[]) WITH FUNCTION arrayarg(regtype)",
    "CREATE CAST (int AS int) WITH FUNCTION authorization(int)",
    "CREATE CAST (int AS int) WITH FUNCTION authorization(OUT unused missing)",
    "CREATE CAST (int AS int) WITH FUNCTION authorization(IN x int, OUT ignored missing)",
    "CREATE CAST (int AS int) WITH FUNCTION authorization(OUT ignored missing, IN x int, int)",
    "CREATE CAST (SETOF int ARRAY[3] AS integer[]) WITH INOUT",
    "CREATE CAST (integer[1] AS integer ARRAY) WITHOUT FUNCTION",
    "CREATE TRANSFORM FOR int LANGUAGE plpgsql (FROM SQL WITH FUNCTION authorization(OUT ignored int))",
    "CREATE TRANSFORM FOR int LANGUAGE plpgsql (TO SQL WITH FUNCTION authorization(int, int))",
    "CREATE TRANSFORM FOR int LANGUAGE plpgsql (FROM SQL WITH FUNCTION absent, TO SQL WITH FUNCTION absent)",
    "CREATE TRANSFORM FOR int LANGUAGE plpgsql (TO SQL WITH FUNCTION absent, FROM SQL WITH FUNCTION absent)",
    "CREATE TRANSFORM FOR int LANGUAGE plpgsql (FROM SQL WITH FUNCTION pg_catalog.varchar_support(internal), TO SQL WITH FUNCTION pg_catalog.hashvarlena(internal))",
    "CREATE TRANSFORM FOR SETOF int LANGUAGE plpgsql (FROM SQL WITH FUNCTION pg_catalog.varchar_support(IN ignored internal, OUT unused missing))",
    "CREATE CAST (SETOf int AS integer) WITH FUNCTION pg_catalog.varchar_support(internal)",
    "DROP CAST IF EXISTS (SETOF integer AS missing)",
    "DROP TRANSFORM IF EXISTS FOR SETOF missing LANGUAGE plpgsql",
    "CREATE TRANSFORM FOR int LANGUAGE plpgsql (FROM SQL WITH FUNCTION pg_catalog.varchar_support(internal), "
    "TO SQL WITH FUNCTION pg_catalog.varchar_support)",
    "CREATE TRANSFORM FOR int LANGUAGE plpgsql (FROM SQL WITH FUNCTION pg_catalog.hashvarlena, "
    "TO SQL WITH FUNCTION pg_catalog.hashvarlena(internal))",
    "CREATE TRANSFORM FOR int LANGUAGE plpgsql (FROM SQL WITH FUNCTION authorization(int), "
    "TO SQL WITH FUNCTION authorization(IN x int, OUT ignored int))",
    "DROP CAST (regclass AS int[])",
    "DROP CAST (regclass AS regtype) RESTRICT",
    "DROP CAST (regclass AS regtype) CASCADE",
]
OUTCOMES = {
    "empty": "ea4dc7106db12ff24938660ed3fddaf786c8cc6c027666e723048f3b831c56d0",
    "reader": "63f1bcfe37b79d0df966aa9cbbfa17ad74e3d12d29820f3a1f554e8f6189428a",
    "lang": "7fac1142961a4548e68ef481edfe4d73548815f25d206f1d6eab07b8650517f0",
    "single": "51e51fef1d60bc94cd70c4bde2deaa1d63a26b1a5ae3b7927de4ed4ab632561a",
    "direct": "b5995e2f6d406166960cb491ec49bacf29d10368ab8b407c27224fbe1f5842ad",
    "occupied": "a17d5fdb99234970b05ae2916bc7683374c4d369f80dd2dcc1f79fc083bee1ff",
    "denied": "057f06c0091f8a082dd50d39c89ee593ce8740d1f2b7ad761fadf4f521f2e3bd",
    "forward": "8e75785ae41d6460e6c14d71c3f5b3c7a49941c915c35832701c64aa3ffb6503",
    "reverse": "ad8379e3d1efb41e5f88928427e3d624a0a94a6a61b85050cc23feda9fbd701b",
    "src": "ae00c31ad8187fbcb167ca3e2b2f1277c383fe66481f04774205f1ffcc1e2811",
    "dst": "8c3c7b472b7eb044bbaf40d364a42ab8f570b99c2c31a2823a31032137511966",
    "overload": "a3da54accd755052f77907fa64425a282e80b9d0066431e49c219faeda9ec30e",
    "adapter": "9d99a636185d6fd995b1b4b5fee51eade5b418ea9d1bc9db1c785d3356e2fb4d",
    "trf": "83922f38b2f130388ff3aef1a03ce922834205ccf2c9596b02356fc015e0c4a2",
    "blank": "981ac36f99059e0ef9d4361407e56064bd8511f4de14db6fe993f6e2cc7100c0",
    "overloaded": "2b8dfdd2d7e523fcc7f16ef9332d8eb42f5da7a145d89940364a5d21cc490359",
    "nonowner": "8417012e325205ccf64903c0dfea49825e7a671e0407b01400c71e7e7d3bfc67"
}


def snapshot(db, controls=False, address=False):
    types, routines = (CONTROL_TYPES, CONTROL_PROCS) if controls else (TYPES, PROCS)
    data = snapshot_query(lambda query: db.execute(query).fetchone()[0], types, routines)
    if address:
        # The single user-defined implicit binary cast is a prerequisite
        # of the dependent function cast. Track its OID across transitions.
        for row in data["casts"]:
            if row["method"] == "b" and not row["pinned"]:
                oid, count = db.execute("""SELECT oid, (SELECT count(*) FROM pg_depend d
                    WHERE d.refclassid='pg_cast'::regclass AND d.refobjid=c.oid)
                    FROM pg_cast c WHERE castsource=%s AND casttarget=%s""",
                    (row["source"], row["target"])).fetchone()
                row.update(oid=oid, dependentCount=count)
    return normalized(data)


def execute(db, sql, controls, address):
    import psycopg
    with db.transaction(force_rollback=True):
        try:
            db.execute(sql, prepare=True)
        except psycopg.Error as e:
            return e.sqlstate, None
        return "00000", snapshot(db, controls, address)


def typed_rows(binary, path, schema, items):
    forms, reports = paired(binary, path, schema, [q for _, q, _ in items])
    require(forms == [form for _, _, form in items], "canonical drift across conversion catalogs")
    return reports


def review(binary, path):
    raw = probes() + probes(True)
    sources = [raw[i]["sql"] for i in IDS]
    forms, reports = paired(binary, path, EMPTY, sources)
    cases = list(zip(IDS, sources, forms, strict=True))
    require(digest(cases) == PAIR_DIGEST, "unreviewed cast or transform pair")
    control_forms, tests = paired(binary, path, EMPTY, CONTROLS)
    controls = list(zip(range(len(CONTROLS)), CONTROLS, control_forms, strict=True))
    require(digest(controls) == CONTROL_DIGEST, "unreviewed conversion control")
    # Preserve the historical split between catalog-independent exclusions
    # and catalog-dependent decisions. Replay the latter in both kinds of snapshot.
    from check_conversion_transitions_cli import GENERATED, previous
    current = reports
    changed = [i for (i, _, _), r in zip(cases, reports, strict=True) if "conversionTransition" in r]
    extra = [i for i, r in enumerate(tests) if "conversionTransition" in r]
    require(changed == GENERATED and extra == [4, 5, 23, 24, 25, 49], (changed, extra))
    for r in reports + tests:
        if "conversionTransition" in r:
            issue = r["conversionTransition"]["sqlstate"]
            require(r["externalConditions"] and (r["status"], code(r)) ==
                    (("invalid", "postgresql." + issue) if issue else ("valid", None)), r)
    reports = [previous(r) if "conversionTransition" in r else r for r in reports]
    tests = [previous(r) if "conversionTransition" in r else r for r in tests]
    # int4 -> int8 is a pinned stock address. IF EXISTS and CASCADE
    # cannot skip it. Retain the earlier obligation in the history below.
    from check_cast_lookup_cli import previous as before_stock_lookup
    require([i for i, r in enumerate(tests) if "castLookup" in r] == [26, 27], "stock cast controls")
    for i in (26, 27):
        row = tests[i]
        lookup = row["castLookup"]
        cast, = lookup["before"]["casts"]
        require(row["status"] == "invalid" and code(row) == "postgresql.2BP01" and
                lookup["sqlstate"] == "2BP01" and lookup["after"] is None and row["externalConditions"] and
                (cast["source"], cast["target"], cast["oid"], cast["pinned"]) == (23, 20, 10010, True), row)
        tests[i] = before_stock_lookup(row)
    # The compact catalog can now conditionally register the binary cast
    # and skip the absent transform. Verify both tiers before restoring the
    # original lookup obligations. The blank fixture checks both effects.
    require([i for i, r in enumerate(tests) if "standaloneObjects" in r] == list(STOCK_EFFECTS),
            "stock conversion effects")
    selected = [controls[i] for i in STOCK_EFFECTS]
    direct(binary, path, selected, [tests[i] for i in STOCK_EFFECTS])
    for i, fresh in zip(STOCK_EFFECTS, typed_rows(binary, path, None, selected), strict=True):
        proof = tests[i]["standaloneObjects"]
        require((proof["rule"], proof["effectKey"], proof["effect"]) == STOCK_EFFECTS[i], proof)
        tests[i] = restore_object(tests[i], "00000", fresh=fresh)
    # Stock casts and transforms are conditional decisions. In particular
    # the type kind can fail before the language is looked up.
    from check_initial_control_conversions_cli import COMPACT, previous as before_control
    require([i for i, r in enumerate(tests) if "controlConversion" in r] == list(COMPACT),
            "stock control coverage")
    direct(binary, path, [controls[i] for i in COMPACT], [tests[i] for i in COMPACT])
    for i, state in COMPACT.items():
        tests[i] = before_control(tests[i], state)
    # Preserve the full earlier obligation while checking the conditional
    # fresh-catalog decision independently of each populated test snapshot.
    require({i for i, r in enumerate(tests) if "priorDiagnostic" in r} == STOCK_MISSING.keys(),
            "unexpected stock conversion decisions")
    for i, state in STOCK_MISSING.items():
        row = tests[i]
        require(row["status"] == "invalid" and code(row) == "postgresql." + state
                and row["priorDiagnostic"]["code"] == "conversion.catalog" and row["externalConditions"], row)
        tests[i] = dict(assurance=row["assurance"], evidence=row["evidence"], profile=PROFILE,
                        status="unsupported", diagnostic=row["priorDiagnostic"], staticContract=row["staticContract"])
    require(digest(reports + tests) == "88554109568f20eb9788deb63f2096f8fe5b467b14d294431cc04fb582de7ea5",
            "earlier conversion reports changed")
    expected = {"conversion.self_cast": 10, "conversion.binary_array": 8, "conversion.cast_arity": 1,
                "conversion.transform_arity": 6, "conversion.shared_handler": 2, "conversion.catalog": 59}
    require(Counter(code(r) for r in reports) == Counter(expected), ("compact coverage", reports))
    for item, report in zip(cases + controls, reports + tests, strict=True):
        contract = report["staticContract"]
        pending = code(report) == "conversion.catalog"
        require(report["profile"] == PROFILE and report["evidence"] == "none" and
                report["status"] == contract["status"] == ("unsupported" if pending else "invalid") and
                report.get("refutation") == (None if pending else "conversion-definition") and
                contract["kind"] == "conversion-prerequisites" and contract["stage"] == "catalog-check" and
                contract["resolution"] == ("registration" if pending else "catalog-independent-refutation") and
                contract["conditions"] and contract["obligations"] ==
                [{"field": "conversionState", "type": "ConversionContract.State"}], (item, report))
        transform = "TRANSFORM" in item[1]
        require(len(contract["endpointTypes"]) == (1 if transform else 2) and
                (contract["language"] is not None) == transform and
                contract["action"].endswith("transform" if transform else "cast"), contract)
        for entry in contract["routines"]:
            args = entry["inputTypes"]
            require(entry["path"] and entry["lookup"] == ("unique-name" if args is None else "signature")
                    and entry["inputArity"] == (None if args is None else len(args)), entry)
    require(code(tests[37]) == "conversion.cast_arity" and code(tests[38]) == "conversion.self_cast" and
            code(tests[39]) == "conversion.catalog" and code(tests[42]) == "conversion.transform_arity",
            "OUT parameters affected the signature")
    require(all(code(r) == "conversion.shared_handler" for r in tests[51:54]),
            "a transform path with one input OID must select one procedure")
    sample = [next(i for i, r in enumerate(reports) if code(r) == tag) for tag in expected]
    direct(binary, path, [cases[i] for i in sample], [current[i] for i in sample])
    for malformed in [dict(EMPTY, extra=True), dict(EMPTY, conversionState={}), dict(EMPTY, rawModeVariables=["x"])]:
        entry, = typed_rows(binary, path, malformed, cases[:1])
        require("staticContract" not in entry and "refutation" not in entry, ("unexpected fallback", entry))
    unresolved = {i for (i, _, _), r in zip(cases, reports, strict=True) if code(r) == "conversion.catalog"}
    return cases, controls, unresolved


def check_cases(db, binary, path, label, items, controls=False, address=False):
    state = snapshot(db, controls, address)
    reports = typed_rows(binary, path, {"tables": [], "conversionState": state}, items)
    if label in ("direct", "denied", "adapter", "overloaded", "dependencies"):
        sample = sorted({*range(min(4, len(items))), len(items)-1})
        direct(binary, path, [items[i] for i in sample], [reports[i] for i in sample])
    states = []
    for (i, sql, form), row in zip(items, reports, strict=True):
        observed = execute(db, sql, controls, address)
        require(observed == execute(db, form, controls, address), ("different server outcomes", label, i))
        status, after = observed
        states.append(status)
        if label == "blank" and i in STOCK_EFFECTS:
            expected_state = deepcopy(state)
            if i == 34:
                expected_state["casts"].append(STOCK_CAST)
            require(after == normalized(expected_state), ("fresh conversion effect", i, observed))
        expected = ("valid", None) if status == "00000" else ("invalid", "postgresql." + status)
        require(row["profile"] == PROFILE and (row["status"], code(row)) == expected,
                ("conversion judgment", label, i, sql, expected, row))
        if after is not None:
            actual = normalized(deepcopy(row["outputConversionState"]))
            require(actual == after and row.get("catalogUnchanged", False) == (state == after),
                    ("conversion successor", label, i, sql, actual, after))
        else:
            require(row["evidence"] == "none" and "outputConversionState" not in row, row)
    require(snapshot(db, controls, address) == state, ("unrestored catalog", label))
    if label == "empty":
        initial = typed_rows(binary, path, None, items)
        for entry, status in zip(initial, states, strict=True):
            expected = ("valid", None) if status == "00000" else ("invalid", "postgresql." + status)
            require((entry["status"], code(entry)) == expected, ("initial catalog", entry, expected))
    return states


def dependencies(db, binary, path, controls):
    with db.transaction(force_rollback=True):
        for sql in AUXILIARY:
            db.execute(sql)
        db.execute(controls[34][1])
        # A non-pinned binary prerequisite needs an object address.
        before = snapshot(db, controls=True)
        schema = {"tables": [], "conversionState": before}
        result, = typed_rows(binary, path, schema, controls[35:36])
        require(result["status"] == "unsupported" and code(result) == "conversion.binary_coercion", result)
        states = check_cases(db, binary, path, "dependencies", controls[35:36], True, True)
        db.execute(controls[35][1])
        states += check_cases(db, binary, path, "dependencies", controls[-3:], True, True)
        require(states == ["00000", "00000", "2BP01", "00000"], ("cast dependency order", states))
        incomplete = snapshot(db, True, True)
        support, = [c for c in incomplete["casts"] if "oid" in c]
        require(support.pop("dependentCount") == 1, support)
        results = typed_rows(binary, path, {"tables": [], "conversionState": incomplete}, controls[-3:])
        require([code(r) for r in results] ==
                ["conversion.dependencies", "postgresql.2BP01", "conversion.cascade"], results)
        # A larger count signals an external dependent. Reject an inconsistent
        # zero count before deriving a successor.
        for count in (2, 0):
            support["dependentCount"] = count
            result, = typed_rows(binary, path, {"tables": [], "conversionState": incomplete}, controls[-1:])
            require(result["status"] == "unsupported" and "outputConversionState" not in result, result)
        support["dependents"] = False
        result, = typed_rows(binary, path, {"tables": [], "conversionState": incomplete}, controls[-1:])
        require(result["status"] == "unsupported" and code(result) == "conversion.catalog" and
                "staticContract" not in result, result)
        return len(states)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--exe", type=Path, default=EXE)
    args = parser.parse_args()
    binary = args.exe.resolve()
    with TemporaryDirectory() as work:
        path = Path(work) / "schema.json"
        cases, controls, unresolved = review(binary, path)
        accepted, rejected = set(), set()
        with local_cluster(args.local_bin) as db:
            for i, state in STOCK_MISSING.items():
                _, source, form = controls[i]
                require(execute(db, source, True, False) == execute(db, form, True, False) == (state, None),
                        ("fresh conversion lookup", i))
            total = dependencies(db, binary, path, controls)
            for setups, items, extra in [(CONTROL_SETUP, controls[:-3], True), (SETUP, cases, False)]:
                for label, steps in setups.items():
                    with db.transaction(force_rollback=True):
                        for sql in steps:
                            db.execute(sql)
                        states = check_cases(db, binary, path, label, items, extra)
                        require(digest(states) == OUTCOMES[label], (label, "outcome drift", Counter(states)))
                        total += len(states)
                        if not extra:
                            for (i, _, _), status in zip(items, states, strict=True):
                                (accepted if status == "00000" else rejected).add(i)
        require(accepted == unresolved and rejected == set(IDS),
                ("each deferred pair requires both outcomes", accepted ^ unresolved, set(IDS) - rejected))
    print(f"Conversions passed {len(cases)} production pairs, {len(controls)} controls, "
          f"{total} PostgreSQL 16.15 pair/context checks")


if __name__ == "__main__":
    main()
