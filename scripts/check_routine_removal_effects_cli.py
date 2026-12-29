#!/usr/bin/env python3
"""Compare conditional routine removal with closed registries and isolated PostgreSQL 16.15."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import assurance
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import corpus

# Positions in the pinned 37,807-statement upstream corpus.
IDS = (
    *range(8825, 8833), *range(8834, 8846), 8847, 8848, *range(8850, 8855), *range(8857, 8869),
    8870, 8872, 8874, *range(8881, 8891), *range(8892, 8897), *range(8898, 8902), 8903, 8904,
    *range(8906, 8914), *range(8915, 8920), *range(8924, 8932), 8934, *range(8936, 8953),
    *range(8956, 8959), 8962, *range(8965, 8968), 8970, *range(8972, 8975), 8977,
    *range(8979, 8983), *range(9152, 9155), 9159, 9160, 9162, 9376, *range(29235, 29240),
    *range(29241, 29248), *range(29249, 29252), 29253, *range(29255, 29275), *range(29276, 29288),
    *range(29289, 29292), *range(29293, 29296), *range(29297, 29307), 29308, *range(29316, 29320),
    *range(29321, 29331), *range(29332, 29338), *range(29339, 29353), *range(29354, 29358),
    *range(29366, 29371), *range(29372, 29393), 29394, *range(29396, 29411), 29486,
)
DEFERRED = {
    *range(8830, 8833), 8840, 8841, 8844, 8851, 8854, 8857, 8858, 8901, 8910, 8913, 8940,
    *range(8943, 8947), 8965, 9162, *range(29235, 29240), *range(29241, 29248), 29261, 29276, 29277,
    29293, 29294, 29319, 29330, 29344, 29349, *range(29354, 29358), 29387, 29402, 29403,
}
SOURCES = "8f47d3a22e7a22c59aa669cbac7aa78f33ffd683b33440c62bc26bccbf144e37"
REVIEWED = "bf5b7330947377659e1e17c342cc8407fbc9432aa97cb6eb91243fb44e8527f1"
EFFECTS = "21d9e6b12e6d9ce5b8f709c090226023e133844990ce5fba4fa55792a94121a4"
PRIOR = "1f34249be271e48406609d2569fa05071589b481e3ddaa87c58a087c2255167e"
OPEN = "16ae98ab68c48de82ed24f8c73e8f112f201dcaa8747ba36943cb0bbcf743a28"
TRANSITIONS = "171875dcaef56167e69ce65c11c62f1b9354517a85e126c374ed1cbeaf90f6d9"
CONTRACTS = "751e22a01b6da97d56063bd0cddbab375a8977ff521973ee3e7aca78936060fd"
TYPES = {
    "int": "INTEGER", "int4": "INTEGER", "bigInt": "BIGINT", "int8": "BIGINT", "bool": "BOOLEAN",
    "numeric": "NUMERIC", "date": "DATE", "text": "TEXT", "varchar": "VARCHAR", "name": "NAME",
    "timestamptz": "TIMESTAMP WITH TIME ZONE", "float8": "DOUBLE PRECISION",
}
OIDS = {"INTEGER": 23, "BIGINT": 20, "BOOLEAN": 16, "NUMERIC": 1700, "DATE": 1082, "TEXT": 25,
        "VARCHAR": 1043, "NAME": 19, "TIMESTAMP WITH TIME ZONE": 1184, "DOUBLE PRECISION": 701,
        "INTEGER[]": 1007, "NUMERIC[]": 1231}


def digest(x):
    return sha256(json.dumps(x, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def changed():
    rows = corpus()
    require(digest([rows[i] for i in IDS]) == SOURCES, "unexpected routine cohort")
    return {rows[i]: ("valid", None) for i in IDS if i not in DEFERRED}


def typename(t):
    if isinstance(t, str):
        return TYPES[t]
    if "array" in t:
        return typename(t["array"]["element"]) + "[]"
    require(t["named"]["schema"] is None, t)
    return TYPES[t["named"]["identifier"]]


def effect(cmd):
    require(all(not t["modifiers"] for t in cmd["types"]), cmd)
    return dict(kind="conditional-routine-removal", schema=cmd["schema"], name=cmd["name"], target=cmd["kind"],
                inputTypes=[typename(t["name"]) for t in cmd["types"]],
                whenAbsent="unchanged" if cmd["ifExists"] else "excluded",
                whenPresent="remove-exact-identity", survivors="preserve-order-and-revalidate",
                requiresNoDependents=True)


def inspect(item):
    doc = item["static"]
    cmd = item["ast"]["dropRoutine"]["command"]
    concrete_fields = {"outputRoutineRegistry", "routineDropped", "outputCatalog", "catalogUnchanged", "diagnostic"}
    require(doc["status"] == "valid" and doc["evidence"] == "declarative-derivation"
            and doc["typePrecision"] == "exact" and doc["staticContract"]["kind"] == "registry-drop-prerequisites"
            and doc["profile"] == "sqlean-pg16-drop-routine-v0.1" and doc["externalConditions"]
            and doc["outputColumns"] == doc["outputCollations"] == []
            and doc["routineEffect"] == effect(cmd) and doc["staticContract"]["command"] == cmd
            and concrete_fields.isdisjoint(doc), ("conditional DROP", item["canonical"], doc))


def reviewed(args, path):
    texts = corpus()
    sources = [texts[i] for i in IDS]
    left = typed(args.binary, path, sources, {"tables": []})
    forms = [r["canonical"] for r in left]
    triples = list(zip(IDS, sources, forms, strict=True))
    require(digest(triples) == REVIEWED, "unreviewed upstream routine removal")
    right = typed(args.binary, path, forms, {"tables": [], "rawModeVariables": []})
    require(digest([r["static"]["staticContract"] for r in left]) == CONTRACTS, "prerequisites changed")
    deferred = [r["static"] for i, r in zip(IDS, left, strict=True) if i in DEFERRED]
    if not args.baseline:
        # The procedure-transition gate replays these signatures and their
        # dependency graphs. Pin those decisions before restoring the old requests.
        from check_procedure_transitions_cli import previous
        require(len(deferred) == 48 and digest(deferred) == TRANSITIONS, "projected DROP drift")
        deferred = [previous(row) for row in deferred]
    require(digest(deferred) == OPEN, "deferred DROP drift")
    if args.baseline:
        require(digest([r["static"] for r in left]) == PRIOR, "prior DROP drift")
    tested = []
    for (i, q, form), a, b in zip(triples, left, right, strict=True):
        require(a["ast"] == b["ast"] and a["static"] == b["static"] and b["canonical"] == form, i)
        checked_report(args.binary, path, q, a["static"])
        cmd = a["ast"]["dropRoutine"]["command"]
        if i not in DEFERRED:
            tested.append((i, q, form, effect(cmd)))
            if not args.baseline:
                inspect(a)
    require(len(tested) == 223 and digest(tested) == EFFECTS, "conditional identity drift")
    return tested


def declaration(name, types, procedure=False):
    require(re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]*", name) and all(t in OIDS for t in types), name)
    signature = f'public."{name}"({", ".join(types)})'
    head = f"PROCEDURE {signature}" if procedure else f"FUNCTION {signature} RETURNS integer"
    return f"CREATE {head} LANGUAGE SQL AS $$SELECT 1$$"


def registry(definitions, may=True, clear=True):
    return dict(tables=[], routineRegistry=dict(searchPath=["public"], definitions=definitions,
                dropConditions=dict(mayDropAll=may, noDependents=clear)))


def declarations(plan):
    # Place the matching definition between two unrelated overloads of the same name.
    name = plan["name"]
    require(plan["schema"] is None and len(plan["inputTypes"]) < 5, plan)
    return [declaration(name, ["INTEGER"] * 5),
            declaration(name, plan["inputTypes"], plan["target"] == "procedure"),
            declaration(name, ["INTEGER"] * 6)]


def concrete(binary, path, cases):
    for present, may in [(False, True), (True, True), (True, False)]:
        for offset in range(0, len(cases), 24):
            texts, contexts, expected = [], [], []
            for i, q, form, plan in cases[offset:offset+24]:
                defs = declarations(plan)
                rest = [defs[0], defs[2]]
                for text in (q, form):
                    texts.append(text)
                    contexts.append(registry(defs if present else rest, may=may))
                    expected.append((i, plan["whenAbsent"] == "unchanged", registry(rest)["routineRegistry"]))
            answers = typed(binary, path, texts, {"statementContexts": contexts})
            for (i, guard, after), item in zip(expected, answers, strict=True):
                doc = item["static"]
                require("routineEffect" not in doc and "staticContract" not in doc, (i, doc))
                if not may:
                    require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "drop_routine_conditions"
                            and "outputRoutineRegistry" not in doc, (i, doc))
                elif present or guard:
                    require(doc["status"] == "valid" and doc["routineDropped"] is present
                            and doc["outputRoutineRegistry"] == after, (i, doc))
                else:
                    require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "drop_routine_missing", (i, doc))


def inventory(db, name):
    return db.execute("""SELECT oid, prokind, proargtypes::oid[] FROM pg_proc
        WHERE pronamespace='public'::regnamespace AND proname=%s ORDER BY oid""", (name,)).fetchall()


def observe(db, text, name, expected, survivors, *, guest=False, cascade=False):
    import psycopg
    before = inventory(db, name)
    state = "00000"
    with db.transaction(force_rollback=True):
        if guest:
            db.execute("SET LOCAL ROLE drop_guest")
        try:
            db.execute(text, prepare=True)
        except psycopg.Error as exc:
            state = exc.sqlstate
        else:
            require(inventory(db, name) == survivors, (text, survivors))
            if cascade:
                require(db.execute("SELECT to_regclass('public.has_dep') IS NULL").fetchone() == (True,), text)
    require(state == expected and inventory(db, name) == before, (text, expected, state))
    if cascade:
        require(db.execute("SELECT to_regclass('public.has_dep') IS NOT NULL").fetchone() == (True,), text)


def native(db, cases):
    db.execute("CREATE ROLE drop_owner NOLOGIN")
    db.execute("CREATE ROLE drop_guest NOLOGIN")
    db.execute("GRANT CREATE ON SCHEMA public TO drop_owner")
    db.execute("SET LOCAL ROLE drop_owner")
    db.execute("SET LOCAL search_path=pg_catalog,public")
    for i, q, form, plan in cases:
        name = plan["name"]
        defs = declarations(plan)
        kind = "p" if plan["target"] == "procedure" else "f"
        target = (kind, [OIDS[t] for t in plan["inputTypes"]])
        for present in (False, True):
            with db.transaction(force_rollback=True):
                for definition in (defs if present else [defs[0], defs[2]]):
                    db.execute(definition, prepare=True)
                before = inventory(db, name)
                expected = [("f", [23] * 5)] + ([target] if present else []) + [("f", [23] * 6)]
                require([row[1:] for row in before] == expected, (i, before))
                state = "00000" if present or plan["whenAbsent"] == "unchanged" else "42883"
                for text in (q, form):
                    observe(db, text, name, state, [before[0], before[-1]])
                    if present:
                        observe(db, text, name, "42501", [], guest=True)
            require(inventory(db, name) == [], (i, "rollback"))


def controls(args, path, db):
    definition = declaration("gone", ["INTEGER"])
    db.execute(definition)
    keep = inventory(db, "gone")
    require(len(keep) == 1 and keep[0][1:] == ("f", [23]), keep)
    # Pin both spellings independently of the parser before native execution.
    checks = [
        ("FUNCTION", "integer", "", True, True, "00000", None),
        ("ROUTINE", "integer", "", True, True, "00000", None),
        ("FUNCTION IF EXISTS", "text", "", False, True, "00000", None),
        ("PROCEDURE IF EXISTS", "integer", "", True, True, "42809", "drop_routine_kind"),
        ("FUNCTION IF EXISTS", "integer", "", False, True, "42501", "drop_routine_conditions"),
        ("FUNCTION", "integer", "", True, False, "2BP01", "drop_routine_conditions"),
        ("FUNCTION", "integer", " CASCADE", True, False, "00000", "drop_routine_conditions"),
    ]
    for kind, typ, suffix, may, clear, state, code in checks:
        if not clear and not suffix:
            db.execute("CREATE VIEW public.has_dep AS SELECT public.gone(1) AS v")
        pair = [f"DROP {kind} public.gone({typ}){suffix}",
                f'DROP {kind} "public"."gone"({typ.upper()}){suffix};']
        row, replay = typed(args.binary, path, pair, {"tables": []})
        require(row["canonical"] == replay["canonical"] == pair[1] and row["ast"] == replay["ast"]
                and row["static"] == replay["static"], pair)
        if args.baseline:
            require(row["static"]["diagnostic"]["code"] == "call_environment", pair)
        else:
            inspect(row)
        require(assurance(args.binary, pair[1], "contract", path) == row["static"], pair)
        checked_report(args.binary, path, pair[1], row["static"])
        reports = typed(args.binary, path, pair, registry([definition], may, clear))
        require(reports[0]["static"] == reports[1]["static"], pair)
        doc = reports[0]["static"]
        require(assurance(args.binary, pair[0], "contract", path) == doc, pair)
        checked_report(args.binary, path, pair[0], doc)
        skipped = typ == "text"
        if code:
            status = "invalid" if code == "drop_routine_kind" else "unsupported"
            require(doc["status"] == status and doc["diagnostic"]["code"] == code
                    and "outputRoutineRegistry" not in doc, (pair, doc))
        else:
            after = registry([definition] if skipped else [], may, clear)
            require(doc["status"] == "valid" and doc["routineDropped"] == (not skipped)
                    and doc["outputRoutineRegistry"] == after["routineRegistry"], (pair, doc))
        for text in pair:
            observe(db, text, "gone", state, keep if skipped else [], guest=not may, cascade=bool(suffix))


def stock_controls(args, path, db):
    excluded = ["DROP FUNCTION abs(integer)", "DROP FUNCTION _pg_unknown(integer)",
                "DROP FUNCTION other.gone(integer)"]
    # The application context still needs a complete routine registry.
    for item in typed(args.binary, path, excluded, {"tables": [], "rawModeVariables": ["v"]}):
        doc = item["static"]
        require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "call_environment"
                and "routineEffect" not in doc, doc)
    if not args.baseline:
        stock = typed(args.binary, path, excluded, {"tables": []})
        for sql, item, expected in zip(excluded, stock, ["2BP01", "42883", "3F000"], strict=True):
            doc = item["static"]
            require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + expected
                    and doc["externalConditions"] and "routineEffect" not in doc, doc)
            observe(db, sql, "abs", expected, [])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "snapshot.json"
        cases = reviewed(args, path)
        require(Counter(p["target"] for _, _, _, p in cases) == {"function": 216, "procedure": 6, "routine": 1}
                and len(changed()) == len(cases) and sum(p["whenAbsent"] == "unchanged" for _, _, _, p in cases) == 7
                and sum(" CASCADE" in form for _, _, form, _ in cases) == 9, "unexpected removal mix")
        concrete(args.binary, path, cases)
        with local_cluster(args.local_bin.resolve()) as db, db.transaction(force_rollback=True):
            stock_controls(args, path, db)
            native(db, cases)
            controls(args, path, db)
    mode = "271 prior open" if args.baseline else "223 registry effects / 48 projected transitions"
    print(f"Routine removal {mode}, 223 absent, 223 authorized, 223 denied, 7 controls, "
          "both SQL spellings on PostgreSQL 16.15")


if __name__ == "__main__":
    main()
