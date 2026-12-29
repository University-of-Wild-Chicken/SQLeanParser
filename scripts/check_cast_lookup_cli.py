#!/usr/bin/env python3
"""Check the standalone PostgreSQL 16.15 cast and transform lookup contracts."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from raw_obligations import deferred
from transition_replay import verdict


EMPTY = {"tables": []}
TYPES = (16, 17, 19, 20, 21, 23, 25, 114, 700, 701, 1042, 1043, 1082, 1083, 1114, 1184, 1186,
         1266, 1560, 1562, 1700, 2950, 3802)
LANGUAGES = {"internal", "sql", "c", "plpgsql"}
RAW = (
    "30a5c2613ac9fa675a41e5987d8ce5f34c619a110c66fc1e5365e5a059fc3219",
    "5e8ba31d711b257be9a710981fbd104a6543b749215f0f46fb4c5df266aa029f",
    "f486c2858c8a5f30d0658486b0bb18f2bbdced3427c48e4e77c4153908ded576",
)
MATRIX = (
    "de186fe1eb2702f03075bf025672a19bef1fa9b9bbe75e1cf2d79a2b9786fed8",
    "78d3aed12fc67760043cf8bbd33f505e7b73622bf5653767e93fd0a8fdc06cb2",
    "3d8db1bdc48bc18fed75147e27ecd689daad670fa0faa5da9779aff5b1eeae1c",
)
RENAMED = (
    "f35ec0f76bb1bca34292f4b09437664dfcb23dfa24cec95616ce77a76048b665",
    "ef610cfae83795dd36a56a60e7cf72cdab497277d177fe61e7c3dbf7e9d7a941",
    "60837da89f4df97d74d5c7d18bdcab2f375cc0b15521477759e3c5418aeee20f",
)
NATIVE = "8a38debe1f08b662efff28f0e1b12ffa97a4e7089d1708faa2877e8e3e7cd3f9"


def previous(row):
    if "castLookup" not in row:
        return row
    return dict(assurance=row["assurance"], diagnostic=row["castLookup"]["priorDiagnostic"],
                evidence="none", profile=row["profile"], staticContract=row["staticContract"],
                status="unsupported")


def replayable(args, path, items, pins):
    docs = typed(args.binary, path, [q for _, q in items], EMPTY)
    pairs = [(i, q, doc["canonical"]) for (i, q), doc in zip(items, docs, strict=True)]
    rows = [doc["static"] for doc in docs]
    actual = digest(pairs), digest([doc["ast"] for doc in docs]), digest([previous(r) for r in rows])
    require(actual == pins, ("unreviewed SQL, AST or previous result", actual))
    rendered = typed(args.binary, path, [form for _, _, form in pairs], EMPTY)
    for before, after in zip(docs, rendered, strict=True):
        require(all(before[k] == after[k] for k in ("ast", "static", "canonical")), before)
    if args.baseline:
        require(all("castLookup" not in row for row in rows), "expected earlier parser")
    else:
        require(all(("castLookup" in row) == (previous(row)["status"] == "unsupported")
                    for row in rows), "lookup coverage changed")
    return pairs, rows


def inventory(db):
    raw_types = db.execute("""
        SELECT oid, typname, typarray, typlen, typbyval, typalign
        FROM pg_type WHERE oid = ANY(%s) AND typnamespace=11 AND typtype='b' AND typisdefined
           AND pg_has_role(typowner,'USAGE') AND has_type_privilege(oid,'USAGE')
        ORDER BY oid""", (list(TYPES),)).fetchall()
    require(digest(raw_types) == "e6d04f08217d00a65344ff1e0442041936b6e5055162772959c2f26a05240b12", raw_types)
    types = {oid: dict(oid=oid, schema="pg_catalog", name=name, kind="b", owned=True, usage=True,
                       defined=True, pinned=oid < 12000, arrayOid=array, isArray=False,
                       length=size, byValue=byval, alignment=align)
             for oid, name, array, size, byval, align in raw_types}
    raw_casts = db.execute("""
        SELECT oid, castsource, casttarget, castfunc, castcontext, castmethod
        FROM pg_cast WHERE castsource = ANY(%s) AND casttarget = ANY(%s)
        ORDER BY oid""", (list(TYPES), list(TYPES))).fetchall()
    require(digest(raw_casts) == "0333e165d282fa12e7f0d20302559def1ec31192c2acb19ad3c0dab457720f0e", raw_casts)
    ids = [row[0] for row in raw_casts]
    require(not db.execute("""SELECT FROM pg_depend
        WHERE (classid='pg_cast'::regclass AND objid = ANY(%s)) OR
              (refclassid='pg_cast'::regclass AND refobjid = ANY(%s))""", (ids, ids)).fetchall(),
        "unexpected dependencies on initial cast rows")
    casts = {(a, b): dict(oid=oid, source=a, target=b, method=method, context=ctx,
                          function=fn or None, dependencies=[], pinned=oid < 12000,
                          extension=False, dependents=False, dependentCount=0)
             for oid, a, b, fn, ctx, method in raw_casts}
    require(set(r[0] for r in db.execute("SELECT lanname FROM pg_language")) == LANGUAGES and
            not db.execute("SELECT FROM pg_transform").fetchall(), "unexpected languages or transforms")
    return types, casts


def observe(db, query):
    import psycopg
    notices = []

    def capture(message):
        notices.append(message.sqlstate)

    db.add_notice_handler(capture)
    try:
        with db.transaction(force_rollback=True):
            db.execute(query)
            # The only successes skip absent objects. Check inside the
            # transaction before the surrounding rollback can hide an edit.
            require(not db.execute("SELECT FROM pg_transform").fetchall() and
                    db.execute("SELECT count(*) FROM pg_cast WHERE castsource = ANY(%s) AND "
                               "casttarget = ANY(%s)", (list(TYPES), list(TYPES))).fetchone() == (85,), query)
        return "00000", notices
    except psycopg.Error as error:
        return error.sqlstate, notices
    finally:
        db.remove_notice_handler(capture)


def inspect(db, row, state, types, casts, ids=None):
    action = row["castLookup"]
    plan = row["staticContract"]
    require(action["kind"] == plan["action"] and plan["kind"] == "conversion-prerequisites" and
            action["sqlstate"] == (None if state == "00000" else state) and
            verdict(state) == (row["status"], code(row)) and row["externalConditions"] and
            row.get("catalogUnchanged", False) == (state == "00000"), row)
    before = action["before"]
    require(action["after"] == (before if state == "00000" else None), action)
    found = [t["oid"] for t in before["types"]]
    if ids is not None:
        require(found == list(dict.fromkeys(ids)), (ids, action))
    require(len(found) in (1, 2), action)
    key = (found[0], found[-1])
    names = []
    if plan["action"] == "create-cast":
        names = [plan["routines"][0]["path"][-1]]
        require(not db.execute("SELECT FROM pg_proc WHERE proname=%s", names).fetchall(), names)
    if plan["language"]:
        require(plan["language"] not in LANGUAGES, plan)
    cast = casts.get(key) if plan["action"].endswith("-cast") else None
    require(before == dict(types=[types[oid] for oid in found], closedTypes=[types[oid]["name"] for oid in found],
                           superuser=True, searchPath=["pg_catalog", "public"], usableSchemas=["pg_catalog", "public"],
                           closedFunctions=names, functions=[], languages=[], transforms=[],
                           casts=[cast] if cast else []), (action, key, cast))


def matrix(args, path, db, types, casts):
    # Both guarded and unguarded removals for every ordered pair. Pinned
    # rows must survive CASCADE. Bound catalog names come from the pinned list.
    cases = [(f"{a}/{b}/{guard}", f'DROP CAST {"IF EXISTS " if guard else ""}'
              f'(pg_catalog."{types[a]["name"]}" AS pg_catalog."{types[b]["name"]}") CASCADE')
             for a in TYPES for b in TYPES for guard in (0, 1)]
    pairs, rows = replayable(args, path, cases, MATRIX)
    counts = Counter()
    for (label, src, dst), row in zip(pairs, rows, strict=True):
        a, b, guard = map(int, label.split("/"))
        expected = "2BP01" if (a, b) in casts else ("00000" if guard else "42704")
        state, notes = observe(db, src)
        require(state == expected and (state, notes) == observe(db, dst), (label, state, notes))
        if "castLookup" in row:
            inspect(db, row, state, types, casts, (a, b))
        elif "conversionTransition" in row:
            require(verdict(state) == (row["status"], code(row)), row)
        else:
            require(args.baseline and row["status"] == "unsupported", row)
        counts[state] += 1
    require(counts == {"2BP01": 170, "42704": 444, "00000": 444}, counts)
    require(sum(previous(row)["status"] == "unsupported" for row in rows) == 1010, "control count")
    return counts


def alternatives(args, path, db, types, casts, expected):
    # Vary handler spelling and language while retaining their absence.
    renamed = [(label, sql.replace("witness_1", "lang_no_handlers").replace("AUTHORIZATION", "public.not_installed"))
               for label, sql in deferred("conversion.catalog") if "AUTHORIZATION" in sql or "witness_1" in sql]
    pairs, rows = replayable(args, path, renamed, RENAMED)
    require(len(pairs) == 61, len(pairs))
    for (label, src, dst), row in zip(pairs, rows, strict=True):
        state, notes = observe(db, src)
        require((state, notes) == observe(db, dst) == expected[label], (label, state, notes))
        if not args.baseline:
            inspect(db, row, state, types, casts)
    # These are outside the scalar matrix. The first six require a
    # separate routine inventory before deciding the first error.
    outside = [
        "CREATE CAST (smallint AS int) WITH FUNCTION abs",
        "CREATE CAST (smallint AS int) WITH FUNCTION pg_catalog.abs",
        "CREATE CAST (smallint AS int) WITH FUNCTION no_such_namespace.not_installed",
        "CREATE TRANSFORM FOR smallint LANGUAGE plpgsql (FROM SQL WITH FUNCTION x)",
        "CREATE TRANSFORM FOR text LANGUAGE c (FROM SQL WITH FUNCTION x)",
        "DROP TRANSFORM FOR numeric LANGUAGE sql",
        "DROP CAST (int[] AS varchar)",
        "DROP CAST (unknown AS int)",
        "DROP CAST (timestamp AS money)",
        "DROP CAST (public.int4 AS varchar)",
    ]
    from check_initial_control_conversions_cli import previous as before_control
    from check_postgresql_bootstrap_cli import fingerprint
    from check_stock_callable_analysis_cli import previous as before_callable
    prior = []
    for sql, r in zip(outside, typed(args.binary, path, outside, EMPTY), strict=True):
        row = r["static"]
        # These four DROP targets are outside the scalar matrix but
        # resolvable under the full bootstrap type and cast identities.
        if not args.baseline and sql.startswith("DROP CAST"):
            require(observe(db, sql) == ("42704", []) and row["controlConversion"]["rule"] == "lookup",
                    ("stock drop lookup", sql, row))
            row = before_control(row, "42704")
        elif not args.baseline:
            state, notes = observe(db, sql)
            require((state, notes) == observe(db, r["canonical"]) and not notes and
                    "castLookup" not in row, (sql, state, notes))
            row = before_callable(row, "conversionDDL", state)
        require("castLookup" not in row and row["status"] == "unsupported", r)
        prior.append(row)
    if not args.baseline:
        for item in typed(args.binary, path, outside[:6], dict(EMPTY, rawModeVariables=["v"])):
            row = item["static"]
            require(row["status"] == "unsupported" and row["diagnostic"]["code"] == "conversion.catalog"
                    and "callableAnalysis" not in row and "castLookup" not in row, row)
        require(fingerprint(prior) == "e8ec62ce8a3803c5e174ae6e5127f4b16ef2eb7f8610d6b659b7b993c55b6538",
                "earlier scalar lookup boundaries changed")


def contexts(args, path, pairs, rows):
    texts = [src for _, src, _ in pairs]
    raw = typed(args.binary, path, texts, dict(EMPTY, rawModeVariables=[]))
    require([d["static"] for d in raw] == rows, "empty raw variables")
    for context in [dict(unknown=True), dict(conversionState={}), dict(rawModeVariables=["x"])]:
        for d in typed(args.binary, path, texts, dict(EMPTY, **context)):
            require("castLookup" not in d["static"], d["static"])
    if args.baseline:
        return
    frames = [dict(EMPTY, conversionState=r["castLookup"]["before"]) for r in rows]
    for queries in (texts, [dst for _, _, dst in pairs]):
        docs = typed(args.binary, path, queries, dict(statementContexts=frames))
        for projected, result in zip(rows, docs, strict=True):
            explicit = result["static"]
            require("castLookup" not in explicit and explicit["status"] == projected["status"] and
                    code(explicit) == code(projected) and
                    explicit.get("outputConversionState") == projected["castLookup"]["after"], explicit)
    # A complete overriding state without the pinned pg_cast row
    # changes a protected address into a missing one.
    i = next(i for i, r in enumerate(rows) if code(r) == "postgresql.2BP01")
    changed = dict(frames[i]["conversionState"], casts=[])
    doc, = typed(args.binary, path, [texts[i]], dict(EMPTY, conversionState=changed))
    require("castLookup" not in doc["static"] and code(doc["static"]) == "postgresql.42704", doc)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    binary = sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "schema.json"
        pairs, rows = replayable(args, path, deferred("conversion.catalog"), RAW)
        direct(args.binary, path, pairs, rows)
        contexts(args, path, pairs, rows)
        records = []
        with local_cluster(args.local_bin) as db:
            types, casts = inventory(db)
            for (label, src, dst), row in zip(pairs, rows, strict=True):
                state, notices = observe(db, src)
                require((state, notices) == observe(db, dst), (label, state, notices))
                if not args.baseline:
                    inspect(db, row, state, types, casts)
                records.append((label, state, notices))
            require(digest(records) == NATIVE, ("cast lookup observations", digest(records)))
            controls = matrix(args, path, db, types, casts)
            alternatives(args, path, db, types, casts, {k: (s, notes) for k, s, notes in records})
            require(inventory(db) == (types, casts), "changed inventory")
    require(binary == sha256(args.binary.read_bytes()).hexdigest(), "changed parser")
    counts = Counter(state for _, state, _ in records)
    if args.report_json:
        result = dict(parserSha256=binary, baseline=args.baseline, postgres=160015,
                      pairSha256=RAW[0], treeSha256=RAW[1], priorSha256=RAW[2], nativeSha256=NATIVE,
                      records=records, counts=counts, matrix=controls, matrixSha256=MATRIX[0],
                      renamedSha256=RENAMED[0])
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(len(records), "cast and transform decisions", counts, "and", sum(controls.values()), "directed DROP controls")


if __name__ == "__main__":
    main()
