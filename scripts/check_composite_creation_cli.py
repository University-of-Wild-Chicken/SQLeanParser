#!/usr/bin/env python3
"""Check compact composite type creation against PostgreSQL 16.15 physical fields."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY, corpus

IDS = (7715, *range(7730, 7733), *range(7735, 7741), 7743, 7744, 7745, 7749, 7750, 7753,
       7755, 7756, 7757, 7760, 7762, *range(7765, 7770), *range(7772, 7778), *range(7780, 7784),
       7788, 8270, 28779, 28780, 28782, 28784, *range(28786, 28794), 28795, 28798, 28803,
       28805, 28807, 28808, 28809, 28811, 28812, 28817, 28818, *range(28820, 28826),
       *range(28828, 28835), 28844, 28850)
OPEN = {7732, 7744, 7745, 7766, 7767, 7788, 28793, 28817, 28818, 28821}
PINS = ("f62a6788107fe7d0d45bedd7de5f8ea18db493412881c9a4bea2597e9da3cec8",
        "534225ae012fb6ce33aae3d65dcf7a0f5e5b1de95d2be0c836abe91833e40304",
        "0c86b83f01574fdc7b4af17d0a7f526c07013b8305e8d064435fc65e23a606eb")
HELD = "ceaa58b2f0f1c6287aa8593317b6b729606f22df3e008ebd3f4bf2496a2253d9"
CONTROL_HELD = "abf3407570b8c2b84a31effbec05a6258778b3aeec876d06872acdabcd06ab65"
CONTROL_PINS = ("759501a575455af91b0d120be87f6ae5fcb9e6cce803606b9cbb3845565b9b13",
                "13dae0e68f64abfb369c5120d9737ff484f5848323edc111e5b86602c4b5e9ca",
                "003b2686d16dc6ff22a88b9470d2bcb89e5c038df277b572ff78e4eb4a708c52")
CONTROLS = [
    'CREATE TYPE pair AS (a int4, b varchar(5), c text[], d numeric(19, 4), e timestamp)',
    'CREATE TYPE pair AS (a pg_catalog.bool, b pg_catalog.int4, c int[] , d double precision)',
    'CREATE TYPE pair AS (ctid int, val jsonb, plain real, a timestamptz)',
    'CREATE TYPE pair AS (x int, x text)',
    'CREATE TYPE pair AS (a missing_type)',
    'CREATE TYPE pair AS (a public.int4)',
    'CREATE TYPE pair AS (a numeric(1001,0))',
    'CREATE TYPE pair AS (a int[][])',
    'CREATE TYPE pair AS (a varchar(0))',
    'CREATE TYPE pair AS (a integer ARRAY[3])',
    'CREATE TYPE "Mixed Type" AS ("Case" bigint, "and" text)',
    'CREATE TYPE "' + 'x' * 63 + '" AS (a int)',
    'CREATE TYPE pair AS (a text)',
]
CONTROL_CODES = ("00000", "00000", "00000", "42701", "42704", "42704", "22023",
                 "00000", "22023", "00000", "00000", "00000", "00000")
CONTROL_PLANS = {0, 1, 2, 9, 10, 12}


def changed():
    texts = corpus()
    return {texts[i]: ("valid", None) for i in IDS if i not in OPEN}


def check_plan(row, target, slots):
    plan = row["staticContract"]
    require(row["status"] == plan["status"] == "valid" and row["profile"] == "sqlean-pg16-type-definitions-v0.1"
            and row["evidence"] == "declarative-derivation" and row["typePrecision"] == "exact"
            and row["outputColumns"] == row["outputCollations"] == [] and
            not {"outputTypeDefinitionState", "catalogUnchanged", "outputComposite", "diagnostic"} & row.keys(),
            row)
    require(plan["conditions"] == row["externalConditions"] and plan["conditions"]
            and plan["kind"] == "type-prerequisites" and plan["resolution"] == "conditional-creation"
            and plan["action"] == "create-composite" and plan["stage"] == "catalog-check" and plan["target"] == target
            and plan["checkOrder"] == ["creation schema and CREATE", "name occupancy", "duplicate field names",
                                       "field types and USAGE"]
            and plan["obligations"] == [dict(field="typeDefinitionState", type="TypeDefinitionContract.State")],
            plan)
    usage = []
    for slot in slots:
        name = slot["type"]["name"]
        if name.startswith("_"):
            usage.append(name[1:])
        usage.append(name)
    require(plan["effect"] == dict(kind="createComposite", owner="current-user", slots=slots, independent=True,
                                   arrayName="_" + target[-1], builtinUsage=list(dict.fromkeys(usage))), plan)


def execute(db, text):
    from psycopg import Error
    try:
        with db.transaction():
            db.execute(text, prepare=True)
        return "00000"
    except Error as exc:
        return exc.sqlstate


def native(db, text, expected):
    with db.transaction(force_rollback=True):
        state = execute(db, text)
        require(state == expected, (text, expected, state))
        if state != "00000":
            return dict(sqlstate=state)
        # Only one user-defined composite is present during each rollback.
        rel, ns, name, array, owner, standalone = db.execute("""
            SELECT c.oid, CASE WHEN n.oid=pg_my_temp_schema() THEN 'pg_temp' ELSE n.nspname END,
                   t.typname, ar.typname, pg_get_userbyid(t.typowner),
                   NOT EXISTS (SELECT FROM pg_class WHERE reloftype=t.oid)
            FROM pg_class c JOIN pg_type t ON c.reltype=t.oid AND c.oid=t.typrelid
            JOIN pg_type ar ON t.typarray=ar.oid AND ar.typelem=t.oid AND ar.typnamespace=t.typnamespace
            JOIN pg_namespace n ON n.oid=t.typnamespace
            WHERE c.relkind='c' AND c.relnamespace=n.oid AND c.relname=t.typname AND t.typtype='c'
              AND (n.nspname IN ('public','addr_nsp','alter1','tststats') OR n.oid=pg_my_temp_schema())
        """).fetchone()
        fields = db.execute("""
            SELECT attnum, attname, t.typname, atttypmod, c.collname, attndims
            FROM pg_attribute a JOIN pg_type t ON t.oid=a.atttypid
            LEFT JOIN pg_collation c ON c.oid=a.attcollation
            WHERE a.attrelid=%s AND a.attnum>0 AND NOT a.attisdropped AND t.typnamespace=11
            ORDER BY attnum
        """, (rel,)).fetchall()
        slots = [dict(name=n, type=dict(name=t, modifier=m, collation=c)) for _, n, t, m, c, _ in fields]
        require(owner == "creator" and standalone and [f[0] for f in fields] == list(range(1, len(fields)+1)),
                (text, owner, fields))
        require(execute(db, text) == "42710", ("duplicate type", text))
        return dict(sqlstate=state, array=array, dimensions=[f[-1] for f in fields],
                    composite=dict(id=dict(schema=ns, name=name), slots=slots, independent=True, owner=owner))


def catalog(db, names):
    usage = db.execute("""SELECT typname FROM pg_type WHERE typnamespace=11 AND typisdefined
                        AND has_type_privilege(oid,'USAGE') ORDER BY typname COLLATE "C" """).fetchall()
    require(db.execute("SELECT current_user, current_schema, current_schemas(true), "
                       "current_setting('is_superuser')").fetchone() ==
            ("creator", "public", ["pg_catalog", "public"], "off"), "unexpected effective path or owner")
    schemas = ["pg_catalog", "public", "addr_nsp", "alter1", "tststats"]
    for n in schemas:
        require(db.execute("SELECT has_schema_privilege(%s,'USAGE'),has_schema_privilege(%s,'CREATE')",
                           (n, n)).fetchone() == (True, n != "pg_catalog"), n)
    return dict(actor="creator", superuser=False, ownedRoles=[], schemas=schemas, usableSchemas=schemas,
                createSchemas=schemas[1:], creationSchema="public", searchPath=schemas[:2], closedNames=sorted(names),
                builtinUsage=[n for n, in usage], otherTypes=[], otherRelations=[], domains=[], composites=[], bases=[])


def replay(args, path, db, controls=False):
    ids = range(len(CONTROLS)) if controls else IDS
    pins = CONTROL_PINS if controls else PINS
    texts = CONTROLS if controls else corpus()
    sources = [texts[i] for i in ids]
    rows = typed(args.binary, path, sources, EMPTY)
    forms = [r["canonical"] for r in rows]
    triples = list(zip(ids, sources, forms, strict=True))
    require(digest(triples) == pins[0] and digest([r["ast"] for r in rows]) == pins[1],
            "unreviewed composite inputs or spellings")
    unchanged = set(ids) - CONTROL_PLANS if controls else OPEN
    held = [(i, r["static"]) for i, r in zip(ids, rows, strict=True) if i in unchanged]
    if not args.baseline:
        from check_type_transitions_cli import previous
        held = [(i, previous(r) if not controls or i in {4, 5, 6, 7, 8} else r) for i, r in held]
    require(digest(held) == (CONTROL_HELD if controls else HELD), "unrelated static reports changed")
    if args.baseline:
        require(digest([r["static"] for r in rows]) == pins[2], "previous static reports changed")
    rendered = typed(args.binary, path, forms, dict(tables=[], rawModeVariables=[]))
    for a, b in zip(rows, rendered, strict=True):
        require(all(a[k] == b[k] for k in ("ast", "canonical", "static")), a["canonical"])
    direct(args.binary, path, triples, [r["static"] for r in rows])
    evidence, accepted = [], []
    for (i, q, form), entry in zip(triples, rows, strict=True):
        if controls:
            decision, expected = i in CONTROL_PLANS, CONTROL_CODES[i]
        else:
            decision = i not in OPEN
            expected = ("42P16" if i == 7788 else "42704" if i in OPEN and i != 28818 else "00000")
        first = native(db, q, expected)
        require(first == native(db, form, expected), ("stored layout drift", q))
        report = entry["static"]
        if decision:
            row = first["composite"]
            cmd = entry["ast"]["typeDefinition"]["command"]
            target = ([cmd["schema"]] if cmd["schema"] else []) + [cmd["name"]]
            require(row["id"] == dict(schema=cmd["schema"] or "public", name=cmd["name"]) and
                    first["array"] == "_" + cmd["name"] and
                    first["dimensions"] == [int(f["type"]["name"].startswith("_")) for f in row["slots"]],
                    (q, first))
            if not args.baseline:
                check_plan(report, target, row["slots"])
            accepted.append((q, first))
        elif not args.baseline and (not controls or i in {4, 5, 6, 7, 8}):
            from check_type_transitions_cli import stock_report
            stock_report(report, expected)
            if expected == "00000":
                # The compact catalog uses the bootstrap owner. This gate runs as creator.
                require(report["typeTransition"]["composite"] == dict(first["composite"], owner="sqlean_test"), report)
        elif controls and i == 3:
            require(report["status"] == "invalid" and code(report) == "composite.duplicate", report)
        else:
            require(report["status"] == "unsupported" and "effect" not in report.get("staticContract", {}), report)
        evidence.append(dict(index=i, sql=q, canonical=form, native=first, status=report["status"],
                             effect=report.get("staticContract", {}).get("effect")))
    if not args.baseline:
        concrete(args.binary, path, db, accepted)
    return evidence


def concrete(binary, path, db, cases):
    names = {r["composite"]["id"]["name"] for _, r in cases}
    before = catalog(db, names)
    queries = [q for q, _ in cases]
    env = dict(tables=[], typeDefinitionState=before)
    reports = paired(binary, path, env, queries)[1]
    for (q, native_row), report in zip(cases, reports, strict=True):
        comp = native_row["composite"]
        array = dict(schema=comp["id"]["schema"], name=native_row["array"])
        after = dict(before, otherTypes=[array], composites=[comp])
        require(report["status"] == "valid" and report["outputTypeDefinitionState"] == after and
                "staticContract" not in report, (q, report.get("diagnostic")))
    # An explicitly restricted schema overrides the compact assumption.
    denied = dict(env, typeDefinitionState=dict(before, createSchemas=[]))
    for row in paired(binary, path, denied, queries)[1]:
        require(row["status"] == "invalid" and code(row) == "type_definition.privilege", code(row))


def boundaries(binary, path, db):
    # A competing catalog, incomplete USAGE inventory or blocked namespace
    # cannot borrow the conditional certificate.
    query = CONTROLS[0]
    state = catalog(db, {"pair"})
    for missing in ("_text", "text", "numeric", "int4"):
        sparse = dict(state, builtinUsage=[n for n in state["builtinUsage"] if n != missing])
        row, = paired(binary, path, dict(tables=[], typeDefinitionState=sparse), [query])[1]
        require(row["status"] == "unsupported" and code(row) == "type_definition.type", missing)
    occupied = dict(state, otherTypes=[dict(schema="public", name="_pair")])
    for env in (dict(tables=[], typeDefinitionState=occupied), dict(tables=[], rawModeVariables=["x"]),
                dict(tables=[], extra=True), dict(tables=[dict(name="pair", columns=[])])):
        row, = paired(binary, path, env, [query])[1]
        require(row["status"] == "unsupported" and "effect" not in row.get("staticContract", {}), row)
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL ROLE reader")
        require(execute(db, query) == "42501", "reader unexpectedly created a type")
    with db.transaction(force_rollback=True):
        db.execute("CREATE TYPE _pair AS (n integer)")
        require(execute(db, query) == "00000", "array name collision")
        array, = db.execute("SELECT a.typname FROM pg_type t JOIN pg_type a ON t.typarray=a.oid "
                            "WHERE t.oid='public.pair'::regtype").fetchone()
        require(array == "_pair_1", array)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    before = sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "schema.json"
        db.execute("CREATE ROLE creator")
        db.execute("CREATE ROLE reader")
        db.execute("GRANT CREATE ON SCHEMA public TO creator")
        for name in ("addr_nsp", "alter1", "tststats"):
            db.execute(f"CREATE SCHEMA {name} AUTHORIZATION creator")
        db.execute("SET ROLE creator")
        records = replay(args, path, db)
        controls = replay(args, path, db, True)
        if not args.baseline:
            boundaries(args.binary, path, db)
    counts = Counter(r["status"] for r in records)
    require(counts == (dict(unsupported=76) if args.baseline else dict(valid=67, invalid=9)), counts)
    require(before == sha256(args.binary.read_bytes()).hexdigest(), "binary changed during replay")
    if args.report_json:
        report = dict(parserSha256=before, postgres=160015, baseline=args.baseline, counts=counts,
                      pairSha256=PINS[0], treeSha256=PINS[1], records=records, controls=controls)
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("PostgreSQL 16.15 standalone composites", dict(counts), "and 13 controls, both spellings")


if __name__ == "__main__":
    main()
