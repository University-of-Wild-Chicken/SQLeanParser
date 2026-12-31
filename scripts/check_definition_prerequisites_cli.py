#!/usr/bin/env python3
"""Universal definition refusals and exact namespace errors on PostgreSQL 16.15.

Replay only reviewed aggregate, operator and type definitions in a private
rollback-only fixture. A successful shell is compared by name and owner.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import copy
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES
from check_base_types_cli import snapshot_query
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import EMPTY, probes
from check_typed_raw_modes_cli import typed

CALLS = (322, 323, 324, 2661, *range(2663, 2667), 2668, *range(2686, 2793),
         *range(4131, 4135), *range(13581, 13592))
TYPES = (32, 89, 325, 2669, 2670, *range(2959, 2964), *range(4345, 4445))
CALL_DIGEST = "68ff4d60ba78357d2299c1f5320da8398238a8950158cb40a022487f65f7cc17"
TYPE_DIGEST = "ee83995fecedf35f89b182eab0c568ce1290f102f526a43ab2044db3b55076bb"
CALL_PROFILE = "sqlean-pg16-aggregate-operator-creation-v0.1"
TYPE_PROFILE = "sqlean-pg16-base-types-v0.1"
NAMES = ["abort", "between", "witness_1"]
READER = "CREATE ROLE transient_reader NOLOGIN"
ACT = "SET LOCAL ROLE transient_reader"
REGISTER = [
    READER,
    "CREATE SCHEMA witness_1", "CREATE SCHEMA abort", "CREATE SCHEMA between",
    "CREATE TYPE public.witness_1 AS (n integer)",
    "CREATE DOMAIN public.abort AS integer", "CREATE DOMAIN public.between AS integer",
    "CREATE TYPE witness_1.witness_1 AS (n integer)",
    "CREATE DOMAIN abort.witness_1 AS integer", "CREATE DOMAIN between.witness_1 AS integer",
    "CREATE AGGREGATE public.witness_1(integer) (sfunc=int4pl, stype=integer, initcond='0')",
    "CREATE OPERATOR public.~ (rightarg=integer, function=int4um)",
]
CONTEXTS = {
    "empty": [],
    "matched": REGISTER,
    "shadow": REGISTER + ["SET LOCAL search_path=abort,public"],
    "denied": [READER, ACT],
    "reader": REGISTER + [ACT],
    "creator": REGISTER + ["GRANT USAGE, CREATE ON SCHEMA witness_1,public TO transient_reader", ACT],
    "no_path": ["SET LOCAL search_path=''"],
}
CONTROL = [
    ("CREATE OPERATOR public.## (LEFTARG=absent)", "42P13"),
    ("CREATE OPERATOR public.## (RIGHTARG=int)", "42P13"),
    ("CREATE AGGREGATE public.foo(missing) (STYPE=integer)", "42P13"),
    ("CREATE AGGREGATE public.foo(missing) (SFUNC=absent)", "42P13"),
    ("CREATE AGGREGATE public.foo (BASETYPE=missing)", "42P13"),
    ("CREATE AGGREGATE public.foo (STYPE1=int)", "42P13"),
    ("CREATE AGGREGATE public.foo (SFUNC1=int4pl)", "42P13"),
    ("CREATE AGGREGATE postgres.public.foo(missing) (ignored)", "42P13"),
    ("CREATE OPERATOR postgres.public.## (ignored)", "42P13"),
    ("CREATE TYPE postgres.public.witness_1", "00000"),
    ("CREATE TYPE otherdb.public.witness_1", "0A000"),
    ("ALTER TYPE public.witness_1 SET (not_known=1)", "42704"),
]
CONTROL_DIGEST = "a8ae4b5acecb539047343accdb96278146cecc4ff6029637fc9309ca326059c4"
# These controls are parsed and checked locally only. The compact
# callable projection now covers the ordinary int4um and int4pl cases.
OUTSIDE = [
    "CREATE OPERATOR public.## (RIGHTARG=int, FUNCTION=int4um)",
    "CREATE OPERATOR public.## (RIGHTARG=int, PROCEDURE=int4um)",
    "CREATE OPERATOR public.## (COMMUTATOR)",
    "CREATE AGGREGATE public.foo(int) (STYPE=int, SFUNC=int4pl)",
    "CREATE AGGREGATE public.foo(BASETYPE=int, STYPE1=int, SFUNC1=int4pl)",
    "CREATE AGGREGATE public.foo(int) (HYPOTHETICAL=bad)",
    "ALTER TYPE public.witness_1 SET (SEND=NONE, ignored=NONE)",
    "ALTER TYPE public.witness_1 SET (ANALYZE=NONE)",
    "CREATE AGGREGATE a.b.c.d(int) (ignored)",
    "CREATE OPERATOR a.b.c.~ (ignored)",
    "ALTER TYPE a.b.c.d SET (ignored=NONE)",
    "CREATE TYPE a.b.c.d",
]
TYPE_READ = """SELECT n.nspname, t.typname, pg_get_userbyid(t.typowner), t.typtype, t.typisdefined,
                      t.typbasetype::int, t.typrelid::int
                 FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace
                WHERE t.typname=ANY(%s) ORDER BY 1,2"""
NAMESPACE = """SELECT json_build_object(
  'actor',current_user, 'superuser',rolsuper,
  'ownedRoles',ARRAY(SELECT rolname FROM pg_roles WHERE pg_has_role(oid,'USAGE') ORDER BY oid),
  'schemas',ARRAY(SELECT nspname FROM pg_namespace ORDER BY oid),
  'usableSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE') ORDER BY oid),
  'createSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'CREATE') ORDER BY oid),
  'creationSchema',current_schema, 'searchPath',current_schemas(true),
  'builtinUsage',ARRAY(SELECT typname FROM pg_type WHERE typnamespace='pg_catalog'::regnamespace AND
                typname IN ('int2','int4','int8','text','varchar','bool') AND has_type_privilege(oid,'USAGE') ORDER BY 1))
  FROM pg_roles WHERE rolname=current_user"""


def digest(obj):
    return hashlib.sha256(json.dumps(obj, separators=(",", ":"), sort_keys=True).encode()).hexdigest()


def snapshot(db):
    ns = db.execute(NAMESPACE).fetchone()[0]
    ns.update(closedNames=NAMES, domains=[], composites=[], bases=[], otherTypes=[], otherRelations=[])
    integer = {"name": "int4", "modifier": -1, "collation": None}
    for schema, name, owner, kind, defined, base, rel in db.execute(TYPE_READ, (NAMES,)):
        ident = {"schema": schema, "name": name}
        if kind == "c" and defined:
            fields = db.execute("""SELECT attname,atttypid::int FROM pg_attribute
                                 WHERE attrelid=%s AND attnum>0 AND NOT attisdropped ORDER BY attnum""", (rel,)).fetchall()
            require(fields == [("n", 23)], ("composite fixture", ident, fields))
            ns["composites"].append({"id": ident, "owner": owner, "independent": True,
                                     "slots": [{"name": "n", "type": integer}]})
        elif kind == "d" and defined:
            require(base == 23, ("domain fixture", ident))
            ns["domains"].append({"id": ident, "owner": owner, "base": integer, "defaultValue": None,
                                  "notNull": False, "values": [], "constraints": []})
        else:
            require(not defined and kind == "p", ("shell fixture", ident))
            ns["otherTypes"].append(ident)
    return {"tables": [], "typeDefinitionState": ns,
            "currentDatabase": db.execute("SELECT current_database()").fetchone()[0]}


def relation_names(db):
    state = db.execute(NAMESPACE).fetchone()[0]
    data = dict(creationSchema=state["creationSchema"], namespaces=state["schemas"],
                searchPath=state["searchPath"], createSchemas=state["createSchemas"])
    for key, catalog, ns, name in (("relations", "pg_class", "relnamespace", "relname"),
                                   ("types", "pg_type", "typnamespace", "typname")):
        data[key] = [list(row) for row in db.execute(
            f"SELECT nspname,{name} FROM {catalog} JOIN pg_namespace n ON n.oid={ns} ORDER BY 1,2")]
    return {"tables": [], "tableNamespace": data, "currentDatabase": "postgres"}


def execute(db, text):
    import psycopg
    with db.transaction(force_rollback=True):
        try:
            result = db.execute(text, prepare=True)
        except psycopg.Error as ex:
            return ex.sqlstate, None
        require(result.statusmessage == "CREATE TYPE", ("unexpected successful declaration", text))
        require(text.startswith("CREATE TYPE "), text)
        rows = [(schema, name, owner) for schema, name, owner, kind, defined, _, _ in db.execute(TYPE_READ, (NAMES,))
                if kind == "p" and not defined]
        require(len(rows) == 1, ("new shell type", text, rows))
        schema, name, owner = rows[0]
        return "00000", {"schema": schema, "name": name, "owner": owner, "defined": False, "kind": "p"}


def native(db, pairs):
    observations = []
    for index, source, form in pairs:
        result = execute(db, source)
        require(result == execute(db, form), ("different PostgreSQL outcome", index, form))
        observations.append(result)
    return observations


def approved(pairs):
    require([i for i, _, _ in pairs] == list(CALLS + TYPES)
            and digest(pairs[:len(CALLS)]) == CALL_DIGEST and digest(pairs[len(CALLS):]) == TYPE_DIGEST,
            "unreviewed definitions")
    for i, source, form in pairs:
        for text in (source, form):
            require(re.fullmatch(r"(?:CREATE (?:OR REPLACE )?(?:OPERATOR|AGGREGATE|TYPE)|ALTER TYPE) [^;\\$]+;?", text),
                    ("unexpected statement", i))


def compare_typed(binary, path, texts):
    entries = []
    for offset in range(0, len(texts), 36):
        batch = texts[offset:offset+36]
        sql = ";\n".join(text.removesuffix(";") for text in batch)
        flags = ["--schema", path] if path else []
        doc = typed(binary, "default", sql, *flags)
        require(doc["status"] == "typed" and len(doc["statements"]) == len(batch), ("script", offset))
        entries.extend(doc["statements"])
    return entries


def paired(binary, path, snapshot, sources):
    if snapshot is not None:
        path.write_text(json.dumps(snapshot))
    else:
        path = None
    left = compare_typed(binary, path, sources)
    forms = [x["canonical"] for x in left]
    right = compare_typed(binary, path, forms)
    for i, (a, b) in enumerate(zip(left, right, strict=True)):
        require(a["ast"] == b["ast"] and a["static"] == b["static"] and a["canonical"] == b["canonical"],
                ("canonical drift", i))
    return forms, [x["static"] for x in left]


FRESH_DIGEST = "4bb9b6e3a9e7bad1a41d81482056dc6c5dd2849435c167fbc64ca8a1e95cd3aa"
OBSERVATIONS = {
    "empty": "2392c25a346cae31eb5a16b1cd1a850133f938e09ebea57a99a1bec8129911e1",
    "matched": "43767ee0e11115ed508bd46106dda23862f7da541ad32f4e6d3732e991600555",
    "shadow": "0012406c5990ab12d7f39e01c669a6e9e81ccc15f4133651df181e65b9010363",
    "denied": "11bda0753789402b2ce6be8ba6b51577f7c90c01e849859db2fd9d3ce9ed0bde",
    "reader": "75db31af8085c7f0db83e9300c538d7313742721a9905f0baff8e1a537ef06a7",
    "creator": "d522610a9d650658c6c95509f7298a0945349629143c213af1c3459ffc70f990",
    "no_path": "d2a865d85c82e26aaddf493fdd45a5ab1a95e8be7aaab75b486cebf96f4b6ab3",
}


def code(row):
    return row.get("diagnostic", {}).get("code")


def direct(binary, path, pairs, rows, *, expanded_indices=()):
    def check(task):
        index, sql, tier, expected = task
        if tier == "checked":
            expected = dict(expected, assurance="executable",
                            status={"valid": "checked", "invalid": "rejected",
                                    "unsupported": "unsupported"}[expected["status"]])
            if expected["status"] == "checked":
                expected.update(typePrecision="family", evidence="checker-acceptance")
                if index in expanded_indices:
                    # The expanded executable checker reports column types
                    # without the basic contract's collation metadata.
                    require(expected["profile"] == "sqlean-basic-select-v0.37"
                            and expected.pop("outputCollations") == [None], (index, expected))
                    expected["profile"] = "sqlean-expanded-v0"
        result = subprocess.run([binary, "--assurance", tier, "--schema", path],
                                input=sql, text=True, capture_output=True, timeout=30)
        require(result.returncode == EXIT_CODES[expected["status"]] and not result.stderr and
                json.loads(result.stdout) == expected, (index, sql, tier, expected, result))

    cases = [(i, sql, tier, expected) for (i, a, b), expected in zip(pairs, rows, strict=True)
             for sql in [a, b] for tier in ["contract", "checked"]]
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(check, cases))


def conditional(entry, expected_code):
    pending = expected_code == "base_type.coverage"
    state = "unsupported" if pending else "invalid"
    condition = entry["staticContract"]
    order = condition["failureOrder"]
    require(entry["status"] == state and code(entry) == expected_code
            and entry["evidence"] == "none" and condition["status"] == state
            and condition["conditions"] and condition["stage"] == "catalog-check"
            and condition["kind"] == "definition-prerequisites"
            and condition["resolution"] == ("registration" if pending else "catalog-independent-refutation")
            and entry.get("refutation") == (None if pending else "all-definition-catalogs")
            and "outputShellType" not in entry and "outputTypeDefinitionState" not in entry, entry)
    inputs = [{"field": "typeDefinitionState", "type": "TypeDefinitionContract.State"}]
    if len(condition["target"]) == 3:
        inputs.append({"field": "currentDatabase", "type": "string"})
    require(inputs == condition["obligations"] and all(step["predicate"] for step in order), entry)
    phases = ["0A000"] if len(inputs) == 2 else []
    if pending:
        phases = ["42501", *phases, "3F000", "42710"]
    elif expected_code == "base_type.io":
        phases = ["42501", *phases, "3F000", "42710", "42P17"]
    elif expected_code == "base_type.attribute":
        phases += ["3F000", "42501", "42704", "42601"]
    else:
        phases += ["3F000", "42501", "42P13"]
    require(phases == [step["sqlstate"] for step in order], entry)
    return phases


def judgment(row, observed, env, profile):
    state, shell = observed
    require(row["profile"] == profile and row["assurance"] == "declarative"
            and row["externalConditions"] and "staticContract" not in row, row)
    if state != "00000":
        require(row["status"] == "invalid" and code(row) == "postgresql." + state
                and row["refutation"] == "definition-namespace" and row["evidence"] == "none"
                and "outputTypeDefinitionState" not in row and "outputShellType" not in row, row)
    else:
        expected = copy.deepcopy(env["typeDefinitionState"])
        expected["otherTypes"].append({k: shell[k] for k in ("schema", "name")})
        require(row["status"] == "valid" and row["evidence"] == "declarative-derivation"
                and row["outputColumns"] == [] and row["outputCollations"] == []
                and row["outputTypeDefinitionState"] == expected and row["outputShellType"] == shell
                and code(row) is None and "refutation" not in row, row)


def stock_shell(row, observed):
    from check_standalone_definitions_cli import inspect, previous
    state, shell = observed
    effect = dict(shell=dict(shell, input=2398, output=2399)) if shell else None
    inspect(row, dict(state=state, effect=effect))
    return previous(row)


def controls(binary, path, db, env):
    sources = [q for q, _ in CONTROL]
    forms, pending = paired(binary, path, EMPTY, sources)
    require(digest(list(zip(sources, forms))) == CONTROL_DIGEST, "unreviewed controls")
    pairs = list(zip(range(len(forms)), sources, forms))
    seen = native(db, pairs)
    require([state for state, _ in seen] == [expected for _, expected in CONTROL], seen)
    direct(binary, path, pairs, pending)
    canonical, rows = paired(binary, path, env, sources)
    require(canonical == forms, "control forms")
    for (q, _), row, initial, obs in zip(CONTROL, rows, pending, seen, strict=True):
        if q.startswith("CREATE TYPE"):
            expected = "base_type.coverage"
            initial = stock_shell(initial, obs)
        elif q.startswith("ALTER TYPE"):
            expected = "base_type.attribute"
        elif q.startswith("CREATE OPERATOR"):
            expected = "callable_definition.implementation"
        else:
            expected = "callable_definition.transition" if "STYPE" in q else "callable_definition.state_type"
        conditional(initial, expected)
        judgment(row, obs, env, TYPE_PROFILE if expected.startswith("base_type") else CALL_PROFILE)
    direct(binary, path, pairs, rows)
    # The missing STYPE and SFUNC are checked after option conversion.
    # Exercise the same precedence in a fresh database and with explicit
    # empty tables. Full-state and permission controls live in
    # check_callable_definitions_cli.py.
    _, fresh = paired(binary, path, None, [OUTSIDE[5]])
    require(fresh[0]["status"] == "invalid" and code(fresh[0]) == "postgresql.42601", fresh)
    for schema in [EMPTY, env]:
        canonical, reports = paired(binary, path, schema, OUTSIDE)
        require(digest(list(zip(OUTSIDE, canonical))) ==
                "a4a4530246c8631ad98b28885c004e3f56a017d59b535b36a29e1eb2d2c470f5", canonical)
        for i, (q, row) in enumerate(zip(OUTSIDE, reports, strict=True)):
            if schema == EMPTY and i in {0, 1, 3, 4}:
                from check_callable_actions_cli import inspect
                plan = inspect(-1, row)
                effect = plan["effect"]
                if i < 2:
                    op, = effect["operators"]
                    require((op["schema"], op["name"], op["left"], op["right"], op["implementation"])
                            == ("public", "##", 0, 23, 212), op)
                else:
                    proc, = effect["routines"]
                    agg, = effect["aggregateRows"]
                    require((proc["schema"], proc["name"], proc["args"], agg["stateType"], agg["trans"])
                            == ("public", "foo", [23], 23, 177), effect)
                continue
            if schema == EMPTY:
                from check_standalone_definitions_cli import inspect, previous
                state = "42704" if i in {6, 7} else "42601"
                require(execute(db, q) == execute(db, canonical[i]) == (state, None), (i, q))
                inspect(row, dict(state=state, effect=None))
                row = previous(row)
            expected = "base_type.coverage" if q.startswith(("ALTER TYPE", "CREATE TYPE")) else "callable_definition.coverage"
            require(row["status"] == "unsupported" and code(row) == expected and "staticContract" not in row, row)


def guards(binary, path, db, env, all_pairs):
    lookup = {i: (i, q, f) for i, q, f in all_pairs}

    def query(schema, ids):
        forms, rows = paired(binary, path, schema, [lookup[i][1] for i in ids])
        require(forms == [lookup[i][2] for i in ids], ids)
        return rows

    # Prior table-only options diagnostics remain exact.
    old = query({"tables": []}, [322, 323, 2791, 2792])
    require(all(row["profile"] == "sqlean-pg16-utility-options-v0.1" and
                row["status"] == "invalid" and code(row) == "postgresql.42P13" for row in old), old)
    lighter = relation_names(db)
    rows = query(lighter, [324, 2668, 4134, 32, 89])
    require([code(row) for row in rows] == ["postgresql.42P13", "callable_definition.implementation",
                                           "postgresql.0A000", "postgresql.42704", "base_type.coverage"], rows)
    conditional(rows[1], "callable_definition.implementation")
    conditional(rows[4], "base_type.coverage")
    no_database = {k: v for k, v in env.items() if k != "currentDatabase"}
    op, create = query(no_database, [4134, 2963])
    conditional(op, "callable_definition.implementation")
    conditional(create, "base_type.coverage")

    def variant(**kwargs):
        return dict(env, typeDefinitionState={**env["typeDefinitionState"], **kwargs})

    attr, create, define = query(variant(closedNames=[]), [32, 89, 325])
    conditional(attr, "base_type.attribute")
    conditional(create, "base_type.coverage")
    conditional(define, "base_type.io")
    for bad in [dict(env, typeDefinitionState={}), dict(env, currentDatabase=""),
                {**env, **lighter}, variant(schemas=["pg_catalog", "public", "public"]),
                variant(superuser="x"), variant(createSchemas=[]),
                variant(otherTypes=[{"schema": "public", "name": "foo"}] * 2)]:
        rows = query(bad, [324, 32, 89])
        require([code(r) for r in rows] == ["callable_definition.coverage", "base_type.coverage", "base_type.coverage"]
                and all(r["status"] == "unsupported" and "staticContract" not in r for r in rows), rows)

    with db.transaction(force_rollback=True):
        db.execute("CREATE TYPE public.witness_1")
        ids = (32, 89, 325)
        observed = native(db, [lookup[i] for i in ids])
        require(observed == [("42704", None), ("42710", None), ("42P17", None)], observed)
        opaque = snapshot(db)
        attr, create, define = query(opaque, ids)
        conditional(attr, "base_type.attribute")
        judgment(create, observed[1], opaque, TYPE_PROFILE)
        conditional(define, "base_type.io")
        # The authoritative full transition sees the undefined shell and
        # can select errors which are undecidable from name occupancy.
        sql = snapshot_query(NAMES, builtin_types=NAMES, routine_names=["int4in"])
        sql = sql.replace("n.nspname IN ('app','later') OR n.nspname='pg_catalog'", "n.nspname='public'")
        full = {"tables": [], "baseTypeState": db.execute(sql).fetchone()[0]}
        prior = query(full, ids)
        for row, (state, _) in zip(prior, observed, strict=True):
            require(row["status"] == "invalid" and code(row) == "postgresql." + state
                    and "staticContract" not in row and row.get("refutation") != "definition-namespace", row)


def replay(binary, path, db):
    cases = probes()
    indices = CALLS + TYPES
    require(all(cases[i]["id"] == str(i) and cases[i]["mode"] == "default" for i in indices), "production IDs")
    sources = [cases[i]["sql"] for i in indices]
    forms, pending = paired(binary, path, EMPTY, sources)
    pairs = list(zip(indices, sources, forms, strict=True))
    approved(pairs)
    from check_standalone_definitions_cli import GENERATED
    shells = [p for p in pairs if p[0] in GENERATED]
    require(len(shells) == len(GENERATED) == 7, shells)
    compact = dict(zip((p[0] for p in shells), native(db, shells), strict=True))
    obligations = [stock_shell(r, compact[i]) if i in compact else r for i, r in zip(indices, pending, strict=True)]
    require(Counter(code(r) for r in obligations) == {"callable_definition.implementation": 34,
            "callable_definition.state_type": 93, "postgresql.42P13": 4,
            "base_type.attribute": 101, "base_type.io": 2, "base_type.coverage": 7},
            "definition boundary counts")
    # These unqualified forms get the same earlier utility diagnostic with
    # or without an empty variable list. Supplying the database name also
    # exercises the ordered namespace and permission obligations for them.
    early = {322, 323, 2791, 2792}
    subset = [pair for pair in pairs if pair[0] in early]
    selected = [q for _, q, _ in subset]
    canonical, plain = paired(binary, path, {"tables": []}, selected)
    require(canonical == [c for _, _, c in subset] and len(plain) == 4, subset)
    utility = dict(zip([i for i, _, _ in subset], plain, strict=True))
    other, definitions = paired(binary, path, {"tables": [], "currentDatabase": "postgres"}, selected)
    require(other == canonical, other)
    direct(binary, path, subset, definitions)
    detailed = dict(zip([i for i, _, _ in subset], definitions, strict=True))
    path.write_text(json.dumps(EMPTY))
    orders = []
    for (i, q, _), entry in zip(pairs, obligations, strict=True):
        if i in early:
            require(entry == utility[i] and entry["status"] == "invalid" and
                    entry["profile"] == "sqlean-pg16-utility-options-v0.1" and
                    entry["refutation"] == "utility-options" and code(entry) == "postgresql.42P13", (i, entry))
            entry = detailed[i]
        if i in CALLS:
            expected = "callable_definition.implementation" if q.startswith("CREATE OPERATOR") else "callable_definition.state_type"
        else:
            expected = ("base_type.attribute" if q.startswith("ALTER TYPE") else
                        "base_type.io" if "(" in q else "base_type.coverage")
        require(entry["profile"] == (CALL_PROFILE if i in CALLS else TYPE_PROFILE), (i, entry))
        orders.append(conditional(entry, expected))
    direct(binary, path, pairs, pending)
    default_forms, default = paired(binary, path, None, sources)
    require(forms == default_forms and digest(list(zip(indices, default))) == FRESH_DIGEST,
            "initial catalog reports changed")
    before = snapshot(db)
    accepted = 0
    for label, setup in CONTEXTS.items():
        with db.transaction(force_rollback=True):
            for stmt in setup:
                db.execute(stmt)
            env = snapshot(db)
            seen = native(db, pairs)
            require(env == snapshot(db) and digest(seen) == OBSERVATIONS[label], ("PostgreSQL drift", label))
            canonical, rows = paired(binary, path, env, sources)
            require(forms == canonical, ("context changed rendering", label))
            selected = {}
            for pair, row, obs, order in zip(pairs, rows, seen, orders, strict=True):
                state, shell = obs
                require(state in order or (state == "00000" and shell and order[-1] == "42710"),
                        ("not a stated resolution", pair[0], state, order))
                judgment(row, obs, env, CALL_PROFILE if pair[0] in CALLS else TYPE_PROFILE)
                accepted += int(state == "00000")
                selected.setdefault((row["profile"], state), (pair, row))
            if label == "empty":
                direct(binary, path, pairs, rows)
            else:
                examples, reports = zip(*selected.values())
                direct(binary, path, examples, reports)
        require(before == snapshot(db), ("leaked changes", label))
    controls(binary, path, db, before)
    guards(binary, path, db, before, pairs)
    require(accepted == 5 and before == snapshot(db), "registration or rollback drift")
    print(f"Definition prerequisites: {len(pairs)} production pairs, 234 catalog-independent refusals, "
          f"7 conditional shell judgments. {len(CONTEXTS) * len(pairs)} PostgreSQL 16.15 pair comparisons "
          f"with supplied inventories, including {accepted} shell registrations. "
          f"{len(CONTROL)} additional native pairs and 3 existing-shell pairs.")


def main():
    import psycopg

    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as root, connection(args) as pg, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres", autocommit=True) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        replay(args.binary, Path(root) / "definitions.json", db)


if __name__ == "__main__":
    main()
