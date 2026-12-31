#!/usr/bin/env python3
"""Replay CREATE SCHEMA children and query destinations in PostgreSQL 16.15."""
import check_initial_definitions_cli as definitions
import check_initial_transfer_cli as transfer
from check_definition_prerequisites_cli import code, paired
from check_domain_production_pairs_cli import typed
from check_postgresql_grammar_cli import require
from transition_replay import changed_inputs, replay, verdict

INDICES = [
    4082, 4771, 4772, 4773, 4775, 4778, 4808, 4809, 4812, 4813, 4814, 4820, 4821, 4822, 4857,
    4858, 4863, 4882, 4886, 4890, 4891, 4892, 4898, 5936, 6841, 7051, 7300, 7302, 7318, 7343,
    7346, 7364, 7374, 7379, 7404, 7405, 7417, 7468, 7469, 7470, 27171, 27172, 27173, 27174,
    27178, 27179, 28392, 28425, 28444, 28464, 28468, 28501,
]
ERRORS = {
    "22023": [6841], "42883": [7468, 7469, 7470], "3F000": [4898, 7051],
    "42P01": [4891, 4892, 7343, 7346, 7364], "42704": [4778], "42P15": [4771, 4772, 4773, 4775],
}
SCHEMAS = [556, 559, 569, 572, 573, 574, 575, 576, 577, 578, 580, 582]
DESTINATIONS = [
    1990, 1991, 1992, 1993, 1994, 1995, 1996, 2000, 2001, 2002, 2003, 2004, 2005, 2006,
    2012, 2014, 2018, 2029, 2031, 4862, 4863, 4873, 4874, 4882, 4883, 4897, 4898, 4916, 4926,
    5470, 5471, 5472, 5473, 5474, 5475, 5478, 5480, 5482, 5484, 5486, 5488, 18244, 18245,
]
GENERATED = SCHEMAS + DESTINATIONS
GENERATED_ERRORS = {"42P01": [572, 577, 578], "42704": [575, 576, 2012, 2018, 2029, 2031], "26000": [4916, 4926]}
PINS = (
    "f17833121623e87b84b1f143bb7c21792e4b9490c2daff79c72d824f1c528beb",
    "c4c2aa3f650db5ca46534d2d32db981bea866b36eb5421cf54552bfc0f2327d5",
    "fc4a70cf16974af374def2358924b44407ce3eeae215bc46b0eb9f6a0ddf2da0",
    "39cf3dad89e1c81dc7f8489269e2c7fe38df078b57afba7e615895452743fa8f",
)
LIST_SYNTAX = (
    "5a082e00c325054b2afa16f9b6a8c1e1173f96166a75d5a582b787151078405e",
    "6e1d64e20f6ad077f1aa7bfe35e1e9e9d13209ceb1c9408c93aef93db97d2194",
)
PRIOR = {
    "schema.environment": "Supply schemaState with roles, effective privileges and namespaces",
    "query_materialization.coverage": "Supply the relation inventory and effective physical defaults",
    "execute_into.coverage": "Supply the materialization catalog, effective tablespaces, access method and session namespace",
    "namespace_alias": "Catalog metadata cannot treat pg_temp as a distinct physical schema",
    "explain.creation_namespace": "Supply the effective creation namespace and relation inventory",
    "materialization.catalog": "Supply the effective relation, type, storage and index inventory",
}


def changed():
    return changed_inputs(INDICES, ERRORS)


def previous(row):
    if "schemaChildren" in row:
        reason = "schema.environment"
    elif "destinationCreation" in row:
        p = row["staticContract"]
        reason = {"plan": "explain.creation_namespace", "analyze": "materialization.catalog"}.get(
            p["mode"], {"execute": "execute_into.coverage", "select-into": "namespace_alias"}.get(
                p["operation"], "query_materialization.coverage"))
    else:
        return row
    return dict(assurance=row["assurance"], diagnostic=dict(code=reason, message=PRIOR[reason]),
                evidence="none", profile=row["profile"], staticContract=row["staticContract"], status="unsupported")


def original(i, row, generated=True):
    """Check the new judgment before comparing an older prerequisite inventory."""
    ids, errors = (GENERATED, GENERATED_ERRORS) if generated else (INDICES, ERRORS)
    require(i in ids, i)
    state = next((s for s, indices in errors.items() if i in indices), "00000")
    info = row.get("schemaChildren") or row.get("destinationCreation")
    require(info and info["sqlstate"] == state and row["externalConditions"] and
            verdict(state) == (row["status"], code(row)), (i, state, row))
    return previous(row)


def restore_subset(indexed, rows, generated, expected):
    """Recheck each overlap with an older gate before checking its pinned digest."""
    from check_select_dependencies_cli import corpus
    if generated:
        lookup = {i: i for i in GENERATED}
    else:
        texts = corpus()
        lookup = {texts[i]: i for i in INDICES}
    restored = 0
    result = []
    for (i, sql), row in zip(indexed, rows, strict=True):
        pos = lookup.get(i if generated else sql)
        if pos is not None:
            restored += 1
            row = original(pos, row, generated)
        result.append(row)
    require(restored == expected, ("unexpected registration overlap", restored, expected))
    return result


def check_decision(row, expected):
    record = row.get("schemaChildren") or row.get("destinationCreation")
    require(record and record["sqlstate"] == expected and row["externalConditions"] and
            (row["status"], code(row)) == verdict(expected), (expected, row))
    return previous(row)


def spellings(binary, path, pairs, docs, baseline):
    queries = [text for _, text, _ in pairs]
    require(paired(binary, path, dict(tables=[], rawModeVariables=[]), queries)[1] ==
            [d["static"] for d in docs], "compact schema spelling drift")
    # The fresh checker exposes a more detailed schema inventory. Its catalog
    # comparisons below include partition edges, indexes and foreign keys.
    fresh = typed(binary, path, queries, None)
    for j, ((i, text, form), doc, full) in enumerate(zip(pairs, docs, fresh, strict=True)):
        row, model = doc["static"], full["static"]
        require(full["canonical"] == form and full["ast"] == doc["ast"], (i, text))
        if not baseline:
            original(i, row, j >= len(INDICES))
            require((row["status"], code(row), row.get("outputColumns"), row.get("outputCollations")) ==
                    (model["status"], code(model), model.get("outputColumns"), model.get("outputCollations")), (i, row))
        for spelling in (text, form):
            MODELS[spelling] = model


MODELS = {}


def destination(db, text, model):
    """Observe the actual storage before rollback, including zero-column rows."""
    if "materializationRegistration" in model:
        return dict(relation=transfer.descriptor(db, model))
    if "describedSource" in model:
        oid, _, temp, name, kind, *_ = db.execute(transfer.RELATION).fetchone()
        cols = db.execute("""SELECT a.attname,t.typname FROM pg_attribute a
            JOIN pg_type t ON t.oid=a.atttypid WHERE a.attrelid=%s AND a.attnum>0 ORDER BY a.attnum""",
                          (oid,)).fetchall()
        source = dict(name=name, temporary=temp, columns=[list(c) for c in cols], attributes=None)
        require(kind == "r" and model["describedSource"] == source, (text, source))
        return dict(descriptor=source)
    if "outputMaterializationState" not in model:
        require(model["catalogUnchanged"] and db.execute(transfer.EMPTY).fetchone() == (True,), text)
        return dict(plan=True)
    if "outputTablePlacement" not in model:
        require(model["catalogUnchanged"] is False, model)
        # Analyzed EXPLAIN supplies the registered ID without the optional
        # placement record. Check the expected default heap placement.
        store, = model["outputMaterializationState"]["stores"]
        model = dict(model, outputTablePlacement=dict(store["id"], options=[], persistence="p",
                     accessMethod="heap", tablespace=0, onCommit=None))
    return dict(created=transfer.relation(db, text, model))


def observe(db, ast, text):
    import psycopg
    model = MODELS[text]
    require(db.execute(transfer.EMPTY).fetchone() == (True,), "unexpected user relation")
    before = definitions.namespaces(db)
    try:
        with db.transaction(force_rollback=True):
            cursor = db.execute(text)
            if "schemaElements" in ast:
                data = definitions.schema(db, model, before)
            else:
                if "explainCommand" in ast:
                    col, = cursor.description
                    require(col.name == "QUERY PLAN" and col.type_code == {"json": 114, "text": 25}[
                        model["outputColumns"][0]["type"]], (text, col))
                data = destination(db, text, model)
            data["state"] = "00000"
    except psycopg.Error as exc:
        data = dict(state=exc.sqlstate)
    require(verdict(data["state"]) == (model["status"], code(model)), (text, data, model))
    require(definitions.namespaces(db) == before and db.execute(transfer.EMPTY).fetchone() == (True,), text)
    return data


def inspect(row, native):
    evidence = row.get("schemaChildren") or row["destinationCreation"]
    require(evidence["sqlstate"] == native["state"], row)
    if native["state"] != "00000":
        require("outputColumns" not in row and row["evidence"] == "none", row)
        return
    require(row["catalogUnchanged"] == native.get("plan", False), row)
    if "schemaChildren" in row:
        require(evidence["name"] == native["schema"] and evidence["owner"] == native["owner"] and
                evidence["registration"] == native.get("registration", []), (evidence, native))
        for key, kinds in [("tables", "pr"), ("views", "v")]:
            actual = {n: [c[2] for c in native["columns"] if c[0] == n]
                      for n, k in native["relations"] if k in kinds}
            require(dict(evidence[key]) == actual, (key, actual, evidence))
        for key, kind in [("indexes", "i"), ("sequences", "S")]:
            require(all((n, kind) in map(tuple, native["relations"]) for n in evidence[key]), (key, evidence))
    elif native.get("plan"):
        require(evidence["kind"] == "explain" and evidence["state"] is None and evidence["placement"] is None, row)
    elif "created" in native:
        observed = native["created"]
        state = evidence["state"]
        store, = state["stores"]
        require(state["types"] == observed["types"] and store["id"] == {
            k: observed["placement"][k] for k in ("name", "schema")} and
            all(store[k] == observed[k] for k in ("owner", "columns", "rows", "populated")) and
            (store["definition"] is None) == (observed["kind"] == "r"), row)
        if evidence["kind"] == "storage":
            require(evidence["placement"] == observed["placement"], row)
    else:
        key = "relation" if "relation" in native else "descriptor"
        require(evidence[key] == native[key], (evidence, native))


def controls(args, db, path):
    import psycopg
    text = ["CREATE SCHEMA demo CREATE TABLE t(i int) CREATE VIEW v AS SELECT * FROM t",
            "CREATE TEMP TABLE demo AS SELECT 73 AS x"]
    for extra in [dict(rawModeVariables=["v"]), dict(tables=[dict(name="other", columns=[])])]:
        for doc in typed(args.binary, path, text, {"tables": [], **extra}):
            require(not {"schemaChildren", "destinationCreation"} & doc["static"].keys(), doc)
    with db.transaction(force_rollback=True):
        db.execute("CREATE SCHEMA demo")
        try:
            with db.transaction():
                db.execute(text[0])
        except psycopg.Error as exc:
            require(exc.sqlstate == "42P06", exc)
        else:
            raise AssertionError("duplicate schema was accepted")


if __name__ == "__main__":
    replay(__doc__, INDICES, GENERATED, PINS, previous, changed(), observe, inspect, controls, spelling_check=spellings,
           list_syntax=LIST_SYNTAX)
