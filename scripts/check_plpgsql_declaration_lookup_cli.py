#!/usr/bin/env python3
"""PL/pgSQL namespace permissions and compiler lookups against PostgreSQL 16.15."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from psycopg import sql

from check_plpgsql_source_bodies import complete_definitions
from check_sql_namespace_signatures_cli import EXE, creation, digest, inventory, local_cluster, require, typed
from check_sql_polymorphic_families_cli import assurance
from table_creation_catalog import namespace_sql


# Pin the upstream definitions and the exact SQL passed to PostgreSQL.
DEFINITIONS = "bf50e82157249e7966aa5a501b5770e5194371c0fce6a812670d8cebfe995b11"
RENDERINGS = "ebd046723ab13ae91bbd1f982cbd2ec7ae1681ad49ae6b3850bb0bddaf3d7c47"
PRIOR_RENDERINGS = "28d87ea8acc343a24250bd12a2a560a41c9423beeb85df3b24f9c9d6415715a4"
# These three routine bodies use a comma-separated FROM list in the source.
# The older printer emitted a left-associated CROSS JOIN instead.
FROM_LISTS = {
    ("fast_default.sql", 10): ['"pg_class" AS "c"', '"pg_namespace" AS "s"'],
    ("fast_default.sql", 22): ['"m"', '"pg_class" AS "c"', '"pg_namespace" AS "s"'],
    ("plpgsql.sql", 1054): ['"hub" AS "h"', '"hslot" AS "hs"'],
}
LOCALS = "842fcbfdcd63cf200224ba4293c7d9abf8fa26db377680b86d986233aaf973e7"
LOCAL_RENDERINGS = "44fea333f5e0ab610b4f1334ca7ef687c6e2645296ca8655485ec71daa186601"
SITES = {"hstore.sql": [387], "domain.sql": [666, 679, 709],
         "plpgsql.sql": [337, 2192, 2686, 2696, 3025, 3199, 4350, 4357, 4372, 4380]}
SCHEMAS = ["S 1", "addr_nsp", "fkpart11", "regress_seg_schema", "schema_two"]


def prior_renderings(rows, rendered):
    """Project just the three reviewed lists for the historical digest."""
    previous = rendered.copy()
    for i, (file, line, source) in enumerate(rows):
        key = Path(file).name, line
        if key not in FROM_LISTS:
            continue
        tables = FROM_LISTS[key]
        current = "FROM " + ", ".join(tables) + " WHERE"
        unquoted = current.replace('"', '').lower().replace(" as ", " ")
        require(unquoted in " ".join(source.lower().split()).replace(" as ", " ")
                and rendered[i].count(current) == 1, ("changed FROM list", key))
        joined = tables[0]
        for table in tables[1:]:
            joined = f"({joined} CROSS JOIN {table})"
        previous[i] = rendered[i].replace(current, f"FROM {joined} WHERE")
    return previous


def pairs(binary, path, rows, state, pin=None):
    source = [q for _, _, q in rows]
    a = typed(binary, path, source, state)
    rendered = [x["canonical"] for x in a]
    if pin:
        require(digest(rendered) == pin, "PL/pgSQL canonical inputs changed")
    if pin == RENDERINGS:
        require(digest(prior_renderings(rows, rendered)) == PRIOR_RENDERINGS, "changed earlier routine spellings")
    b = typed(binary, path, rendered, state)
    for (f, n, q), x, y in zip(rows, a, b, strict=True):
        if "doBlock" in x["ast"]:
            for item in (x, y):
                doc = item["static"]
                compiled = doc.pop("inlineCompilation")
                require(compiled["stage"] == "plpgsql-inline-compilation" and compiled["source"] and
                        compiled["status"] == "invalid" and compiled["diagnostic"] == doc["diagnostic"], compiled)
        require(x["canonical"] == y["canonical"] and x["ast"] == y["ast"] and x["static"] == y["static"],
                (f, n, q, x["static"], y["static"]))
        yield n, (q, x["canonical"]), x


def unprivileged(binary, db, path, rows):
    # No created function or procedure is invoked. A pg_temp target
    # uses session-specific rules outside the namespace permission check.
    require(len(rows) == 505 and digest(rows) == DEFINITIONS, "changed PL/pgSQL inputs")
    counts = Counter()
    db.execute("CREATE ROLE registration_reader; REVOKE CREATE ON SCHEMA public FROM PUBLIC")
    for name in SCHEMAS:
        db.execute(sql.SQL("CREATE SCHEMA {}; GRANT USAGE ON SCHEMA {} TO registration_reader").format(
            sql.Identifier(name), sql.Identifier(name)))
    db.execute(sql.SQL("SET LOCAL search_path={}").format(
        sql.SQL(",").join(map(sql.Identifier, ["public", *SCHEMAS]))))
    db.execute("SET LOCAL ROLE registration_reader")
    state = inventory(db)
    names = state["tableNamespace"]
    require(not names["createSchemas"] and names["creationSchema"] == "public", names["createSchemas"])
    for _, forms, item in pairs(binary, path, rows, state, RENDERINGS):
        target = item["ast"]["routine"]["definition"]["schema"] or "public"
        doc = item["static"]
        if target == "pg_temp":
            require(doc["status"] == "unsupported" and "signatureRefusal" not in doc, doc)
            for q in forms:
                creation(db, q, "00000")
            counts["temporary"] += 1
            continue
        detail = dict(schema=target, permission="CREATE")
        require(doc["status"] == "invalid" and doc["stage"] == "plpgsql-creation" and
                doc["signatureRefusal"] == detail and doc["diagnostic"]["code"] == "postgresql.42501", doc)
        for q in forms:
            creation(db, q, "42501")
            for tier, status in (("contract", "invalid"), ("checked", "rejected")):
                body = assurance(binary, q, tier, path)
                registered = body.pop("creationAssurance")
                require(registered["status"] == status and registered["signatureRefusal"] == detail and
                        registered["diagnostic"] == doc["diagnostic"], (q, tier, registered))
                if tier == "contract":
                    require(doc == dict(registered, bodyAssurance=body), (q, registered, body, doc))
        counts["denied"] += 1
    require(counts == {"denied": 504, "temporary": 1}, counts)
    print("PL/pgSQL registration permissions", counts)


def lookup(binary, db, path, forms, item, code):
    top = item["static"]
    body = top.get("bodyAssurance", top)
    key = "compileBinding" if "compileBinding" in body else "declarationLookup"
    require(body["status"] == "invalid" and body["diagnostic"]["code"] == "postgresql." + code and
            body[key]["stage"] == "compilation" and body[key]["sqlstate"] == code, (forms, top))
    if "routine" in item["ast"]:
        require(top["stage"] == "plpgsql-creation" and top["status"] == "unsupported" and
                body["stage"] == "plpgsql-body", top)
    for q in forms:
        creation(db, q, code)
        for tier, status in (("contract", "invalid"), ("checked", "rejected")):
            answer = assurance(binary, q, tier, path)
            if "routine" in item["ast"]:
                require(answer.pop("creationAssurance")["status"] == "unsupported", answer)
            require(answer["status"] == status and answer[key] == body[key] and
                    answer["diagnostic"] == body["diagnostic"], (q, tier, answer))
            if tier == "contract":
                require(answer == body, (q, answer, body))
    return body[key]


def locals_replay(binary, db, path, rows):
    require(len(rows) == 14 and digest(rows) == LOCALS, "changed local declarations")
    counts = Counter()
    for n, forms, item in pairs(binary, path, rows, inventory(db), LOCAL_RENDERINGS):
        state = {337: "42601", 3025: "42601", 2192: "42P01"}.get(n, "42704")
        evidence = lookup(binary, db, path, forms, item, state)
        if n == 3025:
            require(evidence["type"] == "refcursor", evidence)
        elif n in (337, 2192):
            table, col = ("hslot", "slotname") if n == 337 else ("eifoo", None)
            require(evidence["position"] == 2 and
                    evidence["lookup"] == dict(schema=None, relation=table, column=col), evidence)
        else:
            require(evidence["position"] == 1 and "type" in evidence["lookup"], evidence)
        counts[state] += 1
    require(counts == {"42704": 11, "42P01": 1, "42601": 2}, counts)
    print("PL/pgSQL compilation under namespace facts", counts)


def inline(declarations):
    return "DO $$ DECLARE " + declarations + "; BEGIN END; $$;"


def controls(binary, db, path):
    db.execute("CREATE SCHEMA secondary; SET LOCAL search_path=public,secondary")
    db.execute("CREATE DOMAIN secondary.installed AS integer; CREATE TABLE secondary.items (i integer)")
    base = inventory(db)
    # A relation, a row type and a plain type bind different anchor forms.
    # The first two locals are known at compile time and have no default.
    prefix = "flag boolean; rec record; x "
    tests = [
        ("absent_t", "42704"), ("absent_t[]", "42704"), ("absent_t%TYPE", "42601"),
        ("installed%ROWTYPE", "42P01"), ("installed.i%TYPE", "42601"),
        ("public.items%ROWTYPE", "42P01"), ("public.items.i%TYPE", "42601"),
        ("public.installed", "42704"), ("public.installed[]", "42704"),
        ("secondary.ghost[]", "42704"), ("secondary.ghost%ROWTYPE", "42P01"),
        ("secondary.ghost.i%TYPE", "42601"),
        ("secondary.ghost%ROWTYPE DEFAULT NULL", "42P01"),
        ("CONSTANT secondary.ghost%ROWTYPE := NULL", "42P01"),
        ("CURSOR(a secondary.ghost%ROWTYPE) FOR SELECT 1", "42P01"),
        ("CURSOR(a secondary.ghost.i%TYPE) FOR SELECT 1", "42601"),
        ("CURSOR(a ghost.i%TYPE) FOR SELECT 1", "42601"),
    ]
    cases = [(t, i, inline(prefix+t)) for i,(t, _) in enumerate(tests)]
    for i, forms, item in pairs(binary, path, cases, dict(base, rawModeVariables=[])):
        t, code = tests[i]
        result = lookup(binary, db, path, forms, item, code)
        require(result["variable"] == "x" and result["position"] == 3, result)
        if code == "42704":
            require(result["lookup"]["array"] == t.endswith("[]"), result)

    present = [
        "x installed", "x installed[]", "x secondary.installed", "x installed%TYPE",
        "x items", "x items%ROWTYPE", "x items.i%TYPE", "x secondary.items.i%TYPE",
        "x found%TYPE", "base integer; x base%TYPE",
    ]
    # A closed name does not supply its OID, permissions or column list.
    held = [
        "x absent_schema.x", "x absent_schema.ghost%ROWTYPE",
        "x absent_schema.ghost.i%TYPE", "x installed; y absent_t",
        "x items%ROWTYPE; y absent_t", "x integer := 1; y absent_t",
        "x CURSOR(a items.i%TYPE, b secondary.ghost.i%TYPE) FOR SELECT 1",
        "x CURSOR(a items%ROWTYPE) FOR SELECT a.i",
        "x CONSTANT items%ROWTYPE DEFAULT NULL",
    ]
    for variant in (base, dict(base, rawModeVariables=[])):
        source = [inline(ds) for ds in present + held]
        for q, item in zip(source, typed(binary, path, source, variant), strict=True):
            for text in (q, item["canonical"]):
                if q in source[:len(present)]:
                    creation(db, text, "00000")
                for tier in ("contract", "checked"):
                    answer = assurance(binary, text, tier, path)
                    require("declarationLookup" not in answer, (q, answer))

    # The same local lookup succeeds or fails with a different search path.
    db.execute("SET LOCAL search_path=public")
    missing = inventory(db)
    for _, forms, item in pairs(binary, path, [("", 0, inline("x installed"))], missing):
        lookup(binary, db, path, forms, item, "42704")
    bad = deepcopy(base)
    bad["tableNamespace"]["searchPath"].append("public")
    db.execute("SET LOCAL search_path=secondary,pg_catalog,public")
    later_stock = inventory(db)
    for state in (bad, {"tables": []}, later_stock, dict(base, unrelated=[]), dict(base, rawModeVariables=["x"])):
        result, = typed(binary, path, [inline("x absent_t")], state)
        require("declarationLookup" not in result["static"], result)

    # Owners still need schema CREATE for replacement. A target outside
    # the namespace inventory must remain open even if no CREATE is listed.
    db.execute("CREATE ROLE pl_existing; GRANT USAGE ON SCHEMA secondary TO pl_existing; "
               "REVOKE CREATE ON SCHEMA public FROM PUBLIC")
    replace = "CREATE OR REPLACE FUNCTION owner_case() RETURNS int LANGUAGE plpgsql AS 'BEGIN RETURN 1; END'"
    db.execute(replace)
    db.execute("ALTER FUNCTION owner_case() OWNER TO pl_existing")
    db.execute("SET LOCAL search_path=public; SET LOCAL ROLE pl_existing")
    state = inventory(db)
    item, = typed(binary, path, [replace], state)
    for q in (replace, item["canonical"]):
        creation(db, q, "42501")
        for tier in ("contract", "checked"):
            doc = assurance(binary, q, tier, path)["creationAssurance"]
            require(doc["diagnostic"]["code"] == "postgresql.42501" and
                    doc["signatureRefusal"] == dict(schema="public", permission="CREATE"), doc)
    outside = replace.replace("owner_case()", "secondary.owner_case()")
    for variant in (state, dict(state, unrelated=[]), {"tables": []}):
        item, = typed(binary, path, [outside], variant)
        if variant == {"tables": []}:
            from check_plpgsql_signature_actions_cli import inspect_action
            require(inspect_action(item["static"]) == dict(name="owner_case", schema="secondary",
                    args=[], result=23, kind="f", set=False), item)
        else:
            require(item["static"]["status"] == "unsupported" and "signatureRefusal" not in item["static"], item)
    # An explicitly qualified target can be listed even off the search path.
    db.execute("SET LOCAL search_path=secondary")
    state = dict(tables=[], tableNamespace=db.execute(namespace_sql(include_public=True)).fetchone()[0])
    explicit = replace.replace("owner_case()", "public.owner_case()")
    item, = typed(binary, path, [explicit], state)
    for q in (explicit, item["canonical"]):
        creation(db, q, "42501")
        for tier in ("contract", "checked"):
            doc = assurance(binary, q, tier, path)["creationAssurance"]
            require(doc["diagnostic"]["code"] == "postgresql.42501" and
                    doc["signatureRefusal"] == dict(schema="public", permission="CREATE"), doc)
    print("PL/pgSQL declaration order, paths, scalar and row anchors, and replacement guards")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    all_rows = [(f, n, q) for (f, _, n, q), *_ in complete_definitions([])[2]]
    routines = [row for row in all_rows if re.match(r"^CREATE\b", row[2], re.I)]
    sites = [row for row in all_rows if row[1] in SITES.get(Path(row[0]).name, [])]
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        path = Path(tmp) / "names.json"
        require(db.execute("SHOW server_version_num").fetchone() == ("160015",), "expected PG16.15")
        with db.transaction(force_rollback=True):
            locals_replay(args.binary, db, path, sites)
        with db.transaction(force_rollback=True):
            controls(args.binary, db, path)
        with db.transaction(force_rollback=True):
            unprivileged(args.binary, db, path, routines)


if __name__ == "__main__":
    main()
