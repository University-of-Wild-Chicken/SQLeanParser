#!/usr/bin/env python3
"""Cross-check declared SQL result rows, field casts and public catalog consistency."""
import argparse
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_language_routines_cli import SNAPSHOT_SQL
from check_plpgsql_catalog_bodies_cli import DECLARATIONS, DESCRIPTORS
from check_plpgsql_catalog_commands_cli import NAMESPACE
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import INPUT, INPUT_SHA
from check_sql_polymorphic_families_cli import assurance
from check_sql_signature_obligations_cli import pinned


FORMS = "82e4bcbfa2f81037195d06e07bf5da27e8eb29d1463730280225980777e3d6da"
NATIVE = "63ac8874acecb2ad330d099dc9048eebf11e6603c725e72a9079a7686efd9492"
PRIOR = "053a803d667b8b463a879a0804abbed34d051a2d543caf809f659be85136987a"
RETAINED = "aad85f991197ab035dce94407b549337efef0b983e68f85d7f2eadfbd32aa246"
TYPES = {16: "boolean", 20: "bigint", 21: "smallint", 23: "integer", 25: "text",
         701: "double precision", 1082: "date"}
PROFILE = "sqlean-pg16-routine-body-v0.1"


def cases():
    keys, texts = pinned()
    # join.sql:1591 and 1594, indices 186 and 187 of the non-SELECT replay.
    yield texts[keys.index(171)], "int8_tbl", [20, 20], [20, 20], None
    yield texts[keys.index(172)], "int4_tbl", [23], [23], None
    for name, args, target, body, inputs, position in [
        ("too_short", [20], "int8_tbl", "ROW($1)::int8_tbl", [20], 2),
        ("too_long", [23], "int4_tbl", "ROW($1,$1)::int4_tbl", [23, 23], 2),
        ("bad_first", [1082], "int4_tbl", "ROW($1)::int4_tbl", [1082], 1),
        ("bad_second", [20, 1082], "int8_tbl", "ROW($1,$2)::int8_tbl", [20, 1082], 2),
        ("swapped", [23, 21], "int8_tbl", "ROW($2,$1)::int8_tbl", [21, 23], None),
        ("boolean_input", [16], "int4_tbl", "ROW($1)::int4_tbl", [16], None),
        ("io_cast", [25], "int4_tbl", "ROW($1)::int4_tbl", [25], None),
        ("narrow", [21], "int2_tbl", "ROW($1)::int2_tbl", [21], None),
        ("floating", [701], "float8_tbl", "ROW($1)::float8_tbl", [701], None),
        ("bare", [20, 20], "int8_tbl", "ROW($1,$2)", [20, 20], None),
        ("bad_assignment", [1082], "int4_tbl", "ROW($1)", [1082], 1),
    ]:
        signature = ", ".join(TYPES[x] for x in args)
        sql = f"CREATE FUNCTION {name}({signature}) RETURNS {target} LANGUAGE SQL AS $$SELECT {body}$$;"
        yield sql, target, args, inputs, position
    yield ("CREATE FUNCTION named_row(x integer) RETURNS SETOF int4_tbl LANGUAGE SQL "
           "AS $$SELECT ROW(x)::int4_tbl$$;"), "int4_tbl", [23], [23], None


def catalog(db, names):
    require(digest(INPUT) == INPUT_SHA, "changed nine-table schema")
    tables = json.loads(INPUT.read_bytes())["schema"]
    db.execute("SET search_path=public")
    for t in tables["tables"]:
        fields = ", ".join(c["name"] + " " + c["type"] for c in t["columns"])
        db.execute(f"CREATE TABLE public.{t['name']} ({fields})")
    state, = db.execute(SNAPSHOT_SQL.format(existing="p.proname=ANY(%s)"), (names,)).fetchone()
    require(state["checkFunctionBodies"] and not state["existing"] and state["searchPath"] == ["pg_catalog", "public"], names)
    state.update(closedLanguages=["sql", "plpgsql"], closedRoutines=names, absentInternal=[], absentLibraries=[])
    state["libraries"] = state["libraries"] or []
    rows = DECLARATIONS.replace("AND c.relname IN ('hslot','found_test_tbl','rngfunc')", "")
    state["declarationRelations"] = [dict(schema=ns, name=name, rowType=oid, columns=cols)
                                     for ns, name, oid, cols in db.execute(rows)]
    descriptors = [dict(schema=ns, name=n, exposeUnqualified=visible, columns=cols)
                   for ns, n, kind, visible, cols in db.execute(DESCRIPTORS)]
    namespace, = db.execute(NAMESPACE).fetchone()
    require(len(descriptors) == len(state["declarationRelations"]) == len(namespace["relations"]) == 9, namespace)
    closed = dict(tables, routineRegistry=dict(searchPath=["public"], definitions=[]))
    full = dict(closed, tableNamespace=namespace, languageRoutineState=state)
    return dict(tables=tables, closed=closed, full=full, qualified=dict(full, tables=descriptors),
                language=dict(tables, languageRoutineState=state), namespace=dict(closed, tableNamespace=namespace))


def native(db, sql, item, rel):
    import psycopg
    _, target, args, inputs, failure = item
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            require(failure is None, ("unexpected acceptance", sql))
            [(name, actual, result, returns_set)] = db.execute("""
                SELECT proname, proargtypes::oid[], prorettype, proretset FROM pg_proc
                WHERE pronamespace='public'::regnamespace AND prolang=14
            """).fetchall()
            require(actual == args and result == rel["rowType"] and returns_set == ("SETOF" in sql.upper()), sql)
            call = ", ".join("NULL::" + TYPES[o] for o in args)
            reply = db.execute(f"SELECT * FROM public.{name}({call})")
            fields = [[x.name, x.type_code] for x in reply.description]
            require(fields == rel["columns"] and reply.fetchall() == [tuple(None for _ in fields)], (sql, fields))
            # The dynamic row OID was checked above. Persist the nominal identity.
            return ["00000", name, args, "public." + target, returns_set, fields]
    except psycopg.Error as err:
        detail = err.diag.message_detail or ""
        require(failure and err.sqlstate == "42846", (sql, str(err)))
        if detail in ("Input has too few columns.", "Input has too many columns."):
            require(failure == min(len(inputs), len(rel["columns"])) + 1, (sql, detail))
        else:
            require(detail.endswith(f"in column {failure}."), (sql, detail))
        return [err.sqlstate, detail]
    finally:
        require(db.execute("SELECT count(*) FROM pg_proc WHERE pronamespace='public'::regnamespace").fetchone() == (0,),
                "function escaped rollback")


def conflicts(full):
    # Each observation corrupts exactly one requirement of the valid mki8 environment.
    for key in ("order", "fieldOid", "missing", "resultType", "typeProjection", "searchPath", "registry", "unrelated"):
        schema = deepcopy(full)
        state = schema["languageRoutineState"]
        row, = [r for r in state["declarationRelations"] if r["name"] == "int8_tbl"]
        if key == "order":
            row["columns"].reverse()
        elif key == "fieldOid":
            row["columns"][1][1] = 23
        elif key == "missing":
            state["declarationRelations"].remove(row)
        elif key == "resultType":
            row["rowType"] = next(r["rowType"] for r in state["declarationRelations"] if r["name"] == "int4_tbl")
        elif key == "typeProjection":
            schema["tableNamespace"]["types"].remove(["public", "int8_tbl"])
        elif key == "searchPath":
            state["searchPath"].reverse()
        elif key == "registry":
            schema["routineRegistry"]["searchPath"] = ["another_schema"]
        else:
            schema["plpgsqlExpectedRecord"] = []
        yield key, schema


def verify(item, rel, result, qualified):
    sql, target, _, inputs, failure = item
    fields = rel["columns"]
    expected = dict(schema="public" if qualified else None, name=target, fields=[n for n, _ in fields],
                    destinations=[TYPES[t] for _, t in fields], inputs=[TYPES[t] for t in inputs],
                    coercion="explicit" if "::" in sql else "assignment", failurePosition=failure)
    require(result["profile"] == PROFILE and result["stage"] == "sql-body" and result["externalConditions"] and
            result["rowConstructor"] == expected and "outputRoutine" not in result, (sql, expected, result))
    if failure:
        require(result["status"] == "invalid" and result["diagnostic"]["code"] == "postgresql.42846"
                and "routineOutputColumns" not in result, (sql, result))
    else:
        labels = {23: "int32", 16: "bool"}
        cols = [dict(name=n, type=labels.get(t, TYPES[t]), nullable=True) for n, t in fields]
        require(result["status"] == "valid" and result["routineOutputColumns"] == cols, (sql, result))


def replay(binary, path, schemas, items, forms, *, prior):
    groups, results, held = {}, [], []
    rels = {r["name"]: r for r in schemas["full"]["languageRoutineState"]["declarationRelations"]}
    contexts = [(k, v, len(items) if k in ("closed", "qualified") else 2) for k, v in schemas.items()]
    contexts += [(k, v, 1) for k, v in conflicts(schemas["full"])]
    for mode, schema, limit in contexts:
        path.write_text(json.dumps(schema))
        original = typed(binary, path, [f[0] for f in forms[:limit]])
        printed = typed(binary, path, [f[1] for f in forms[:limit]])
        counts = groups[mode] = Counter()
        for i, (a, b) in enumerate(zip(original, printed, strict=True)):
            sql, canon, ast = forms[i]
            require(a["ast"] == b["ast"] == ast and a["canonical"] == b["canonical"] == canon
                    and a["static"] == b["static"], ("typed round trip", mode, sql))
            reports = [[assurance(binary, text, tier, path) for tier in ("contract", "checked")] for text in (sql, canon)]
            require(reports[0] == reports[1] and reports[0][0] == a["static"], ("direct parity", mode, sql, reports))
            doc, checked = reports[0]
            wanted = dict(doc, assurance="executable")
            if doc["status"] == "valid":
                wanted.update(status="checked", evidence="checker-acceptance", typePrecision="family")
            elif doc["status"] == "invalid":
                wanted["status"] = "rejected"
            require(checked == wanted, ("tier parity", mode, sql, reports[0]))
            if mode not in schemas or (prior and mode != "tables"):
                require(doc["status"] == "unsupported" and doc["evidence"] == "none" and
                        "rowConstructor" not in doc and "routineOutputColumns" not in doc, (mode, sql, doc))
            else:
                verify(items[i], rels[items[i][1]], doc, mode == "qualified")
            if mode not in schemas or mode == "tables":
                held.append(reports[0])
            results.append(reports[0])
            counts[doc["status"]] += 1
    require(len(held) == 10 and fingerprint(held) == RETAINED, "changed catalog boundaries or tables-only reports")
    counts = sum(groups.values(), Counter())
    if prior:
        require(fingerprint(results) == PRIOR and counts == dict(valid=2, unsupported=42), "changed prior reports")
    else:
        require(counts == dict(valid=26, invalid=10, unsupported=8), counts)
    return dict(counts=counts, cohorts=groups, contexts=len(results), reportsSha256=fingerprint(results),
                directAssuranceChecks=len(results)*4, typedChecks=len(results)*2)


def run(args, root):
    path = root / "schema.json"
    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    items = list(cases())
    path.write_text('{"tables":[]}')
    syntax = typed(args.binary, path, [case[0] for case in items])
    forms = [[case[0], r["canonical"], r["ast"]] for case, r in zip(items, syntax, strict=True)]
    require(fingerprint(forms) == FORMS, "changed SQL row inputs, AST or canonical SQL")
    names = [r["ast"]["routine"]["definition"]["name"] for r in syntax]
    observations = []
    with local_cluster(args.local_bin) as db:
        schemas = catalog(db, names)
        rels = {r["name"]: r for r in schemas["full"]["languageRoutineState"]["declarationRelations"]}
        for item, form in zip(items, forms, strict=True):
            a, b = [native(db, q, item, rels[item[1]]) for q in form[:2]]
            require(a == b, ("PostgreSQL round trip", form[0], a, b))
            observations.append(a)
    require(fingerprint(observations) == NATIVE, "changed native row OIDs, fields or failure positions")
    if args.prior_binary:
        replay(args.prior_binary, path, schemas, items, forms, prior=True)
    result = replay(args.binary, path, schemas, items, forms, prior=False)
    require(binary == digest(args.binary) and pg == digest(args.local_bin / "postgres"), "changed executable")
    result.update(binarySha256=binary, postgresSha256=pg, fixtureTypedChecks=len(forms),
                  driverSha256=digest(Path(__file__)), serverVersion=160015, formsSha256=FORMS, nativeSha256=NATIVE,
                  priorSha256=PRIOR, retainedSha256=RETAINED, nativeChecks=2*len(items),
                  sqlstates=Counter(r[0] for r in observations))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as root:
        result = run(args, Path(root))
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Supplied SQL row results", result["contexts"], result["counts"])


if __name__ == "__main__":
    main()
