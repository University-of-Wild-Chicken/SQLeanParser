#!/usr/bin/env python3
"""Check single composite INOUT SQL procedures against PostgreSQL 16.15."""
import argparse
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_polymorphic_search_path_cli import statements
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance
from check_supplied_sql_rows_cli import TYPES, catalog


SOURCE = "src/test/regress/sql/create_procedure.sql"
SOURCES = "b3d9dcd62335ea670804f0f048a4e9607690baf4ea7fc524a045de466b6b43ed"
FORMS = "543bb85504ce31ae68c2031a1ec433c938affa3cb00b25b7d5fdbc6720ee9bf8"
NATIVE = "668880ee6f956e368ca55d8dc4ff88d54c2aa862954e6d07bb65a73339746c6b"
PRIOR = "ba8e37786c6d1f88baeca48a1d2bc8628510439f2401994a3adedd3dc01c8a14"
RETAINED = "307d5d478c6e8e1be85e6c0088c2cb309025238f46273ed465a694a251d1f8c5"
CREATION = "sqlean-pg16-language-routines-v0.1"
BODY = "sqlean-pg16-routine-body-v0.1"

# Target row, SELECT expression, input types, observed composite value, first failing field.
CASES = {
    "ptest4c": ("int8_tbl", "ROW(1,2)", [23, 23], "(1,2)", None),
    "qualified": ("public.int8_tbl", "ROW(3,4)::public.int8_tbl", [23, 23], "(3,4)", None),
    "single": ("int4_tbl", "ROW(5) AS result", [23], "(5)", None),
    "narrow": ("int2_tbl", "ROW(6)", [23], "(6)", None),
    "floating": ("float8_tbl", "ROW(7)", [23], "(7)", None),
    "to_text": ("text_tbl", "ROW(true)", [16], "(true)", None),
    "explicit": ("int4_tbl", "ROW(true)::int4_tbl", [16], "(1)", None),
    "short_row": ("int8_tbl", "ROW(1)", [23], None, 2),
    "long_row": ("int4_tbl", "ROW(1,2)::int4_tbl", [23, 23], None, 2),
    "assignment": ("int4_tbl", "ROW(true)", [16], None, 1),
    "bad_second": ("int8_tbl", "ROW(1,false)", [23, 16], None, 2),
    "bad_cast": ("int8_tbl", "ROW(true,2)::int8_tbl", [16, 23], None, 1),
    "precedence": ("int8_tbl", "ROW(false)", [16], None, 1),
}


def cases():
    # Non-SELECT replay index 73, followed by the upstream invocation.
    src = dict(statements(SOURCE))
    require(fingerprint([src[94], src[100]]) == SOURCES, "changed regression procedure or call")
    result = {key: f"CREATE PROCEDURE public.{key}(INOUT item {ty}) LANGUAGE SQL AS $$SELECT {expr}$$;"
              for key, (ty, expr, *_) in CASES.items()}
    q = result["ptest4c"] = src[94]
    result.update(call=src[100], unnamed=q.replace("comp ", ""), parameter=q.replace("ROW(1, 2)", "$1"),
                  unknown=q.replace("1, 2", "NULL, 2"), alternate=q.replace("ROW(1, 2)", "ROW(1)::int4_tbl"),
                  different_mode=q.replace("INOUT", "OUT"), replace=q.replace("CREATE", "CREATE OR REPLACE"),
                  extra=q.replace("INOUT", "n integer, INOUT"), split=q.replace("ROW(1, 2)", "1, 2"),
                  large=q.replace("1, 2", "2147483648, 2"))
    return result


def native(db, key, sql, call, row):
    _, _, _, value, position = CASES[key]
    argument = "comp" if key == "ptest4c" else "item"
    oid = row["rowType"]
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            require(position is None, ("unexpected registration", sql))
            registered = db.execute("""
                SELECT proname, prokind, proargtypes::oid[], proallargtypes, proargnames, proargmodes,
                       prorettype, proretset, prolang
                FROM pg_proc WHERE pronamespace='public'::regnamespace
            """).fetchall()
            require(registered == [(key, "p", [oid], [oid], [argument], ["b"], 2249, False, 14)],
                    ("registration", sql, registered))
            # prorettype is record, but CALL returns *one* field of the table's own row type.
            reply = db.execute(call if key == "ptest4c" else f"CALL public.{key}(NULL)")
            columns = [(c.name, c.type_code) for c in reply.description]
            require(columns == [(argument, oid)] and reply.fetchall() == [(value,)], ("CALL", sql, columns))
            return dict(state="00000", name=key, argument=argument, result="record",
                        type="public." + row["name"], fields=row["columns"], value=value)
    except psycopg.Error as err:
        detail = err.diag.message_detail or ""
        require(position and err.sqlstate == "42846", (sql, str(err)))
        if detail in ("Input has too few columns.", "Input has too many columns."):
            require(position == 1 + min(len(CASES[key][2]), len(row["columns"])), (sql, detail))
        else:
            require(detail.endswith(f" in column {position}."), (sql, detail))
        return dict(state=err.sqlstate, position=position, detail=detail)
    finally:
        require(db.execute("SELECT count(*) FROM pg_proc WHERE pronamespace='public'::regnamespace").fetchone()
                == (0,), ("procedure escaped rollback", key))


def contexts(schemas, forms):
    tables, closed = schemas["tables"], schemas["closed"]
    for name in ("tables", "closed"):
        yield name, schemas[name], forms
    main = {"ptest4c": forms["ptest4c"]}
    for name in ("namespace", "language", "full", "qualified"):
        yield name, schemas[name], main
    yield "missing", dict(tables=[t for t in tables["tables"] if t["name"] != "int8_tbl"]), main
    yield "root", dict(closed, extra=True), main
    reg = closed["routineRegistry"]
    yield "path", dict(tables, routineRegistry=dict(reg, searchPath=["other"])), main
    yield "registry", dict(tables, routineRegistry=dict(reg, extra=True)), main
    yield "installed", dict(tables, routineRegistry=dict(reg, definitions=[
        "CREATE FUNCTION public.other(integer) RETURNS integer LANGUAGE sql AS $$SELECT $1$$"])), main
    for key in ("table", "column"):
        schema = deepcopy(closed)
        target, = [t for t in schema["tables"] if t["name"] == "int8_tbl"]
        (target if key == "table" else target["columns"][0])["extra"] = True
        yield key, schema, main


def executable(report):
    expected = dict(report, assurance="executable")
    if report["status"] == "valid":
        expected.update(status="checked", evidence="checker-acceptance", typePrecision="family")
    elif report["status"] == "invalid":
        expected["status"] = "rejected"
    if "creationAssurance" in report:
        expected["creationAssurance"] = executable(report["creationAssurance"])
    return expected


def inspect(binary, path, forms):
    src, canon = [typed(binary, path, [f[i] for f in forms.values()]) for i in (0, 1)]
    for (key, (sql, printed, ast)), a, b in zip(forms.items(), src, canon, strict=True):
        require(a["ast"] == b["ast"] == ast and a["canonical"] == b["canonical"] == printed
                and a["static"] == b["static"], ("typed round trip", key, a, b))
        direct, again = [[assurance(binary, text, tier, path) for tier in ("contract", "checked")]
                         for text in (sql, printed)]
        require(direct == again and direct[1] == executable(direct[0]), ("assurance parity", key, direct, again))
        # Typed scripts report creation first. Direct assurance checks the
        # later invocation, retaining its independent registration premise.
        outer = a["static"].copy()
        expected = outer.pop("bodyAssurance") if "bodyAssurance" in outer else None
        require(direct[0] == (dict(expected, creationAssurance=outer) if expected else outer),
                ("stage parity", key, a, direct))
        yield key, direct


def verify(key, report, row, live):
    target, expr, inputs, _, position = CASES[key]
    label = "comp" if key == "ptest4c" else "item"
    fields = row["columns"]
    name = target.split(".")[-1]
    identity = dict(schema="public", name=name, array=False)
    signature = dict(schema="public", name=key, mode="inout", argument=label, result="record",
                     typeIdentity=identity)
    constructor = dict(schema="public", name=name, fields=[n for n, _ in fields],
                       coercion="explicit" if "::" in expr else "assignment",
                       inputs=[TYPES[o] for o in inputs], destinations=[TYPES[o] for _, o in fields],
                       failurePosition=position)
    creation = report.get("creationAssurance", report)
    require(creation["profile"] == CREATION and creation["stage"] == "sql-creation" and
            creation["registration"] == "stock-sql-validator" and "bodyAssurance" not in creation,
            ("registration", key, creation))
    for result in (creation, report):
        require(result["externalConditions"] and result["procedureSignature"] == signature
                and result["rowConstructor"] == constructor, ("descriptor", key, result, signature, constructor))
    if position:
        require(live["position"] == position and report["status"] == "invalid" and
                report["diagnostic"]["code"] == "postgresql." + live["state"] and
                not {"creationAssurance", "bodyAssurance", "outputColumns", "routineOutputColumns"} & report.keys(),
                ("rejected registration", key, report))
        return
    require(live["state"] == "00000" and report["profile"] == BODY and report["stage"] == "sql-invocation",
            ("invocation", key, report))
    outputs = [dict(name=live["argument"], type=f'"public"."{name}"', typeIdentity=identity, nullable=True)]
    for result in (creation, report):
        require(result["status"] == "valid" and result["assurance"] == "declarative" and
                result["evidence"] == "declarative-derivation" and result["typePrecision"] == "exact" and
                result["outputColumns"] == result["outputCollations"] == [] and result["routineOutputColumns"] == outputs,
                ("CALL descriptor", key, result))


def replay(binary, path, schemas, forms, rows, observations, *, prior):
    groups, results, held = {}, [], []
    for mode, schema, selected in contexts(schemas, forms):
        path.write_text(json.dumps(schema))
        counts = groups[mode] = Counter()
        for key, pair in inspect(binary, path, selected):
            report = pair[0]
            affected = mode in ("tables", "closed") and key in CASES
            if affected and not prior:
                verify(key, report, rows[CASES[key][0].split(".")[-1]], observations[key])
            else:
                status, code = "unsupported", "routine_signature"
                if key == "call":
                    # No CREATE in this script changes the supplied snapshot.
                    status, code = ("invalid", "call_missing") if mode == "closed" else ("unsupported", "call_environment")
                elif mode == "registry":
                    status, code = "invalid", "environment.routineRegistry"
                require(report["status"] == status and report["diagnostic"]["code"] == code and
                        report["evidence"] == "none" and "procedureSignature" not in report, (mode, key, report))
            counts[report["status"]] += 1
            results.append([mode, key, pair])
            if not affected:
                held.append(results[-1])
    require(fingerprint(held) == RETAINED, ("changed held observations", fingerprint(held), fingerprint(results)))
    if prior:
        require(fingerprint(results) == PRIOR, ("changed prior reports", fingerprint(results)))
    counts = sum(groups.values(), Counter())
    require(counts == (dict(unsupported=55, invalid=2) if prior else dict(valid=14, invalid=14, unsupported=29)), counts)
    return dict(binarySha256=digest(binary), counts=counts, cohorts=groups, contexts=len(results),
                reportsSha256=fingerprint(results), retainedSha256=fingerprint(held),
                directAssuranceChecks=len(results)*4, typedChecks=len(results)*2)


def run(args, path):
    items = cases()
    path.write_text('{"tables":[]}')
    syntax = typed(args.binary, path, list(items.values()))
    forms = {k: (sql, r["canonical"], r["ast"]) for (k, sql), r in zip(items.items(), syntax, strict=True)}
    require(fingerprint(forms) == FORMS, "changed procedure inputs, AST or canonical SQL")
    observations = {}
    with local_cluster(args.local_bin) as db:
        schemas = catalog(db, list(CASES))
        rows = {r["name"]: r for r in schemas["full"]["languageRoutineState"]["declarationRelations"]}
        for key, (target, *_) in CASES.items():
            row = rows[target.split(".")[-1]]
            a, b = [native(db, key, forms[key][i], forms["call"][i], row) for i in (0, 1)]
            require(a == b, ("native round trip", key, a, b))
            observations[key] = a
    require(fingerprint(observations) == NATIVE, ("changed PostgreSQL results", observations))
    result = dict(commit=COMMIT, postgresSha256=digest(args.local_bin / "postgres"),
                  formsSha256=FORMS, nativeSha256=NATIVE, nativeChecks=2*len(observations),
                  sqlstates=Counter(r["state"] for r in observations.values()))
    if args.prior_binary:
        result["prior"] = replay(args.prior_binary, path, schemas, forms, rows, observations, prior=True)
    result.update(replay(args.binary, path, schemas, forms, rows, observations, prior=False))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as root:
        result = run(args, Path(root) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Supplied SQL INOUT procedure rows", result["contexts"], result["counts"])


if __name__ == "__main__":
    main()
