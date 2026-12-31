#!/usr/bin/env python3
"""Verify SQL composite argument field projections with an empty public registry."""
import argparse
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import NamedTuple

import psycopg

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance
from check_sql_signature_obligations_cli import pinned
from check_supplied_sql_rows_cli import catalog


FORMS = "cf7bbd381da6d7688716ae0bf11448cce1440bbf9150286cf733dea5e45a0d5f"
NATIVE = "c920c2ed37f7c41b535830ad185b7530df9b114327e11a82201a8758843dce58"
PRIOR = "3ca0b48a2d546e453a49a8340f8e1a9ad04a1ab3d9921ecf7ed1ac4dd1cb39eb"
RETAINED = "71414e59e7c980fcdff2712087c8f3c7132483ae4de0cbb7bac9c7c566848ac0"
PROJECTIONS = "d76bccbfe750aea1b17f3cd4e95b0d674657401b189f8e1bc6e6aa59af383d3b"
LIVE_RETAINED = "b75e954caaf51a6d5a0227e1700429e48ce404fb9b23518ce7017f547f864ccc"
WRAPPERS = (356, 357)  # Non-SELECT replay indices 406 and 408


class Case(NamedTuple):
    sql: str
    table: str
    field: str
    result: int
    volatility: str | None = None

    @property
    def accepted(self):
        return self.result not in (16, 1082)  # no integer assignment to boolean or date


def cases():
    keys, texts = pinned()
    # Non-SELECT replay indices 188 and 404. The two later wrappers depend on
    # installation of extractq2, which this SQL-body judgment does not establish.
    items = [Case(texts[keys.index(173)], "onek", "unique2", 23, "immutable"),
             Case(texts[keys.index(355)], "int8_tbl", "q2", 20, "immutable")]
    for name, body, field, target, oid, attr in [
        ("plain_field", "t.q2", "q2", "bigint", 20, None),
        ("position_field", "($1).q1", "q1", "bigint", 20, "stable"),
        ("narrow_field", "(t).q1", "q1", "integer", 23, "volatile"),
        ("text_field", "t.q2 AS value", "q2", "text", 25, None),
        ("wrong_plain", "t.q2", "q2", "boolean", 16, None),
        ("wrong_const", "t.q2", "q2", "boolean", 16, "immutable"),
        ("wrong_position", "($1).q1", "q1", "date", 1082, "stable"),
    ]:
        sql = f"CREATE FUNCTION {name}(t int8_tbl) RETURNS {target} LANGUAGE SQL {attr or ''} AS $$SELECT {body}$$;"
        items.append(Case(sql, "int8_tbl", field, oid, attr))
    items.extend([
        Case("CREATE FUNCTION direct_field(t int8_tbl) RETURNS bigint LANGUAGE SQL RETURN t.q2;",
             "int8_tbl", "q2", 20),
        Case("CREATE FUNCTION atomic_field(t int8_tbl) RETURNS bigint LANGUAGE SQL BEGIN ATOMIC RETURN t.q1; END;",
             "int8_tbl", "q1", 20),
    ])
    controls = [texts[keys.index(k)] for k in WRAPPERS]
    for name, result, body, attr in [
        ("no_field", "bigint", "t.absent", "immutable"),
        ("no_arg", "bigint", "z.q2", ""),
        ("no_position", "bigint", "($2).q1", ""),
        ("whole_arg", "int8_tbl", "t", "stable"),
        ("strict_arg", "bigint", "t.q2", "strict"),
        ("computed_arg", "bigint", "t.q2 + 1", "immutable"),
        ("set_arg", "SETOF bigint", "t.q1", ""),
    ]:
        controls.append(f"CREATE FUNCTION {name}(t int8_tbl) RETURNS {result} LANGUAGE SQL {attr} AS $$SELECT {body}$$;")
    controls.append("CREATE FUNCTION filtered_arg(t onek) RETURNS SETOF onek LANGUAGE SQL "
                    "AS $$SELECT * FROM onek WHERE unique1 = t.unique2$$;")
    return items, controls


def native(db, sql, case, name, relation):
    # Check the actual nominal input OID. Object OIDs vary between clusters,
    # so keep the qualified table name in the permanent observation.
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            require(case.accepted, ("unexpected acceptance", sql))
            [(routine, arguments, result, volatility, names, scalar)] = db.execute("""
                SELECT proname, proargtypes::oid[], prorettype, provolatile, proargnames, NOT proretset
                FROM pg_proc WHERE pronamespace='public'::regnamespace AND prolang=14 AND prokind='f'
            """).fetchall()
            require(routine == name and arguments == [relation["rowType"]] and names == ["t"] and scalar
                    and result == case.result and volatility == (case.volatility or "volatile")[0], (sql, arguments))
            # Distinct field values detect selection of the wrong attribute.
            q = db.execute(f"SELECT public.{routine}(t), public.{routine}(NULL::public.{case.table}) "
                           f"FROM public.{case.table} AS t")
            expected = {"unique2": 31, "q1": 17, "q2": 43}[case.field]
            value = str(expected) if result == 25 else expected
            require([c.type_code for c in q.description] == [result, result] and q.fetchall() == [(value, None)],
                    ("actual argument or result", sql))
            return ["00000", name, "public." + case.table, result, volatility, value]
    except psycopg.Error as exc:
        require(not case.accepted and exc.sqlstate == "42P13", (sql, str(exc)))
        return [exc.sqlstate, name, exc.diag.message_detail]
    finally:
        require(db.execute("SELECT count(*) FROM pg_proc WHERE pronamespace='public'::regnamespace").fetchone() == (0,),
                "function escaped rollback")


def native_wrapper(db, sql):
    # The preceding field projections were rolled back. The empty registry
    # describes precisely this state, before extractq2 has been installed.
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
    except psycopg.Error as exc:
        require(exc.sqlstate == "42883" and
                exc.diag.message_primary == "function extractq2(int8_tbl) does not exist", (sql, str(exc)))
        return
    raise AssertionError(("unexpected wrapper acceptance", sql))


def contexts(schemas, count, total):
    closed = schemas["closed"]
    qualified = dict(closed, tables=schemas["qualified"]["tables"])
    yield "tables", schemas["tables"], range(count), False
    yield "closed", closed, range(total), True
    yield "qualifiedTables", dict(tables=qualified["tables"]), range(count), False
    yield "qualified", qualified, range(count), True
    # Apply each boundary to a volatile-attribute definition and a plain one.
    registered = "CREATE FUNCTION public.unrelated(x int) RETURNS int LANGUAGE SQL AS $$SELECT x$$"
    for key, schema in [
        ("nonempty", dict(closed, routineRegistry=dict(searchPath=["public"], definitions=[registered]))),
        ("path", dict(closed, routineRegistry=dict(searchPath=["private"], definitions=[]))),
        ("malformed", dict(closed, routineRegistry=dict(searchPath=["public"], definitions=None))),
        ("extra", dict(closed, rawModeVariables=[])),
        ("namespace", schemas["namespace"]),
        ("full", schemas["full"]),
    ]:
        yield key, schema, (1, 2), False
    for key, change in [("hidden", dict(exposeUnqualified=False)), ("otherSchema", dict(schema="elsewhere"))]:
        altered = deepcopy(qualified)
        row, = [t for t in altered["tables"] if t["name"] == "int8_tbl"]
        row.update(change)
        yield key, altered, (1, 2), False


def inspect(binary, path, forms, indices):
    originals = typed(binary, path, [forms[i][0] for i in indices])
    printed = typed(binary, path, [forms[i][1] for i in indices])
    for i, a, b in zip(indices, originals, printed, strict=True):
        sql, canonical, ast = forms[i]
        require(a["canonical"] == b["canonical"] == canonical and a["ast"] == b["ast"] == ast and
                a["static"] == b["static"], ("typed round trip", sql))
        reports = [[assurance(binary, s, k, path) for k in ("contract", "checked")] for s in (sql, canonical)]
        require(reports[0] == reports[1] and reports[0][0] == a["static"], ("direct parity", sql, reports))
        doc, checked = reports[0]
        wanted = dict(doc, assurance="executable")
        if doc["status"] == "valid":
            wanted.update(status="checked", evidence="checker-acceptance", typePrecision="family")
        elif doc["status"] == "invalid":
            wanted["status"] = "rejected"
        require(checked == wanted, ("tier parity", sql, reports[0]))
        yield i, reports[0]


def verify(case, doc, row):
    fields = [c["name"] for c in row["columns"]]
    require(doc["stage"] == "sql-body" and doc["externalConditions"] and
            doc.get("projectionVolatility") == case.volatility and
            doc["compositeInputs"] == [dict(position=1, name=case.table, schema=row.get("schema"),
                                            argument="t", fields=fields)] and
            not {"outputRoutine", "outputRoutineRegistry", "creationAssurance", "invocationAssurance"}.intersection(doc),
            (case.sql, doc))
    if case.accepted:
        require(doc["status"] == "valid" and doc["evidence"] == "declarative-derivation" and
                doc["outputColumns"] == doc["outputCollations"] == [], (case.sql, doc))
    else:
        require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql.42P13"
                and doc["evidence"] == "none" and "outputColumns" not in doc, (case.sql, doc))


def replay(binary, path, schemas, items, forms, prior):
    results, held, compact, groups = [], [], {}, {}
    history, retained, fallback, boundaries = [], [], {}, []
    wrappers = range(len(items), len(items) + len(WRAPPERS))
    for mode, schema, indices, lifted in contexts(schemas, len(items), len(forms)):
        path.write_text(json.dumps(schema))
        rows = {row["name"]: row for row in schema["tables"]}
        counts = groups[mode] = Counter()
        if not prior and mode in ("tables", "nonempty", "extra"):
            for i, pair in inspect(binary, path, forms, wrappers):
                if mode == "tables":
                    fallback[i] = pair
                require(pair == fallback[i] and pair[0]["status"] == "unsupported" and
                        pair[0]["diagnostic"]["code"] == "routine_signature", (mode, forms[i][0], pair))
                boundaries.append([mode, i, pair])
        for i, pair in inspect(binary, path, forms, indices):
            doc = pair[0]
            changed = lifted and i < len(items)
            missing = not prior and mode == "closed" and i in wrappers
            if mode in ("tables", "qualifiedTables"):
                compact[i] = pair
                verify(items[i], doc, rows[items[i].table])
            elif missing:
                require(doc["status"] == "invalid" and doc["evidence"] == "none" and
                        doc["profile"] == "sqlean-pg16-supplied-absent-call-v0.1" and
                        doc["stage"] == "sql-body" and doc["missingFunction"] == "extractq2" and
                        doc["diagnostic"]["code"] == "postgresql.42883" and doc["externalConditions"] and
                        not any(k.startswith("output") for k in doc) and
                        {"compositeInputs", "routineOutputColumns", "creationAssurance", "invocationAssurance"}.isdisjoint(doc),
                        (mode, forms[i][0], doc))
            elif changed and not prior:
                require(pair == compact[i], ("different projection evidence", mode, forms[i][0], pair))
            elif mode == "malformed":
                require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "environment.routineRegistry"
                        and "compositeInputs" not in doc, (mode, forms[i][0], doc))
            else:
                require(doc["status"] == "unsupported" and doc["evidence"] == "none" and
                        doc["diagnostic"]["code"] == "routine_signature" and "compositeInputs" not in doc,
                        (mode, forms[i][0], doc))
            counts[doc["status"]] += 1
            results.append([mode, i, pair])
            # Before missing-callee analysis both wrappers had exactly their
            # tables-only reports. Project just those two rows for the old
            # 70-context and 48-control fingerprints, keeping live reports above.
            history.append([mode, i, fallback[i] if missing else pair])
            if not changed:
                held.append(history[-1])
                if not missing:
                    retained.append(results[-1])
    require(len(results) == 70 and len(held) == 48 and fingerprint(held) == RETAINED,
            ("changed compact or boundary evidence", fingerprint(held)))
    require(fingerprint(history) == (PRIOR if prior else PROJECTIONS),
            ("changed historical reports", fingerprint(history)))
    if prior:
        return
    require(len(boundaries) == 6 and len(retained) == 46 and fingerprint(retained) == LIVE_RETAINED,
            ("changed wrapper boundaries or retained reports", fingerprint(retained)))
    return dict(counts=sum(groups.values(), Counter()), cohorts=groups, contexts=len(results),
                retained=len(retained), lifted=len(results)-len(retained), retainedSha256=fingerprint(retained),
                reportsSha256=fingerprint(results), projectionReportsSha256=PROJECTIONS, projectionRetained=len(held),
                wrapperBoundaries=len(boundaries), wrapperBoundarySha256=fingerprint(boundaries),
                wrapperBoundaryTypedChecks=2*len(boundaries), wrapperBoundaryDirectChecks=4*len(boundaries),
                typedChecks=2*len(results), directAssuranceChecks=4*len(results))


def run(args, root):
    path = root / "schema.json"
    binary, postgres = digest(args.binary), digest(args.local_bin / "postgres")
    items, controls = cases()
    strings = [c.sql for c in items] + controls
    path.write_text('{"tables":[]}')
    syntax = typed(args.binary, path, strings)
    forms = [[sql, t["canonical"], t["ast"]] for sql, t in zip(strings, syntax, strict=True)]
    require(fingerprint(forms) == FORMS, ("changed inputs, AST or canonical SQL", fingerprint(forms)))
    names = [t["ast"]["routine"]["definition"]["name"] for t in syntax]
    observations = []
    with local_cluster(args.local_bin) as db:
        schemas = catalog(db, names)
        relations = {r["name"]: r for r in schemas["full"]["languageRoutineState"]["declarationRelations"]}
        db.execute("INSERT INTO public.onek(unique1, unique2) VALUES (13, 31)")
        db.execute("INSERT INTO public.int8_tbl(q1, q2) VALUES (17, 43)")
        for i, case in enumerate(items):
            a, b = [native(db, s, case, names[i], relations[case.table]) for s in forms[i][:2]]
            require(a == b, ("native round trip", case.sql, a, b))
            observations.append(a)
        for sql, canonical, _ in forms[len(items):len(items)+len(WRAPPERS)]:
            for text in (sql, canonical):
                native_wrapper(db, text)
    require(fingerprint(observations) == NATIVE, ("native projections", observations, fingerprint(observations)))
    if args.prior_binary:
        previous = digest(args.prior_binary)
        replay(args.prior_binary, path, schemas, items, forms, prior=True)
        require(previous == digest(args.prior_binary), "changed prior executable")
    result = replay(args.binary, path, schemas, items, forms, prior=False)
    if args.prior_binary:
        result.update(priorBinarySha256=previous)
    require(binary == digest(args.binary) and postgres == digest(args.local_bin / "postgres"), "changed executable")
    result.update(binarySha256=binary, postgresSha256=postgres, driverSha256=digest(Path(__file__)),
                  serverVersion=160015, formsSha256=FORMS, nativeSha256=NATIVE, nativeChecks=2*len(items),
                  fixtureTypedChecks=len(forms), priorSha256=PRIOR, projectionRetainedSha256=RETAINED,
                  wrapperNativeChecks=2*len(WRAPPERS), wrapperSqlstates={"42883": len(WRAPPERS)},
                  sqlstates=Counter(o[0] for o in observations))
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
    print("Supplied SQL argument projections", result["contexts"], result["counts"])


if __name__ == "__main__":
    main()
