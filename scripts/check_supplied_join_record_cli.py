#!/usr/bin/env python3
"""Check grouped joined records without turning PostgreSQL's internal errors into static decisions."""
import argparse
from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import FORMS, INPUT, INPUT_SHA, describe, field, select
from check_sql_polymorphic_families_cli import assurance

PROFILE = "sqlean-pg16-supplied-join-record-v0.1"
FIXTURE = ROOT / "fixtures/factor_sources/sources/postgres/src/test/regress/sql/join.sql"
FIXTURE_SHA = "426e69145b95ab27c49ede14006891a5558022023ed55c89b6ff8faa1d443fb3"
SOURCES = {152: 983, 153: 989}
PRIOR_BINARY = "cb611d561ed3de64fefd2b6f86b641c534c3b1465e3027859847904105c1d4a9"
# The two original LEFT joins remain deferred. The positive examples below
# are generated controls and do not change either 557-statement population.
REGRESSION = {
    "tables": ("f533ce49a714603208c54e2396322ec3c6ac61071b76304ea510375664e18c3a",
               "1c6889847a6f2c13c8a5144053c0c3f2b42ed3eb51f9e79490bbc9bc591e3178"),
    "closed": ("8e78591e3331da0938e246c7be36259e54f328b84990706f6a9e970b57a79f96",
               "365f61f3afd2cf2e451204d2eb3ecc1913b282c3d08347319ef9c794cf8c76a9"),
}
INPUTS = "9e736adbf4537dd75ae334acb9ba599c96486c3ecc3bd3b01e09a49c42158d32"
SYNTAX = "266042069d7e48860862c8f21e14246f00214b796b164b93a0a75bc58716f2f6"
NATIVE = "d59283d4006fd2028fe243a6eeb7c0ed14f5299be34d97ca81a7cf8fcac9e9cc"
PRIOR = "8e33de901bb9de2d964f1435d337ab4a01c1edadb27aa78ff936dc7ee9cdaa37"
METADATA = "3d553dcf27f18ca62080f5d150f9e6bac516d54436a81d49c7f3148d112c029f"
ORIGINAL = [
    dict(assurance="declarative", status="unsupported", evidence="none", profile="sqlean-pg16-aggregate-v0.1",
         diagnostic=dict(code="aggregate_representation",
                         message="Query fields must have an exact PostgreSQL representation")),
    dict(assurance="executable", status="rejected", evidence="none", profile="sqlean-expanded-v0",
         diagnostic=dict(code="group_by", message="Independent grouping rules are not implemented yet")),
]


def col(name, typ, nullable=True):
    return dict(name=name, type=typ, nullable=nullable)


MIXED = dict(tables=[
    dict(name="parents", columns=[col("bucket", "int", False)]),
    dict(name="items", columns=[col("id", "bigint", False), col("units", "smallint")]),
    dict(name="flags", columns=[col("flag", "int", False)]),
])
COUNT = col("count", "bigint", False)
INTS = [col("q1", "bigint"), col("q2", "bigint"), col("f1", "int32")]
FIELDS = [col("id", "bigint", False), col("units", "smallint"), col("flag", "int32", False)]


@dataclass
class Case:
    label: str
    sql: str
    kind: str = "prior"
    columns: list | None = None
    row: dict | None = None


def positive(label, sql, use, alias, fields, key, count=COUNT):
    return Case(label, sql, "positive", [key, count],
                dict(relation=alias, use=use, type="record", nullable=False, fields=fields))


def matrix(rows):
    for i, line in SOURCES.items():
        source = rows[i]["sql"]
        require(rows[i]["locations"][0][:2] == ["src/test/regress/sql/join.sql", line]
                and source == "\n".join(FIXTURE.read_text().splitlines()[line-1:line+4]), i)
        for join in ("left", "full", "inner", "right"):
            base = source.replace("left join", join + " join")
            for mode in (("count", "star") if i == 152 else ("group",)):
                sql = base.replace("count(t23)", "count(t23.*)") if mode == "star" else base
                label = join + "-" + mode
                if join in ("left", "full"):
                    yield Case(label, sql, "backend")
                else:
                    yield positive(label, sql, "count" if i == 152 else "group", "t23", INTS,
                                   col("q2", "bigint") if i == 152 else col("t23", "record", False))
        # A derived table and a scalar column are distinct historical paths.
        yield Case(f"derived-{i}", source.replace("(int8_tbl t2", "(select * from int8_tbl t2"))
        yield Case(f"scalar-{i}", source.replace("count(t23)", "count(t23.q1)")
                   .replace("select t23,", "select t23.q1,").replace("group by t23 ", "group by t23.q1 "))
    inner = rows[152]["sql"].replace("left join", "inner join")
    for label, before, after in [
            ("alias-hidden", "count(t23)", "count(t2)"),
            ("ambiguous", "t23", "q2"),
            ("shadowed", "t23", "f1"),
            ("wrong-key", "group by t1.q2", "group by t1.q1"),
            ("unknown-field", "t3.f1", "t3.absent"),
            ("wrong-predicate", "t3.f1 = 0", "t3.f1 <> 0"),
            ("distinct", "count(t23)", "count(distinct t23)"),
            ("order", "order by 1", "order by 2"),
            ("filter", "group by", "where true group by"),
            ("duplicate-alias", "t23", "t1")]:
        yield Case(label, inner.replace(before, after))
    yield positive("shadowed-star", inner.replace("t23", "f1").replace("count(f1)", "count(f1.*)"),
                   "count", "f1", INTS, col("q2", "bigint"))


def custom():
    # The input key is NOT NULL. Only the RIGHT join can null-extend it.
    for join in ("INNER", "RIGHT"):
        src = (f" FROM parents p {join} JOIN (items i JOIN flags f ON 0=f.flag) bundle "
               "ON p.bucket=bundle.id")
        total = col("total", "bigint", False)
        yield positive("key-" + join, "SELECT p.bucket AS k, count(bundle) AS total" + src +
                       " GROUP BY p.bucket ORDER BY 1", "count", "bundle", FIELDS,
                       col("k", "int32", join == "RIGHT"), total)
        yield positive("row-" + join, "SELECT bundle AS b, count(*) AS total" + src +
                       " GROUP BY bundle ORDER BY 1", "group", "bundle", FIELDS,
                       col("b", "record", False), total)


def syntax(binary, path, cases):
    rows = typed(binary, path, [c.sql for c in cases])
    printed = typed(binary, path, [r["canonical"] for r in rows])
    for c, a, b in zip(cases, rows, printed, strict=True):
        require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"] and a["static"] == b["static"],
                ("typed round trip", c.label))
    return rows


def public(binary, path, case, row):
    answers = [[assurance(binary, sql, level, path) for level in ("contract", "checked")]
               for sql in (case.sql, row["canonical"])]
    require(answers[0] == answers[1] and answers[0][0] == row["static"], (case.label, answers))
    return answers[0]


def checked(case, pair):
    left, right = pair
    require(left["profile"] == PROFILE and left["status"] == "valid" and
            left["evidence"] == "declarative-derivation" and left["typePrecision"] == "exact" and
            left["outputColumns"] == case.columns and left["outputCollations"] == [None, None] and
            left["catalogUnchanged"] and left["externalConditions"] and left["joinRecord"] == case.row and
            "diagnostic" not in left and "outputCatalog" not in left, (case.label, left))
    require(right == dict(left, assurance="executable", status="checked", evidence="checker-acceptance",
                          typePrecision="family"), (case.label, right))


def catalog_controls(binary, path, schema, core, baseline):
    # An extra field cannot silently turn a partial context into a closed catalog.
    case = next(c for c in core if c.label == "inner-group")
    active = dict(searchPath=["public"], definitions=[])
    changed = [dict(t, columns=t["columns"] + [col("label", "text")]) if t["name"] == "int4_tbl" else t
               for t in schema["tables"]]
    contexts = {
        "empty-variables": dict(schema, rawModeVariables=[]),
        "variables": dict(schema, rawModeVariables=["t23"]),
        "wrong-path": dict(schema, routineRegistry=dict(active, searchPath=["elsewhere"])),
        "stored": dict(schema, routineRegistry=dict(active, definitions=[
            "CREATE FUNCTION public.some_other(int) RETURNS int AS 'SELECT $1' LANGUAGE sql"])),
        "nonintegral": dict(tables=changed),
        "extra": dict(schema, other=True),
        "missing": dict(tables=[t for t in schema["tables"] if t["name"] != "int4_tbl"]),
    }
    pairs, restored = {}, {}
    for label, metadata in contexts.items():
        path.write_text(json.dumps(metadata))
        row, = syntax(binary, path, [case])
        pair = public(binary, path, case, row)
        if label == "empty-variables":
            if baseline:
                require(pair == ORIGINAL, (label, pair))
            else:
                checked(case, pair)
            restored[label] = ORIGINAL
        else:
            require(all(r["profile"] != PROFILE and "joinRecord" not in r for r in pair), (label, pair))
            restored[label] = pair
        pairs[label] = pair
    historical = fingerprint([contexts, restored])
    require(historical == METADATA, ("metadata drift", historical))
    return dict(count=len(contexts), priorSha256=historical, reportsSha256=fingerprint(pairs),
                positive=["empty-variables"], retained=[k for k in contexts if k != "empty-variables"])


def native(db, sql, case):
    from psycopg import pq
    if case.kind == "backend":
        result = db.pgconn.prepare(b"", sql.encode())
        require(result.status == pq.ExecStatus.FATAL_ERROR, (case.label, result.status))
        err = [result.error_field(getattr(pq.DiagnosticField, key)).decode()
               for key in ("SQLSTATE", "MESSAGE_PRIMARY", "SOURCE_FILE", "SOURCE_FUNCTION", "SOURCE_LINE")]
        require(err[:4] == ["XX000", "unsupported join alias expression", "var.c",
                            "add_nullingrels_if_needed"] and int(err[-1]) > 0, (case.label, err))
        return err
    state, fields = describe(db, sql)
    if case.kind != "positive":
        return [state, fields]
    require(state == "00000" and fields == [field(c) for c in case.columns], (case.label, fields))
    # An anonymous record's output OID identifies its kind, not its fields.
    # Read an ordered group containing real NULL fields as well.
    result = db.execute(sql, prepare=False).pgresult
    values = [[cell.decode() if (cell := result.get_value(i, j)) is not None else None
               for j in range(result.nfields)] for i in range(result.ntuples)]
    return [state, fields, values]


def setup(db, schema, mixed):
    db.execute("SET search_path TO public")
    require(db.execute("SELECT current_schemas(true)").fetchone()[0] == ["pg_catalog", "public"], "path")
    for t in schema["tables"]:
        fields = ", ".join(c["name"] + " " + c["type"] + ("" if c["nullable"] else " NOT NULL")
                           for c in t["columns"])
        db.execute("CREATE TABLE " + t["name"] + "(" + fields + ")")
    if mixed:
        db.execute("INSERT INTO parents VALUES (1), (1), (3)")
        db.execute("INSERT INTO items VALUES (1, NULL), (2, 2)")
        db.execute("INSERT INTO flags VALUES (0), (1)")
    else:
        db.execute("INSERT INTO int8_tbl VALUES (1,10), (2,1), (3,1), (4,NULL), (NULL,NULL)")
        db.execute("INSERT INTO int4_tbl VALUES (0), (0), (1), (NULL)")


def reference(bins, schema, cases, rows, mixed):
    results = []
    with local_cluster(bins) as db:
        setup(db, schema, mixed)
        for case, row in zip(cases, rows, strict=True):
            source = native(db, case.sql, case)
            canonical = native(db, row["canonical"], case)
            require(source == canonical, ("native round trip", case.label, source, canonical))
            results.append(source)
    return results


def regression(path, binary, postgres):
    if not path:
        return False
    doc = json.loads(path.read_bytes())
    require(doc["binarySha256"] == binary and doc["postgresSha256"] == postgres and
            doc["formsSha256"] == FORMS and doc["inventorySha256"] == INPUT_SHA, "wrong regression report")
    for key, (static, checked_digest) in REGRESSION.items():
        require(doc[key]["staticSha256"] == static and doc[key]["checkedSha256"] == checked_digest and
                set(SOURCES) <= set(doc[key]["pendingIndices"]), ("regression projection", key))
    return True


def run(args, root):
    binary, pg, driver = digest(args.binary), digest(args.local_bin / "postgres"), digest(Path(__file__))
    require(digest(INPUT) == INPUT_SHA and digest(FIXTURE) == FIXTURE_SHA, "changed fixture")
    schema = json.loads(INPUT.read_bytes())["schema"]
    rows = select(args.vendored_report, schema)
    prior = regression(args.regression_report, binary, pg)
    core, mixed = list(matrix(rows)), list(custom())
    closed = dict(schema, routineRegistry=dict(searchPath=["public"], definitions=[]))
    groups = [("tables", schema, core), ("closed", closed, core), ("mixed", MIXED, mixed)]
    contexts = [[key, data, [[c.label, c.sql] for c in cases]] for key, data, cases in groups]
    forms, reports, restored, native_results, lines = {}, {}, {}, {}, set()
    reference_inputs = {}
    path = root / "schema.json"
    for key, metadata, cases in groups:
        path.write_text(json.dumps(metadata))
        entries = syntax(args.binary, path, cases)
        forms[key] = [[r["ast"], r["canonical"]] for r in entries]
        if key != "closed":
            reference_inputs[key] = (metadata, cases, entries)
        reports[key], restored[key] = [], []
        for c, entry in zip(cases, entries, strict=True):
            pair = public(args.binary, path, c, entry)
            if c.kind == "positive":
                if args.baseline_only:
                    require(pair == ORIGINAL, (key, c.label, pair))
                else:
                    checked(c, pair)
                old = ORIGINAL
            else:
                require(all(r["profile"] != PROFILE and "joinRecord" not in r for r in pair), (c.label, pair))
                if c.kind == "backend":
                    require(pair == ORIGINAL, (key, c.label, pair))
                old = pair
            reports[key].append(pair)
            restored[key].append(old)
    require(forms["tables"] == forms["closed"] and reports["tables"] == reports["closed"],
            "empty registry changed the results")
    signatures = [fingerprint(x) for x in (contexts, forms, restored)]
    require(signatures == [INPUTS, SYNTAX, PRIOR], ("projection drift", signatures))
    catalog = catalog_controls(args.binary, path, schema, core, args.baseline_only)
    # Only the pinned original and canonical forms may reach the ephemeral server.
    for key, (metadata, cases, entries) in reference_inputs.items():
        seen = reference(args.local_bin, metadata, cases, entries, key == "mixed")
        for c, result in zip(cases, seen, strict=True):
            if c.kind == "backend":
                lines.add(result.pop())
        native_results[key] = seen
    require(fingerprint(native_results) == NATIVE, ("native drift", fingerprint(native_results)))
    require(binary == digest(args.binary) and pg == digest(args.local_bin / "postgres") and
            driver == digest(Path(__file__)), "changed binaries or driver")
    kinds = Counter(c.kind for _, _, cases in groups for c in cases)
    return dict(serverVersion=160015, postgresCommit=COMMIT, driverSha256=driver,
                binarySha256=binary, postgresSha256=pg, baselineOnly=args.baseline_only,
                formsSha256=FORMS, inventorySha256=INPUT_SHA, fixtureSha256=FIXTURE_SHA, sources=SOURCES,
                priorBinarySha256=PRIOR_BINARY, priorReportsSha256=PRIOR, regressionCompared=prior,
                contexts=kinds, inputsSha256=INPUTS, syntaxSha256=SYNTAX, reportsSha256=fingerprint(reports),
                catalogControls=catalog, labels={k: [c.label for c in cases] for k, _, cases in groups},
                typedForms=2*(sum(kinds.values()) + catalog["count"]),
                directAssuranceChecks=4*(sum(kinds.values()) + catalog["count"]),
                nativeChecks=2*(len(core)+len(mixed)), nativeSha256=NATIVE, backendLines=sorted(lines),
                nativeExamples={c.label: r for c, r in zip(core, native_results["tables"], strict=True)
                                if c.label in ("left-count", "left-group", "right-group", "inner-count")})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--vendored-report", type=Path, required=True)
    parser.add_argument("--regression-report", type=Path)
    parser.add_argument("--baseline-only", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="sqlean-joined-") as tmp:
        doc = run(args, Path(tmp))
    if args.report_json:
        args.report_json.write_text(json.dumps(doc, indent=2, sort_keys=True) + "\n")
    print("Grouped aliased joins", doc["contexts"], doc["backendLines"])


if __name__ == "__main__":
    main()
