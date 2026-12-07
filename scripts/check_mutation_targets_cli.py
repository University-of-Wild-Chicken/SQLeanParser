#!/usr/bin/env python3
"""Check typed PostgreSQL 16 write targets, native PREPARE and concrete refutations."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_create_schema_cli import native
from check_postgresql_cli import ROOT, connection, run, sql_literal
from check_postgresql_raw_actions_cli import compile_oracle, oracle, typed

FAMILIES = {"InsertStmt", "UpdateStmt", "DeleteStmt", "MergeStmt"}
PROFILE = "sqlean-pg16-mutation-targets-v0.1"

# A positioned cursor is resolved during execution. PREPARE still checks the
# target and RETURNING descriptor. No cursor is declared in this fixture.
CONTROLS = [
    ("UPDATE ONLY public.mt_target AS m SET (a,b)=ROW(2,3) RETURNING a,b", "00000"),
    ("UPDATE mt_target * SET (a,b)=ROW(1,2) RETURNING a", "00000"),
    ("UPDATE ONLY mt_target SET arr[2]=5 RETURNING a", "00000"),
    ("UPDATE ONLY mt_target SET arr[1:2]=ARRAY[2,3] RETURNING arr", "00000"),
    ("UPDATE ONLY mt_target SET arr[:]=ARRAY[2,3] RETURNING a", "00000"),
    ("UPDATE ONLY mt_target SET arr[1]=2,arr[2]=3 RETURNING a", "00000"),
    ("INSERT INTO mt_target(arr[2]) VALUES(8) RETURNING a", "00000"),
    ("INSERT INTO mt_target(arr[1],arr[2]) VALUES(8,9) RETURNING arr", "00000"),
    ("DELETE FROM ONLY mt_target WHERE CURRENT OF mt_cursor RETURNING a", "00000"),
    ("WITH d AS (SELECT 1 AS a) MERGE INTO ONLY mt_target USING d ON mt_target.a=d.a WHEN MATCHED THEN DELETE", "00000"),
    ("WITH d AS MATERIALIZED (SELECT 1 AS a) MERGE INTO ONLY mt_target USING d ON mt_target.a=d.a WHEN MATCHED THEN DELETE", "00000"),
    ("MERGE INTO mt_target t USING mt_source s ON t.a=s.a WHEN MATCHED THEN UPDATE SET (a,b)=(SELECT s.b,s.a)", "00000"),
    ("MERGE INTO mt_target t USING mt_source s ON t.a=s.a WHEN MATCHED THEN UPDATE SET (a,b)=ROW(s.b,s.a)", "00000"),
    ("MERGE INTO ONLY mt_target USING mt_source ON mt_target.a=mt_source.a WHEN MATCHED THEN DELETE", "00000"),
    ("WITH d AS (MERGE INTO mt_target USING mt_source ON true WHEN MATCHED THEN DELETE) DELETE FROM mt_target", "0A000"),
    ("WITH d AS (SELECT INTO x) DELETE FROM mt_target", "42601"),
    ("WITH d AS (SELECT) SEARCH DEPTH FIRST BY a SET k DELETE FROM mt_target", "42601"),
    ("WITH d AS (SELECT) CYCLE a SET cycle USING path DELETE FROM mt_target", "42601"),
    ("WITH RECURSIVE d AS (SELECT 1 AS a) MERGE INTO mt_target USING d ON true WHEN MATCHED THEN DELETE", "42601"),
    ("UPDATE ONLY mt_target SET (a,b)=ROW(1)", "42601"),
    ("UPDATE mt_target SET (a)=DEFAULT", "0A000"),
    ("INSERT INTO mt_target SELECT 1 INTO dest", "42601"),
    ("UPDATE ONLY mt_target SET arr[1]=DEFAULT", "0A000"),
    ("UPDATE ONLY mt_target SET a[1]=5", "42804"),
    ("INSERT INTO mt_target(a[1]) VALUES(5)", "42804"),
    ("UPDATE ONLY mt_target SET no_col.sub=5", "42703"),
    ("UPDATE ONLY mt_target SET a . * = 1", "0A000"),
    ("UPDATE ONLY missing SET (a)=DEFAULT", "42P01"),
]


RANGE_CONTROLS = [
    ("SELECT q.a FROM (mt_target) q", False),
    ("SELECT * FROM (mt_target,mt_source) q", False),
    ("SELECT * FROM ((mt_target CROSS JOIN mt_source) q) r", False),
    ("SELECT * FROM (mt_target CROSS JOIN mt_source) q", True),
    ("SELECT * FROM ((mt_target CROSS JOIN mt_source)) q", True),
    ("SELECT * FROM ONLY (mt_target) q", True),
]


def corpus():
    synthetic = json.loads((ROOT / "fixtures/postgresql_grammar/synthetic.json").read_text())
    concrete = map(json.loads, (ROOT / "fixtures/statement_families/concrete.jsonl").read_text().splitlines())
    rows = []
    for group in (synthetic, concrete):
        cohort = [r for r in group if r["grammar_family"] in FAMILIES]
        assert Counter(r["grammar_family"] for r in cohort) == {f: 50 for f in FAMILIES}
        rows.extend(r["sql"] for r in cohort)
    return rows


def prepare(pg, statements):
    fn = """CREATE FUNCTION pg_temp.probe(q text) RETURNS text LANGUAGE plpgsql AS $$
        BEGIN EXECUTE 'PREPARE sqlean_mutation AS ' || q; DEALLOCATE sqlean_mutation; RETURN '00000';
        EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END$$;"""
    query = fn + "\n" + "\n".join("SELECT pg_temp.probe(" + sql_literal(s) + ");" for s in statements)
    return run([*pg, "-XqAt", "-v", "ON_ERROR_STOP=1"], input=query).stdout.splitlines()


def descriptor(pg, stmt):
    query = stmt.strip().removesuffix(";") + "\n\\gdesc\n"
    lines = run([*pg, "-XqAt", "-v", "ON_ERROR_STOP=1"], input=query).stdout.splitlines()
    if lines == ["The command has no result, or the result has no columns."]:
        return []
    return [row.split("|", 1) for row in lines]


def derivations(lean_root, schema, outcomes, tmp):
    file = tmp / "observations.json"
    file.write_text(json.dumps([[sql, [state, names]] for sql, state, names in outcomes]))
    code = """import Tests.MutationTargets
open SQLean.Tests
#eval show IO Unit from do
  let some schema ← IO.getEnv "SQLEAN_MUTATION_SCHEMA" | throw (IO.userError "schema")
  let some cases ← IO.getEnv "SQLEAN_MUTATION_CASES" | throw (IO.userError "observations")
  let (bad,good,pending) ← replayMutationTargets schema cases
  IO.println s!"{bad} {good} {pending}"
"""
    env = {**os.environ, "SQLEAN_MUTATION_SCHEMA": str(schema), "SQLEAN_MUTATION_CASES": str(file)}
    proc = subprocess.run(["lake", "env", "lean", "--stdin"], input=code, cwd=lean_root, env=env,
                          capture_output=True, text=True, timeout=300)
    assert proc.returncode == 0, (proc.stdout, proc.stderr)
    return list(map(int, proc.stdout.strip().split()))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/sqlean")
    ap.add_argument("--lean-root", type=Path, default=ROOT)
    ap.add_argument("--local-bin", required=True, type=Path)
    args = ap.parse_args()
    original = corpus()
    with TemporaryDirectory() as temp, connection(args) as pg:
        tmp = Path(temp)
        library = compile_oracle(args.local_bin.resolve(), tmp)
        all_sql = original + [s for s, _ in CONTROLS]
        forms = [(s, typed(args.binary, s)) for s in all_sql]
        for s, canonical in forms:
            if canonical is not None:
                assert typed(args.binary, canonical) == canonical, s
        texts = list(dict.fromkeys(all_sql + [c for _, c in forms if c is not None]))
        version, raw = oracle(pg, library, texts)
        range_forms = [(s, typed(args.binary, s), accepted) for s, accepted in RANGE_CONTROLS]
        _, range_states = oracle(pg, library, [s for s, _, _ in range_forms])
        for s, shape, expected in range_forms:
            assert (shape is not None) == expected == (range_states[s] == "00000"), (s, shape, range_states[s])
        for s, canonical in forms:
            assert (canonical is not None) == (raw[s] == "00000"), (s, raw[s], canonical)
            if canonical is not None:
                assert raw[canonical] == "00000", (s, canonical, raw[canonical])
        rejected = sum(c is None for _, c in forms)
        assert rejected == 5

        catalog = tmp / "catalog.json"
        catalog.write_text(json.dumps({"tables": []}))
        upstream = [(s, c) for s, c in forms[:len(original)] if c is not None]
        prepared = prepare(pg, [v for pair in upstream for v in pair])
        rows = []
        for (s, c), state, canonical_state in zip(upstream, prepared[::2], prepared[1::2], strict=True):
            assert state == canonical_state, (state, canonical_state, s, c)
            names = [r[0] for r in descriptor(pg, s)] if state == "00000" else []
            rows.extend([(s, state, names), (c, state, names)])
        bad, good, pending = derivations(args.lean_root, catalog, rows, tmp)
        assert bad + good + pending == 790 and bad >= 660, (bad, good, pending)

        names = ["mt_target", "mt_source"]
        native(pg, "".join(f"CREATE TABLE {n}(a integer,b integer,arr integer[]);" for n in names))
        columns = [{"name": n, "type": t} for n, t in [("a", "integer"), ("b", "integer"), ("arr", "integer[]")]]
        catalog.write_text(json.dumps({"tables": [
            {"schema": "public", "name": n, "exposeUnqualified": True, "columns": columns} for n in names]}))
        controls = forms[len(original):]
        observed = prepare(pg, [v for pair in controls for v in pair])
        checks = []
        for ((sql, canonical), (_, expected), state, canonical_state) in zip(
                controls, CONTROLS, observed[::2], observed[1::2], strict=True):
            assert expected == state == canonical_state, (sql, state, canonical_state)
            for s in (sql, canonical):
                columns = descriptor(pg, s) if state == "00000" else []
                proc = subprocess.run([args.binary, "--assurance", "contract", "--schema", catalog], input=s,
                                      capture_output=True, text=True, timeout=30)
                report = json.loads(proc.stdout)
                expected_profile = ("sqlean-pg16-mutation-v0.1" if
                    sql.startswith("MERGE INTO mt_target t ") else PROFILE)
                assert report["profile"] == expected_profile, (s, report)
                if state == "00000":
                    assert report["status"] == "valid" and proc.returncode == 0, (s, report)
                    assert [c["name"] for c in report["outputColumns"]] == [r[0] for r in columns]
                    for col, (_, native_type) in zip(report["outputColumns"], columns, strict=True):
                        assert {"int32": "integer"}.get(col["type"], col["type"]) == native_type, (col, native_type)
                else:
                    assert report["status"] == "invalid" and report["diagnostic"]["code"] == "postgresql." + state, (s, report)
                checks.append((s, state, [r[0] for r in columns]))
        control_bad, control_good, rest = derivations(args.lean_root, catalog, checks, tmp)
        assert not rest and control_bad + control_good == len(checks)
    print(f"PostgreSQL {version}: {len(upstream)} typed corpus statements, {rejected} matching raw-action rejections, "
          f"{len(rows)+len(checks)} PREPARE observations, {bad+control_bad} concrete Lean refutations, "
          f"{good+control_good} certified descriptors and {pending} source/canonical cases without a derivation.")


if __name__ == "__main__":
    main()
