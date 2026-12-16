#!/usr/bin/env python3
"""Compare typed statement lists with the PostgreSQL 16 default raw parser."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES
from check_postgresql_cli import ROOT, connection, run, sql_literal
from check_postgresql_raw_actions_cli import compile_oracle, digest

WITNESSES = ROOT / "fixtures/postgresql_grammar/production_witnesses.jsonl"
CONTROLS = [
    ("", []), (" ; /* ; */ ; -- ;\n", []),
    (";; /* α */ SELECT 'a;b' ; SELECT $body$;β$body$; ;", ["SELECT 'a;b'", "SELECT $body$;β$body$"]),
    ("BEGIN; /* ; /* ; */ ; */ COMMIT;", ["BEGIN", "COMMIT"]),
    ("CREATE FUNCTION f() RETURNS int LANGUAGE SQL BEGIN ATOMIC SELECT 1; SELECT 2; END; SELECT 3;",
     ["CREATE FUNCTION f() RETURNS int LANGUAGE SQL BEGIN ATOMIC SELECT 1; SELECT 2; END", "SELECT 3"]),
    ("DO $$BEGIN PERFORM 1; PERFORM 2; END$$; SELECT 3",
     ["DO $$BEGIN PERFORM 1; PERFORM 2; END$$", "SELECT 3"]),
    ("SELECT '雪' ; SELECT U&'d\\0061t' -- 尾", ["SELECT '雪'", "SELECT U&'d\\0061t'"]),
]


# Preserve typed, source-bound refutations already present for these productions.
# The live PG replay below also checks any additional native rejection represented
# by a typed AST, independent of membership in this baseline.
TYPED_REFUTATIONS = {
    33, 51, 60, 77, 78, 139, 144, 148, 149, 150, 151, 152, 153, 184,
    325, 329, 429, 433, 434, 444, 445, 446, 447, 512, 559, 583, 584,
    684, 799, 887, 924, 925, 947, 998, 1003, 1004, 1006, 1007,
}


# The SQLSTATE and failing statement are checked against PG's raw entry point.
# The rule number is the evidence carried by the typed script rejection.
REDUCTION_CONTROLS = [
    ("SELECT 1 LIMIT 2,3", "42601", 1738, 0),
    ("SELECT UNIQUE (SELECT 1)", "0A000", 2015, 0),
    ("SELECT UNIQUE (SELECT 1 LIMIT 2,3)", "42601", 1738, 0),
    ("SELECT 1 LIMIT UNIQUE (SELECT 2),3", "0A000", 2015, 0),
    ("SELECT 1; SELECT UNIQUE (SELECT 1); SELECT 1 LIMIT 2,3", "0A000", 2015, 1),
    ("SELECT 1; SELECT 1 LIMIT 2,3; SELECT UNIQUE (SELECT 1)", "42601", 1738, 1),
    ("CREATE ASSERTION a CHECK (json_array(RETURNING text FORMAT JSON ENCODING bad) IS NULL); CREATE EXTENSION e FROM pre", "22023", 2285, 0),
    ("SELECT json_array(RETURNING text FORMAT JSON ENCODING bad); CREATE EXTENSION e FROM pre", "22023", 2285, 0),
    ('CREATE SCHEMA s AUTHORIZATION NONE', "42939", 2353, 0),
    (r'CREATE SCHEMA s AUTHORIZATION U&"n\006fne"', "42939", 2353, 0),
    ('GRANT EXECUTE ON FUNCTION f(integer) TO "none"', "42939", 2353, 0),
    ('REVOKE EXECUTE ON FUNCTION f(integer) FROM NONE', "42939", 2353, 0),
    ('SELECT f(a ORDER BY a) WITHIN GROUP (ORDER BY b) FROM t', "42601", 2068, 0),
    ('SELECT f(DISTINCT a) WITHIN GROUP (ORDER BY b) FROM t', "42601", 2068, 0),
    ('SELECT f(VARIADIC a) WITHIN GROUP (ORDER BY b) FROM t', "42601", 2068, 0),
    ('SELECT n FROM t FETCH FIRST ROW WITH TIES', "42601", 1671, 0),
    ('SELECT n, (SELECT x ORDER BY x) FROM t FETCH FIRST ROW WITH TIES', "42601", 1671, 0),
    ('SELECT n FROM t ORDER BY n FETCH FIRST ROW WITH TIES FOR UPDATE SKIP LOCKED', "42601", 1671, 0),
    ('SELECT n FROM t ORDER BY n FOR UPDATE SKIP LOCKED FETCH FIRST ROW WITH TIES', "42601", 1670, 0),
    ("SELECT * FROM XMLTABLE('/' PASSING null COLUMNS a int __pg__is_not_null 1) x", "42601", 1869, 0),
    ("SELECT * FROM XMLTABLE('/' PASSING null COLUMNS a int bogus 1) x", "42601", 1865, 0),
    ("SELECT * FROM XMLTABLE('/' PASSING null COLUMNS a int PATH 'x' PATH 'z') x", "42601", 1865, 0),
    ("SELECT * FROM XMLTABLE('/' PASSING null COLUMNS a int NULL NOT NULL) x", "42601", 1865, 0),
    ("ALTER FUNCTION public.f.* STRICT", "42601", 1113, 0),
    ("ALTER PROCEDURE f[1] DEPENDS ON EXTENSION e", "42601", 1113, 0),
    ("SELECT ROW() OVERLAPS ROW(1,2)", "42601", 1998, 0),
    ("SELECT (1,2) OVERLAPS ROW(3)", "42601", 1998, 0),
    ("CREATE ASSERTION a CHECK (ROW(1,2,3) OVERLAPS (1,2))", "42601", 1998, 0),
    ("DROP OPERATOR IF EXISTS public.~ (integer[])", "42601", 1206, 0),
    ("CREATE EXTENSION IF NOT EXISTS ext WITH VERSION '1' FROM 'unpackaged'", "0A000", 665, 0),
    ('CREATE POLICY p ON t AS "PERMISSIVE"', "42601", 746, 0),
    (r'CREATE POLICY p ON t AS U&"unkn\006fwn"', "42601", 746, 0),
    ("CLUSTER (VERBOSE true) public.t[1] USING idx", "42601", 2326, 0),
    ("CLUSTER idx ON public.t.*", "42601", 2326, 0),
    ("CLUSTER a.b.c.d", "42601", 2326, 0),
    ("ALTER PUBLICATION p ADD TABLE t, public.x.*", "42601", 1382, 0),
    ("COPY (SELECT 1) TO PROGRAM STDOUT", "42601", 403, 0),
    ("COPY t TO PROGRAM STDIN WHERE x=1", "42601", 402, 0),
    ("COPY t TO STDOUT WHERE x=1", "42601", 402, 0),
    ("SELECT '雪'; DROP OPERATOR ~ (int); CREATE EXTENSION e FROM pre", "42601", 1206, 1),
    ("CREATE ROLE CURRENT_USER; CREATE EXTENSION e FROM pre", "42939", 2352, 0),
    ("CREATE EXTENSION e FROM pre; DROP OPERATOR + (int)", "0A000", 665, 0),
]
RAW_ACCEPTANCE_CONTROLS = [
    "CREATE FUNCTION f() RETURNS void[] LANGUAGE plpgsql AS $$BEGIN RETURN NULL; END$$",
    'CREATE SCHEMA s AUTHORIZATION "NONE"', 'GRANT EXECUTE ON FUNCTION f(integer) TO PUBLIC',
    'SELECT f(ALL a) WITHIN GROUP (ORDER BY b) FROM t', 'SELECT f(a ORDER BY b) FROM t',
    'SELECT n FROM t ORDER BY n FETCH FIRST ROW WITH TIES',
    'SELECT n FROM t ORDER BY n FETCH FIRST ROW ONLY FOR UPDATE SKIP LOCKED',
    "SELECT * FROM XMLTABLE('/' PASSING null COLUMNS a int PATH 'x' DEFAULT 0 NOT NULL) AS x",
    "SELECT ROW(1,2) OVERLAPS (3,4)",
    "SELECT (1,2) OVERLAPS ROW(ROW(3,4),5)",
    'CLUSTER "a.b"."x[1]"', "COPY t FROM PROGRAM 'STDIN'",
    "DROP OPERATOR IF EXISTS public.~ (NONE,integer[])", "CREATE POLICY p ON t AS PERMISSIVE",
    'CREATE POLICY p ON t AS "restrictive"', r'CREATE POLICY p ON t AS U&"permiss\0069ve"',
    """CREATE POLICY p ON t AS U&"restr!0069ctive" UESCAPE '!'""",
    "SELECT 'not DROP OPERATOR ~ (int)'",
]


def check_reduction_controls(reports, states):
    for sql, code, rule, index in REDUCTION_CONTROLS:
        report = reports[sql]
        assert states[sql] == code and report["status"] == "grammar-rejected", (sql, states[sql], report)
        assert report["evidence"] == "postgresql-raw-action", (sql, report)
        diag = report["diagnostic"]
        assert (diag["code"], diag["productionId"]) == ("postgresql." + code, rule), (sql, diag)
        assert sql.encode()[diag["startByte"]:diag["endByte"]].decode() == sql.split(";")[index].strip(), (sql, diag)
    for sql in RAW_ACCEPTANCE_CONTROLS:
        assert states[sql] == "00000|1" and reports[sql]["status"] == "typed", (sql, states[sql], reports[sql])


def native_counts(psql, library, sources):
    setup = """
        SET client_min_messages = error;
        SELECT current_setting('server_version_num');
        CREATE FUNCTION pg_temp.raw_count(text) RETURNS int AS %s, 'sqlean_raw_statement_count' LANGUAGE C STRICT;
        CREATE FUNCTION pg_temp.observe(sql text) RETURNS text LANGUAGE plpgsql AS $$
        BEGIN RETURN '00000|' || pg_temp.raw_count(sql); EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END $$;
    """ % sql_literal(str(library))
    statements = [setup, *["SELECT pg_temp.observe(" + sql_literal(s) + ");" for s in sources]]
    process = run([*psql, "-XqAt", "-v", "ON_ERROR_STOP=1"], input="\n".join(statements))
    version, *results = process.stdout.splitlines()
    assert int(version) // 10000 == 16 and len(results) == len(sources)
    return version, dict(zip(sources, results, strict=True))


def typed(exe, sql):
    p = subprocess.run([exe, "--postgres-typed", "--mode", "default"], input=sql,
                       capture_output=True, text=True, timeout=25)
    r = json.loads(p.stdout)
    assert p.returncode == {"typed": 0, "grammar-rejected": 1, "typed-unavailable": 3, "inconclusive": 4}[r["status"]], (sql, r)
    if r["status"] == "typed":
        end = 0
        for item in r["statements"]:
            assert end <= item["startByte"] < item["endByte"]
            end = item["endByte"]
            assert sql.encode()[item["startByte"]:end].decode() == item["source"]
    return r


def check_nested_placement(pg, exe):
    # PostgreSQL admits both subqueries at raw parsing, then rejects their placement
    # at the stage dictated by child relation and column resolution.
    cases = [
        ("SELECT * FROM (SELECT 1 INTO f) bar", "42601"),
        ("SELECT bad FROM LATERAL (SELECT n INTO TEMP f FROM absent) AS x(n) WHERE true", "42601"),
        ("SELECT * FROM (WITH t AS (UPDATE y SET a=a+1 RETURNING *) SELECT * FROM t) ss", "42P01"),
        ("SELECT x.n FROM (WITH d AS (DELETE FROM absent RETURNING n) SELECT n FROM d) AS x", "42P01"),
    ]
    for sql, state in cases:
        original = typed(exe, sql)
        assert original["status"] == "typed", (sql, original)
        form = original["statements"][0]["canonical"]
        for spelling in (sql, form):
            (item,) = typed(exe, spelling)["statements"]
            assert item["static"]["status"] == "invalid" and item["static"]["diagnostic"]["code"] == "postgresql." + state
            assert item["ast"]["mutationTree"]["program"]["derivedRange"]["child"]
            server = subprocess.run([*pg, "-XqAt", "-v", "ON_ERROR_STOP=1", "-v", "VERBOSITY=verbose"],
                                    input="PREPARE nested AS " + spelling, text=True, capture_output=True, timeout=30)
            assert server.returncode != 0 and "ERROR:  " + state in server.stderr, (sql, server.stderr)

    sql, _ = cases[2]
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "tables.json"
        path.write_text(json.dumps({"tables": [{"name": "y", "columns": [{"name": "a", "type": "int"}]}]}))
        for spelling in (sql, typed(exe, sql)["statements"][0]["canonical"]):
            out = subprocess.run([exe, "--postgres-typed", "--schema", path], input=spelling, text=True, capture_output=True)
            item = json.loads(out.stdout)["statements"][0]
            assert item["static"]["diagnostic"]["code"] == "postgresql.0A000", item
            server = subprocess.run([*pg, "-XqAt", "-v", "ON_ERROR_STOP=1", "-v", "VERBOSITY=verbose"],
                                    input="CREATE TEMP TABLE y(a int); PREPARE nested AS " + spelling,
                                    text=True, capture_output=True, timeout=30)
            assert server.returncode != 0 and "ERROR:  0A000" in server.stderr, (spelling, server.stderr)


def check_static_snapshots(exe):
    """Check statement-entry snapshots against the single-statement contract CLI."""
    query = "SELECT n FROM t"
    snapshots = [
        {"tables": [{"name": "t", "columns": [{"name": "n", "type": "int"}]}]},
        {"tables": []},
    ]
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "schemas.json"
        def invoke(sql, *opts):
            return subprocess.run([exe, *opts, "--schema", path], input=sql, text=True, capture_output=True, timeout=30)
        expected = []
        for snapshot in snapshots:
            path.write_text(json.dumps(snapshot))
            expected.append(json.loads(invoke(query, "--assurance", "contract").stdout))
        assert [obs["status"] for obs in expected] == ["valid", "invalid"]
        path.write_text(json.dumps({"statementContexts": snapshots}))
        script = query + "; " + query
        parsed = invoke(script, "--postgres-typed")
        doc = json.loads(parsed.stdout)
        assert parsed.returncode == 0 and doc["contextMode"] == "per-statement"
        assert [item["static"] for item in doc["statements"]] == expected
        first, second = doc["statements"]
        assert first["ast"] == second["ast"] and first["ast"]["query"]["query"]["constructor"] == "Query"
        assert first["ast"]["query"]["query"]["body"]["select"]["source"]["name"] == "t"
        path.write_text(json.dumps({"statementContexts": snapshots[:1]}))
        mismatch = invoke(script, "--postgres-typed")
        assert mismatch.returncode != 0 and "one schema snapshot" in mismatch.stderr
        path.write_text(json.dumps(snapshots[0]))
        shared = json.loads(invoke(script, "--postgres-typed").stdout)
        assert shared["contextMode"] == "shared-snapshot" and [r["static"] for r in shared["statements"]] == expected[:1] * 2
        assert json.loads(invoke(query, "--postgres-typed", "--max-transitions", "0").stdout)["status"] == "inconclusive"
        bodies = json.loads(invoke("DO $$BEGIN NULL; END$$; CREATE FUNCTION f() RETURNS int LANGUAGE sql AS 'SELECT 1'",
                                   "--postgres-typed").stdout)
        block, function = [item["ast"] for item in bodies["statements"]]
        assert isinstance(block["doBlock"]["body"], dict) and isinstance(function["routine"]["definition"]["body"], dict)

        # An invocation can fail on a reference that the PL compiler defers.
        for body, verdict in [("BEGIN PERFORM 1 FROM missing_table; RETURN 7; END", "invalid"),
                              ("BEGIN RETURN 7; END", "valid")]:
            sql = f"CREATE FUNCTION f() RETURNS int LANGUAGE plpgsql AS $b${body}$b$"
            direct = json.loads(invoke(sql, "--assurance", "contract").stdout)
            assert (direct["stage"], direct["status"]) == ("plpgsql-body", verdict), direct
            declaration = direct.pop("creationAssurance")
            assert declaration["stage"] == "plpgsql-creation" and declaration["status"] == "unsupported"
            assert declaration["diagnostic"]["code"] == "plpgsql.creation_catalog"
            item, = json.loads(invoke(sql, "--postgres-typed").stdout)["statements"]
            assert item["static"] == {**declaration, "bodyAssurance": direct}, item


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/sqlean")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    check_static_snapshots(args.binary)
    rows = [r for r in map(json.loads, WITNESSES.read_text().splitlines()) if r["mode"] == "default"]
    assert len(rows) == 1305
    # Bare ColId keywords after NOT exercise both lookahead and special
    # expression forms such as EXISTS that require '(' to introduce a call.
    inventory = WITNESSES.with_name("inventory.json")
    columns = ["SELECT NOT " + k["spelling"] for k in json.loads(inventory.read_text())["keywords"]
               if k["category"] in ("UNRESERVED_KEYWORD", "COL_NAME_KEYWORD")]
    assert len(set(columns)) == len(columns) == 370
    batches = [columns[i:i+50] for i in range(0, len(columns), 50)]
    controls = CONTROLS + [("; ".join(group), group) for group in batches]
    sources = list(dict.fromkeys([r["sql"] for r in rows] + [s for s, _ in controls]
                                 + [s for s, *_ in REDUCTION_CONTROLS] + RAW_ACCEPTANCE_CONTROLS))
    with ThreadPoolExecutor(4) as pool:
        reports = dict(zip(sources, pool.map(lambda s: typed(args.binary, s), sources), strict=True))
    renders = {s: "\n".join(i["canonical"] for i in r["statements"]) for s, r in reports.items() if r["status"] == "typed"}
    with TemporaryDirectory() as temp:
        library = compile_oracle(args.local_bin.resolve(), Path(temp))
        with connection(args) as pg:
            check_nested_placement(pg, args.binary)
            version, states = native_counts(pg, library, list(dict.fromkeys(sources + list(renders.values()))))
    for sql, wanted in controls:
        assert reports[sql]["status"] == "typed" and states[sql] == "00000|" + str(len(wanted)), (sql, reports[sql], states[sql])
        assert [s["source"] for s in reports[sql]["statements"]] == wanted
        assert states[renders[sql]] == states[sql], sql
    check_reduction_controls(reports, states)
    gaps = []
    raw_gaps = []
    changes = []
    counts = Counter()
    refuted = set()
    refutations = {}
    for row in rows:
        s = row["sql"]
        native = states[s]
        status = reports[s]["status"]
        counts[("accepted" if native.startswith("00000|") else "rejected") + "/" + status] += 1
        if native.startswith("00000|") and status != "typed":
            gaps.append({"id": row["id"], "sql": s, "diagnostic": reports[s]["diagnostic"]})
        if not native.startswith("00000|") and status != "typed":
            diag = reports[s].get("diagnostic")
            if (status != "grammar-rejected" or reports[s].get("evidence") != "postgresql-raw-action" or
                not isinstance(diag, dict) or diag.get("code") != "postgresql." + native):
                raw_gaps.append({"id": row["id"], "sql": s, "native": native, "report": reports[s]})
        if status == "typed":
            if states[renders[s]] != native:
                changes.append({"sql": s, "canonical": renders[s], "sourceState": native, "canonicalState": states[renders[s]]})
            if native.startswith("00000|"):
                assert len(reports[s]["statements"]) == int(native.split("|")[1])
            else:
                refuted.add(int(row["id"].split("-")[-1]))
                for form in [s, renders[s]]:
                    assert refutations.setdefault(form, native) == native
    def static_check(item):
        sql, code = item
        diagnostics = []
        for tier, status in [("contract", "invalid"), ("checked", "rejected")]:
            p = subprocess.run([args.binary, "--assurance", tier], input=sql, text=True, capture_output=True)
            r = json.loads(p.stdout)
            if (p.returncode, r["status"], r.get("diagnostic", {}).get("code")) != (EXIT_CODES[status], status, "postgresql." + code):
                diagnostics.append({"sql": sql, "native": code, "tier": tier, "report": r})
        return diagnostics
    with ThreadPoolExecutor(4) as pool:
        static_gaps = [issue for issues in pool.map(static_check, refutations.items()) for issue in issues]
    lost = sorted(TYPED_REFUTATIONS - refuted)
    report = {"server_version_num": version, "witnesses": len(rows), "controls": len(CONTROLS),
              "columnKeywordControls": len(columns), "inventorySha256": digest(inventory),
              "outcomes": dict(sorted(counts.items())), "canonicalChanges": changes, "native_accepted_typed_gaps": gaps,
              "rawReductionGaps": raw_gaps, "reductionControls": len(REDUCTION_CONTROLS),
              "reductionAcceptanceControls": len(RAW_ACCEPTANCE_CONTROLS),
              "staticRefutationGaps": static_gaps, "lostTypedRefutations": lost,
              "source_canonical_static_checks": 2 * len(refutations),
              "sha256": {"sqlean": digest(args.binary), "production_witnesses": digest(WITNESSES),
                         "postgres": digest(args.local_bin / "postgres"), "driver": digest(Path(__file__))}}
    if args.report_json:
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    assert not gaps, gaps
    assert not changes, changes
    assert not raw_gaps, raw_gaps
    assert not static_gaps, static_gaps
    assert not lost, lost
    print(f"PostgreSQL {version}, {len(rows)} default-mode production witnesses, {len(CONTROLS)} statement-list controls, {2 * len(refutations)} static refutation checks: {dict(counts)}")


if __name__ == "__main__":
    main()
