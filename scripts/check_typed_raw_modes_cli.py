#!/usr/bin/env python3
"""Compare every non-default mode witness and typed rendering against PostgreSQL 16."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_mutation_targets_cli import prepare, descriptor
from check_postgresql_cli import ROOT, connection, run, sql_literal

MODES = ("type-name", "plpgsql-expr", "plpgsql-assign1", "plpgsql-assign2", "plpgsql-assign3")
WITNESSES = ROOT / "fixtures/postgresql_grammar/production_witnesses.jsonl"
BRIDGE = ROOT / "fixtures/postgresql_grammar/oracle/raw_modes.c"
CONTROLS = (
    ("type-name", "FLOAT(0)"), ("type-name", "FLOAT(54)"), ("type-name", "FLOAT(53)"),
    ("plpgsql-expr", "atyp(p := 1) 'x'"), ("plpgsql-expr", "atyp(1 ORDER BY 2) 'x'"),
    ("plpgsql-assign1", "x.*.f := 1"), ("plpgsql-expr", "x.*.f"),
    ("type-name", "SETOF int[3][]"), ("type-name", "foo.bar%TYPE"),
    ("type-name", "SETOF foo.bar%TYPE"), ("plpgsql-expr", "1 BETWEEN SYMMETRIC 3 AND 0"),
    ("plpgsql-expr", "'abc' LIKE ANY (ARRAY['a%'])"),
    ("plpgsql-expr", "TREAT(1 AS integer)"), ("plpgsql-expr", "(1,2) OVERLAPS (3,4)"),
    ("plpgsql-expr", "DISTINCT ON (1) ORDER BY 1"),
    ("plpgsql-expr", "FOR READ ONLY"), ("plpgsql-expr", "1 AS café"),
    ("plpgsql-assign1", "x[1] := 3"), ("plpgsql-assign1", "x[1:2] := ARRAY[1,2]"),
    ("plpgsql-assign1", "$1 := 2"), ("plpgsql-assign2", "blk.x := 1"),
    ("plpgsql-assign3", "fn.blk.x = 1"), ("plpgsql-assign3", "x := 1"),
)
# These normalized forms preserve SQL meaning and are intentionally distinguished
# from PostgreSQL raw-tree identity. The source reconstruction remains exact.
NORMALIZATIONS = {
    "ORDER BY DEFAULT", "ORDER BY DEFAULT NULLS FIRST", "ORDER BY DEFAULT NULLS LAST",
    "ORDER BY DEFAULT , DEFAULT", "FROM witness_1 , witness_1",
    "DEFAULT NOT LIKE DEFAULT", "DEFAULT NOT ILIKE DEFAULT", "DEFAULT NOT IN ( DEFAULT )",
    "witness_1 ( ) WITHIN GROUP ( ORDER BY DEFAULT )", "JSON_ARRAYAGG ( DEFAULT ORDER BY DEFAULT )",
    "DISTINCT ON (1) ORDER BY 1",
}
EXITS = {"typed": 0, "grammar-rejected": 1, "action-rejected": 1, "typed-unavailable": 3, "inconclusive": 4}


def typed(binary, mode, source, *args):
    result = subprocess.run([binary, "--postgres-typed", "--mode", mode, *args], input=source,
                            text=True, capture_output=True)
    report = json.loads(result.stdout)
    assert result.returncode == EXITS[report["status"]] and not result.stderr, (source, result)
    return report


def native_rows(psql, library, cases):
    definitions = f"""
        SELECT current_setting('server_version_num');
        CREATE FUNCTION pg_temp.mode(text,int) RETURNS text AS {sql_literal(str(library))},
          'sqlean_raw_mode_info' LANGUAGE C STRICT;
        CREATE FUNCTION pg_temp.same(text,text,int) RETURNS bool AS {sql_literal(str(library))},
          'sqlean_raw_mode_equal' LANGUAGE C STRICT;
        CREATE FUNCTION pg_temp.info(text,int) RETURNS text LANGUAGE plpgsql AS $$
        BEGIN RETURN pg_temp.mode($1,$2); EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END $$;
        CREATE FUNCTION pg_temp.compare(text,text,int) RETURNS text LANGUAGE plpgsql AS $$
        BEGIN RETURN pg_temp.same($1,$2,$3)::text; EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END $$;
    """
    rows = []
    for mode, source, canonical in cases:
        values = (sql_literal(source), sql_literal(canonical), str(MODES.index(mode)+1))
        rows.append("SELECT pg_temp.info(s,m),pg_temp.info(c,m),pg_temp.compare(s,c,m) "
                    "FROM (VALUES (" + ",".join(values) + ")) AS inputs(s,c,m);")
    out = run([*psql, "-XqAt", "-v", "ON_ERROR_STOP=1"], input=definitions+"\n"+"\n".join(rows))
    version, *results = out.stdout.splitlines()
    assert int(version) // 10000 == 16
    return [tuple(line.split("|")) for line in results]


def static_controls(binary, catalog):
    cases = [
        ("type-name", "integer", "valid"), ("type-name", "absent_type", "unsupported"),
        ("plpgsql-expr", "1", "valid"), ("plpgsql-expr", "x", "valid"),
        ("plpgsql-assign1", "x := 1", "valid"), ("plpgsql-assign1", "$1 := 1", "valid"),
        ("plpgsql-assign1", "arr[1] := 3", "valid"), ("plpgsql-assign1", "arr[x] := 3", "valid"),
        ("plpgsql-assign1", "x := $1", "valid"), ("plpgsql-assign1", "fixed := 1", "invalid"),
        ("plpgsql-assign2", "blk.y := 1", "valid"), ("plpgsql-assign3", "fn.blk.y = 1", "valid"),
        ("plpgsql-assign3", "x := 1", "unsupported"),
    ]
    variables = [{"name": ["x"], "type": "int", "position": 1}, {"name": ["arr"], "type": "int[]"},
                 {"name": ["fixed"], "type": "int", "writable": False}, {"name": ["blk", "y"], "type": "int"},
                 {"name": ["fn", "blk", "y"], "type": "int"}]
    catalog.write_text(json.dumps({"tables": [], "rawModeVariables": variables}))
    for mode, source, status in cases:
        result = typed(binary, mode, source, "--schema", catalog)
        assert result.get("static", {}).get("status") == status, (source, result)
        if source == "fixed := 1":
            assert (result["static"]["code"], result["static"]["evidence"]) == ("postgresql.22005", "no-valid-output"), result
    for mode in MODES[1:]:
        source = "x" if mode == "plpgsql-expr" else "x := 1"
        assert typed(binary, mode, source)["static"]["status"] == "unsupported"
    return len(cases) + len(MODES) - 1


def compare_descriptors(binary, catalog, pg):
    tables = [{"name": n, "columns": [{"name": col, "type": "integer"} for col in ("a", "b")]}
              for n in ("l", "r")]
    catalog.write_text(json.dumps({"tables": tables, "rawModeVariables": []}))
    run([*pg, "-XqAt", "-v", "ON_ERROR_STOP=1"],
        input="CREATE TABLE l(a integer,b integer); CREATE TABLE r(a integer,b integer);")
    queries = [
        "TREAT(1 AS int)", "JSON_ARRAY(SELECT 1)", "JSON_ARRAY(SELECT NULL WHERE FALSE)",
        "1 BETWEEN SYMMETRIC 0 AND 3", "'x' LIKE ANY(ARRAY['x'])",
        "k.a,l.a,r.a FROM l JOIN r USING(a) AS k", "* FROM ROWS FROM(CURRENT_DATE)",
        "r.a FROM l JOIN r USING(a) AS r", "JSON_ARRAY(SELECT 1 FORMAT JSON)",
    ]
    states = prepare(pg, ["SELECT " + q for q in queries])
    for source, state in zip(queries, states, strict=True):
        result = typed(binary, "plpgsql-expr", source, "--schema", catalog)["static"]
        if state != "00000":
            assert (result["status"], result.get("code")) == ("invalid", "postgresql." + state), (source,result)
            continue
        assert result["status"] == "valid", (source, result)
        columns = result["result"]["expression"]["columns"]
        types = {"int32": "integer", "bool": "boolean"}
        observed = [[c["name"], types.get(c["type"]["base"], c["type"]["base"])] for c in columns]
        assert observed == descriptor(pg, "SELECT " + source), (source, observed)
        if source.startswith("JSON_ARRAY("):
            assert columns[0]["type"]["nullable"], (source, columns)
    return len(queries)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    binary = args.binary.resolve()
    rows = [json.loads(line) for line in WITNESSES.read_text().splitlines()]
    cases = [(r["mode"], r["sql"]) for r in rows if r["mode"] != "default"]
    assert Counter(m for m,_ in cases) == dict(zip(MODES, (393,878,3,1,1), strict=True))
    cases.extend(CONTROLS)
    with ThreadPoolExecutor(max_workers=4) as pool:
        results = list(pool.map(lambda e: typed(binary, *e), cases))
    inputs = [(m, s, r.get("canonical", s)) for (m,s),r in zip(cases, results, strict=True)]
    with TemporaryDirectory(prefix="sqlean-raw-modes-") as tmp:
        directory = Path(tmp)
        lib = directory / "raw_modes.so"
        bins = args.local_bin.resolve()
        headers = bins.parents[3] / "include/postgresql/16/server"
        if not (headers/"postgres.h").is_file():
            headers = Path(subprocess.check_output([bins/"pg_config","--includedir-server"], text=True).strip())
        subprocess.run(["cc","-fPIC","-shared","-I",headers,BRIDGE,"-o",lib], check=True)
        with connection(argparse.Namespace(local_bin=str(bins))) as pg:
            observed = native_rows(pg, lib, inputs)
            descriptor_checks = compare_descriptors(binary,directory/"tables.json",pg)
            commands = [
                ("DO $$DECLARE fixed CONSTANT integer := 0; BEGIN fixed := 1; END$$", "22005"),
                ("DO $$DECLARE x integer := 1; arr integer[]; BEGIN arr[x] := 3; END$$", "00000"),
                ("DO $$<<blk>> DECLARE y integer; BEGIN blk.y := 1; END$$", "00000"),
            ]
            probe = """CREATE FUNCTION pg_temp.body_state(q text) RETURNS text LANGUAGE plpgsql AS $fn$
                BEGIN EXECUTE q; RETURN '00000'; EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END $fn$;"""
            states = run([*pg, "-XqAt", "-v", "ON_ERROR_STOP=1"], input=probe + "\n" + "\n".join(
                f"SELECT pg_temp.body_state({sql_literal(q)});" for q, _ in commands)).stdout.splitlines()
            assert states == [state for _, state in commands], states
        checks = static_controls(binary,directory/"catalog.json")
    details, errors = [], []
    for (m,s,canonical), rep, (src,can,equal) in zip(inputs,results,observed,strict=True):
        obj = rep.get("node",{})
        tag = obj.get("node","")
        if tag == "PLAssignStmt":
            tag += "/" + str(obj.get("nnames"))
        accepted = src in {"TypeName","SelectStmt","PLAssignStmt/1","PLAssignStmt/2","PLAssignStmt/3"}
        if accepted:
            ok = rep["status"] == "typed" and tag == src and can == src and rep.get("source") == s
            tree = obj.get("expression",obj).get("ast")
            ok = ok and isinstance(tree,dict)
            if tag == "SelectStmt" or tag.startswith("PLAssignStmt/"):
                ok = ok and tree.get("constructor") == "Query" and isinstance(tree.get("body"), dict)
            ok = ok and (equal == "true" or (equal == "false" and m == "plpgsql-expr" and s in NORMALIZATIONS))
        else:
            if s in {"foo.bar%TYPE","SETOF foo.bar%TYPE"}:
                ok = rep["status"] == "grammar-rejected" and src == "42601"
            else:
                ok = rep["status"] == "action-rejected" and rep.get("sqlstate") == src
        detail = dict(mode=m,sql=s,canonical=canonical,status=rep["status"],sourceNode=src,renderedNode=can,
                      equal=equal,matched=ok)
        details.append(detail)
        if not ok:
            errors.append((detail, rep.get("reason")))
    if args.report_json:
        args.report_json.write_text(json.dumps(details,ensure_ascii=False,indent=2)+"\n")
    assert not errors, errors[:15]
    accepted = [x for x in details if x["status"] == "typed"]
    print(f"PASS: 1,276 production witnesses, {len(CONTROLS)} controls, "
          f"{len(accepted)} typed PostgreSQL root/nnames comparisons, "
          f"{sum(r['equal']=='true' for r in accepted)} structurally equal canonical raw trees, "
          f"{checks} static environment checks, {descriptor_checks} native descriptor/error comparisons, "
          f"{len(commands)} native PL/pgSQL block comparisons")


if __name__ == "__main__":
    main()
