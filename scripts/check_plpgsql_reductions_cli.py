#!/usr/bin/env python3
"""Trace every pinned PL/pgSQL source reduction using the PostgreSQL compiler."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from check_create_schema_cli import native
from check_foreign_tables_cli import bootstrap as foreign_bootstrap, snapshot as foreign_snapshot
from check_plpgsql_grammar_inventory import ENTRIES, ROOT, SOURCE, inventory
from check_postgresql_cli import connection
from check_prepared_materialization_cli import canon, invoke

FIXTURE = ROOT/"fixtures/plpgsql_grammar"
UNCONDITIONAL_ERRORS = {22,97,98,117,146,147}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compile_tracer(binaries, cache, includes=None):
    source = FIXTURE/"compiler"
    hashes = json.loads((source/"sources.json").read_text())
    for name, record in hashes.items():
        assert digest(source/name) == record["sha256"], name

    def run(args, **kwargs):
        return subprocess.run(args,cwd=cache,check=True,**kwargs)

    run(["bison","-Wno-deprecated","-Wno-other","-d","-o","pl_gram.c",SOURCE])
    grammar = cache/"pl_gram.c"
    generated = grammar.read_text()
    for before, after in [
        ("#define YYNRULES  253", "#define YYNRULES  253\nstatic unsigned char sqlean_marks[YYNRULES + 1];"),
        ("yyreduce:\n", "yyreduce:\n  sqlean_marks[yyn] |= 1;\n"),
        ('  YY_SYMBOL_PRINT ("-> $$ =",', '  sqlean_marks[yyn] |= 2;\n  YY_SYMBOL_PRINT ("-> $$ =",'),
    ]:
        assert generated.count(before) == 1
        generated = generated.replace(before, after)
    grammar.write_text(generated + (FIXTURE/"trace_functions.c").read_text())

    with (cache/"plerrcodes.h").open("w") as out:
        run(["perl",source/"generate-plerrcodes.pl",source/"errcodes.txt"],stdout=out)
    for kind,title in [("reserved","Reserved"),("unreserved","Unreserved")]:
        run(["perl","-I",source,source/"gen_keywordlist.pl","--varname",title+"PLKeywords",source/f"pl_{kind}_kwlist.h"])
    if includes is None:
        includes = binaries.parents[3]/"include/postgresql/16/server"
        if not (includes/"postgres.h").is_file():
            includes = Path(subprocess.check_output([binaries/"pg_config","--includedir-server"],text=True).strip())
    includes = includes.resolve()
    assert "#define PG_VERSION_NUM 160015" in (includes/"pg_config.h").read_text()
    native_sources = [source/f"pl_{n}.c" for n in ("comp","exec","funcs","handler","scanner")]
    library = cache/"pl_trace.so"
    run(["cc","-shared","-fPIC","-O1","-D_GNU_SOURCE","-I",cache,"-I",source,"-I",includes,
         "-o",library,grammar,*native_sources])
    return library,hashes


def samples(productions):
    result = {label:(body,"00000",True) for label,body in ENTRIES.items()}
    for rule in productions:
        if rule["lhs"] == "unreserved_keyword":
            token = rule["rhs"][0]
            result[token] = ("DECLARE "+token[2:].lower()+" int; BEGIN NULL; END","00000",True)
    positives = {
        "empty":"BEGIN END;",
        "compile options":"#option dump\n#print_strict_params on\n#print_strict_params off\n#variable_conflict error\n#variable_conflict use_variable\n#variable_conflict use_column\nDECLARE BEGIN NULL; END;",
        "aliases":"<<b>> DECLARE x int; prior int; v ALIAS FOR x; w ALIAS FOR prior; z ALIAS FOR b.x; BEGIN NULL; END b;",
        "declarations":'DECLARE x CONSTANT int NOT NULL DEFAULT 1; y text COLLATE "C"; z text COLLATE pg_catalog."C"; c NO SCROLL CURSOR(a int,b int) IS SELECT a,b; d SCROLL CURSOR FOR SELECT 1; BEGIN NULL; END',
        "repeated declare and current diagnostics":"DECLARE DECLARE v bigint:=0; BEGIN GET CURRENT DIAGNOSTICS v:=ROW_COUNT; END",
        "keyword collation":"DECLARE x text COLLATE default; BEGIN NULL; END",
        "case alternatives":"BEGIN CASE WHEN true THEN NULL; WHEN false THEN NULL; ELSE NULL; END CASE; IF true THEN NULL; END IF; END",
        "exception alternatives":"BEGIN NULL; EXCEPTION WHEN division_by_zero OR invalid_parameter_value THEN NULL; WHEN OTHERS THEN NULL; END",
        "slice and labels":"DECLARE x int[]; BEGIN <<prior>> FOREACH x SLICE 1 IN ARRAY ARRAY[1] LOOP CONTINUE prior WHEN false; EXIT prior; END LOOP prior; END",
        "datum label":"DECLARE v int; BEGIN <<v>> LOOP EXIT v; END LOOP v; END",
        "no chain":"BEGIN ROLLBACK AND NO CHAIN; END",
        "nested DO":"BEGIN DO 'BEGIN NULL; END'; END",
        "import":"BEGIN IMPORT FOREIGN SCHEMA origin LIMIT TO (rows) FROM SERVER loopback INTO limited; END",
        "insert":"BEGIN INSERT INTO app VALUES(1); END",
        "merge":"BEGIN MERGE INTO app a USING src s ON a.x=s.x WHEN MATCHED THEN DELETE; END",
        "stacked diagnostics":"DECLARE msg text; state text; BEGIN NULL; EXCEPTION WHEN OTHERS THEN GET STACKED DIAGNOSTICS state=RETURNED_SQLSTATE,msg=MESSAGE_TEXT; END",
    }
    result.update({name:(body,"00000",True) for name,body in positives.items()})
    rejections = {
        "misplaced label":"DECLARE <<junk>> x int; BEGIN NULL; END",
        "unknown diagnostics target":"BEGIN GET DIAGNOSTICS x=ROW_COUNT; END",
        "unknown qualified diagnostics target":"BEGIN GET DIAGNOSTICS x.y=ROW_COUNT; END",
        "unknown qualified FOR target":"BEGIN FOR x.y IN SELECT 1 LOOP NULL; END LOOP; END",
        "unknown cursor":"BEGIN OPEN x; END",
        "unknown qualified cursor":"BEGIN OPEN x.y; END",
        "unknown qualified assignment":"BEGIN unknown.field:=1; END",
        "qualified SQL prefix":"BEGIN unknown.field; END",
    }
    result.update({name:(body,"42601",True) for name,body in rejections.items()})
    result["unknown print_strict_params setting"] = ("#print_strict_params prior\nBEGIN NULL; END","XX000",True)
    # make_execsql_stmt can finish when its embedded SQL check is disabled.
    result["qualified SQL prefix with deferred checking"] = (rejections["qualified SQL prefix"],"00000",False)
    return result


def trace(pg, library, cases):
    path = str(library).replace("'","''")
    sql = [
        f"CREATE FUNCTION pg_temp.pl_compile(text) RETURNS void AS '{path}','sqlean_pl_compile' LANGUAGE C STRICT;",
        f"CREATE FUNCTION pg_temp.pl_marks() RETURNS text AS '{path}','sqlean_pl_marks' LANGUAGE C;",
    ]
    for i,(body,_,checks) in enumerate(cases.values()):
        assert "$pl_trace$" not in body
        sql.extend([
            "SET check_function_bodies="+("on" if checks else "off")+";",
            "SELECT pg_temp.pl_compile($pl_trace$"+body+"$pl_trace$) \\g /dev/null",
            f"SELECT {i}, :'SQLSTATE', pg_temp.pl_marks();",
        ])
    run = subprocess.run([*pg,"-XqAt","-v","VERBOSITY=terse"],input="\n".join(sql)+"\n",text=True,capture_output=True,timeout=100,check=True)
    rows = {}
    for line in run.stdout.splitlines():
        key,state,listing = line.split("|")
        index = int(key)
        name = list(cases)[index]
        assert index == len(rows) and state == cases[name][1], (name,state,run.stderr)
        marks = {int(rule):int(value) for rule,value in (pair.split("=") for pair in listing.split())}
        assert marks and all(value in (1,3) for value in marks.values())
        rows[name] = {"compilerSqlstate":state,"entered":sorted(marks),"completed":sorted(i for i,v in marks.items() if v==3)}
    assert rows.keys() == cases.keys(), run.stderr
    return rows


def stock_validator(pg, binary, cases, traces):
    # CREATE invokes the stock validator. Keeping source and canonical commands
    # in fresh backend sessions also separates the two PL library instances.
    sql = []
    expected = []
    for name,(body,state,checks) in cases.items():
        raw = "DO $pl_trace$"+body+"$pl_trace$"
        spelling = canon(binary,raw)
        assert spelling.startswith("DO LANGUAGE plpgsql '") and spelling.endswith("'"), (name,spelling)
        for label, literal in [("source","$pl_trace$"+body+"$pl_trace$"),
                               ("canonical",spelling.removeprefix("DO LANGUAGE plpgsql "))]:
            sql.extend(["SET check_function_bodies="+("on" if checks else "off")+";",
                        "CREATE OR REPLACE FUNCTION pg_temp.compile_probe() RETURNS void LANGUAGE plpgsql AS "+literal+";",
                        f"SELECT {len(expected)}, :'SQLSTATE';"])
            expected.append((name,label+"StockValidatorSqlstate",state))
            if not checks:
                sql.extend(["SELECT pg_temp.compile_probe() \\g /dev/null",
                            f"SELECT {len(expected)}, :'SQLSTATE';"])
                expected.append((name,label+"DeferredInvocationSqlstate","42601"))
    run = subprocess.run([*pg,"-XqAt","-v","VERBOSITY=terse"],input="\n".join(sql)+"\n",text=True,
                         capture_output=True,check=True,timeout=90)
    observations = run.stdout.splitlines()
    assert len(observations) == len(expected), run.stderr
    for i,(line,(name,label,want)) in enumerate(zip(observations,expected,strict=True)):
        index,state = line.split("|")
        assert (int(index),state) == (i,want), (name,label,want,state,run.stderr)
        traces[name][label] = state


def catalog_fixture(pg):
    procedure = "CREATE PROCEDURE public.p() LANGUAGE plpgsql AS $$BEGIN NULL; END$$"
    native(pg,procedure)
    foreign_bootstrap(pg)
    tables = []
    for name in ("app","src"):
        native(pg,f"CREATE TABLE public.{name}(x integer)")
        tables.append({"name":name,"columns":[{"name":"x","type":"int","nullable":True}]})
    foreign,foreign_tables = foreign_snapshot(pg,"sqlean_test")
    return {"tables":tables, "routineRegistry":{"searchPath":["public"],"definitions":[procedure]},
            "foreignState":foreign,"foreignTableState":foreign_tables}


def check_catalog_contracts(binary, schema, cases, traces):
    counts = Counter()
    for name,(body,compiler_state,checks) in cases.items():
        # The static body judgment checks embedded SQL even when native CREATE
        # defers it. Use the observed first invocation for that case.
        state = compiler_state if checks else traces[name]["sourceDeferredInvocationSqlstate"]
        sql = "DO $pl_trace$"+body+"$pl_trace$"
        pair = {}
        for spelling,command in (("source",sql),("canonical",canon(binary,sql))):
            result = invoke(binary,["--assurance","contract","--schema",str(schema)],command)
            verdict = json.loads(result.stdout)
            expected = "valid" if state == "00000" else "invalid"
            assert verdict["status"] == expected, (name,spelling,verdict)
            if expected == "invalid":
                assert verdict["diagnostic"]["code"] == "postgresql."+state, (name,spelling,verdict)
            pair[spelling] = {"sql":command,"contract":verdict}
            counts[expected] += 1
        traces[name]["catalogContracts"] = pair
    assert counts == {"valid":244,"invalid":20}, counts
    return dict(counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin",type=Path,required=True)
    parser.add_argument("--server-include",type=Path)
    parser.add_argument("--binary",type=Path,default=ROOT/".lake/build/bin/sqlean")
    parser.add_argument("--report-json",type=Path)
    args=parser.parse_args()
    grammar=inventory()
    productions=grammar["productions"]
    cases=samples(productions)
    binary=args.binary.resolve()
    binary_hash=digest(binary)
    with tempfile.TemporaryDirectory() as temp, connection(args) as pg:
        library,inputs=compile_tracer(args.local_bin.resolve(),Path(temp),args.server_include)
        traces=trace(pg,library,cases)
        stock_validator(pg,binary,cases,traces)
        catalog = catalog_fixture(pg)
        schema = Path(temp)/"catalog.json"
        schema.write_text(json.dumps(catalog))
        catalog_counts = check_catalog_contracts(binary,schema,cases,traces)
    source={r["id"] for r in productions if r["lhs"] not in {"$accept","$@1","@2"}}
    entered={n for row in traces.values() for n in row["entered"]}
    completed={n for row in traces.values() for n in row["completed"]}
    assert len(source)==250 and source <= entered, source-entered
    assert source-completed==UNCONDITIONAL_ERRORS,source-completed
    for name,(body,state,checks) in cases.items():
        sql="DO $pl_trace$"+body+"$pl_trace$"
        proc=invoke(binary,["--ast"],sql)
        item=traces[name]
        item.update(body=body,checkFunctionBodies=checks,typedOuter=proc.returncode==0)
        assert proc.returncode == 0 and "SQLean.Advanced.Statement.doBlock" in proc.stdout, (name,proc.stderr)
        contract=invoke(binary,["--assurance","contract"],sql)
        item["staticContract"]=json.loads(contract.stdout)
        if state != "00000" or not checks:
            want = "42601" if not checks else state
            static = item["staticContract"]
            assert (static["status"],static["diagnostic"]["code"]) == ("invalid","postgresql."+want), (name,static,want)
    assert digest(binary)==binary_hash
    print(f"{len(source & entered)}/250 PL source reductions entered. {len(source & completed)} completed at least once. "
          f"Six unconditional error actions entered. {len(traces)} native compilation probes.")
    print("Public typed outer AST outcomes:",dict(Counter(row["typedOuter"] for row in traces.values())))
    print("Catalog-supplied source and canonical static outcomes:",catalog_counts)
    if args.report_json:
        args.report_json.write_text(json.dumps({"postgresCommit":grammar["postgresCommit"],"grammarSha256":digest(SOURCE),
             "binarySha256":binary_hash,"compilerSources":inputs,"bridgeSha256":digest(FIXTURE/"trace_functions.c"),
             "sourceAlternatives":sorted(source),"unconditionalErrorRules":sorted(UNCONDITIONAL_ERRORS),
             "catalogSnapshot":catalog,"catalogContractCounts":catalog_counts,
             "staticInputs":{"staticContract":"Empty application catalog and default caller.",
                 "catalogContracts":"The supplied public.p() procedure, nullable integer x columns in public.app and public.src, and the sqlean_test role's loopback postgres_fdw catalog and import inventory.",
                 "deferredChecking":"Native CREATE with check_function_bodies=off accepts the qualified SQL prefix. The first invocation and the static body check both reject its embedded SQL with 42601."},
             "cases":traces},indent=2)+"\n")


if __name__=="__main__":
    main()
