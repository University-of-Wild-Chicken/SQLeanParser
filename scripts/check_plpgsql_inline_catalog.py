"""Compilation and execution of the seven initially blocked PostgreSQL DO bodies.

Run on a temporary backend with the declared catalog facts. The instrumented
compiler runs in a separate session to keep SPI execution independent.
"""
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES
from check_initial_pl_inline_cli import REVIEWED, check_replay
from check_language_routines_cli import SNAPSHOT_SQL
from check_plpgsql_reductions_cli import compile_tracer
from check_plpgsql_source_bodies import SOURCES, language_catalog
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require, strict_json
from check_prepared_materialization_cli import canon

SETUP = """
CREATE TABLE test_01(a int,b int,c int);
ALTER TABLE test_01 DROP COLUMN a;
INSERT INTO test_01 VALUES(10,20);
CREATE FUNCTION plpgsql_domain_check(val int) RETURNS boolean AS $$
BEGIN RETURN val > 0; END $$ LANGUAGE plpgsql IMMUTABLE;
CREATE DOMAIN plpgsql_domain AS integer CHECK(plpgsql_domain_check(value));
CREATE FUNCTION plpgsql_arr_domain_check(val int[]) RETURNS boolean AS $$
BEGIN RETURN val[1] > 0; END $$ LANGUAGE plpgsql IMMUTABLE;
CREATE DOMAIN plpgsql_arr_domain AS int[] CHECK(plpgsql_arr_domain_check(value));
CREATE EXTENSION hstore;
"""
SESSION = """
CREATE TEMP TABLE catalog_probe (i int);
SET plpgsql.extra_errors='strict_multi_assignment';
"""
PREDICATES = """
 SELECT json_build_object('domainOid', c.contypid::bigint, 'functionOid', p.oid::bigint,
        'name', p.proname, 'argName', p.proargnames[1], 'argType', p.proargtypes[0]::bigint, 'body', p.prosrc)
 FROM pg_constraint c JOIN pg_depend d ON d.classid='pg_constraint'::regclass AND d.objid=c.oid
      AND d.refclassid='pg_proc'::regclass
 JOIN pg_proc p ON p.oid=d.refobjid JOIN pg_language l ON p.prolang=l.oid
 WHERE c.contype='c' AND c.convalidated AND c.contypid<>0 AND l.lanname='plpgsql' AND p.prokind='f'
   AND p.provolatile='i' AND p.prorettype=16 AND p.pronargs=1 AND p.proconfig IS NULL AND NOT p.proretset
 ORDER BY p.proname COLLATE "C"
"""
HANDLERS = """
 SELECT json_build_object('typeOid',t.oid::bigint,'handlerOid',p.oid::bigint,'handler',p.proname,
       'extensionName',e.extname,'extensionVersion',e.extversion)
 FROM pg_type t JOIN pg_proc p ON t.typsubscript=p.oid
 JOIN pg_depend d ON d.classid='pg_type'::regclass AND d.objid=t.oid AND d.deptype='e'
 JOIN pg_depend f ON f.classid='pg_proc'::regclass AND f.objid=p.oid AND f.deptype='e'
 JOIN pg_extension e ON d.refobjid=e.oid AND f.refobjid=e.oid
 WHERE t.typname='hstore' AND e.extname='hstore'
"""
FIELDS = """
 SELECT json_build_object('schema',n.nspname,'name',c.relname,'rowType',c.reltype::bigint,
        'columns',json_agg(json_build_array(a.attname,a.atttypid::bigint) ORDER BY a.attnum))
 FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace JOIN pg_attribute a ON a.attrelid=c.oid
 WHERE n.nspname='public' AND c.relname='test_01' AND c.relkind='r' AND a.attnum>0 AND NOT a.attisdropped
 GROUP BY c.oid,c.relname,n.nspname,c.reltype
"""
RESULTS = {387: "00000", 2686: "42804", 2696: "42804", 4350: "00000", 4357: "23514", 4372: "00000", 4380: "23514"}
FORMS = ("source", "canonical")


def digest(obj):
    return sha256(json.dumps(obj, separators=(",", ":"), sort_keys=True).encode()).hexdigest()


def review(pl):
    require(check_replay(pl["definitions"]) == 7, "wrong initial inline population")
    selected = {}
    for row in pl["definitions"]:
        if row["sqlSha256"] not in REVIEWED:
            continue
        line = row["line"]
        expected = "contrib/hstore/sql/hstore.sql" if line == 387 else "src/test/regress/sql/plpgsql.sql"
        require(row["source"] == expected and line not in selected and line in RESULTS, "unreviewed DO occurrence")
        text = (SOURCES / expected).read_text()
        a, b = row["startChar"], row["endChar"]
        sql = text[a:b]
        require(0 <= a < b <= len(text) and text.count("\n",0,a)+1 == line and
                sha256(sql.encode()).hexdigest() == row["sqlSha256"], "changed DO source")
        selected[line] = (sql,row)
    require(selected.keys() == RESULTS.keys(), "missing DO occurrence")
    return selected


def context(conn, scalars, descriptors):
    conn.execute(SESSION)
    snap = conn.execute(SNAPSHOT_SQL.format(existing="false")).fetchone()[0]
    catalog = language_catalog(json.dumps(snap), [])
    catalog["languageRoutineState"]["declarationRelations"] = [r for r, in conn.execute(FIELDS)]
    catalog["plpgsqlScalarTypes"] = [r for r, in conn.execute(scalars)]
    catalog["plpgsqlStrictMultiAssignment"] = conn.execute(
        "SHOW plpgsql.extra_errors").fetchone()[0] == "strict_multi_assignment"
    catalog["plpgsqlInlineFacts"] = {"predicates": [r for r, in conn.execute(PREDICATES)],
                                      "handlers": [r for r, in conn.execute(HANDLERS)]}
    for ns, name, kind, visible, fields in conn.execute(descriptors):
        if kind == "r":
            catalog["tables"].append({"name": name, "schema": ns, "exposeUnqualified": visible, "columns": fields})
    return catalog


def normalized(catalog):
    data = deepcopy(catalog)
    state = data.pop("languageRoutineState")
    types = {t["oid"]: t for t in state["types"]}
    lookup = lambda oid: [types[oid]["schema"],types[oid]["name"]]
    require(state["closedTypes"] and len(types)==len(state["types"]) and
            state["searchPath"] == [state["temporarySchema"],"pg_catalog","public"] and
            state["actor"] == "sqlean_test" and state["closedLanguages"] == ["plpgsql"]
            and state["checkFunctionBodies"] and any(l["name"]=="plpgsql" and l["trusted"]
                and l["usage"] and l["validator"]==state["plpgsqlValidator"] for l in state["languages"]),
            "invalid DO language environment")
    relation, = state["declarationRelations"]
    require([relation["schema"],relation["name"]] == lookup(relation["rowType"])
            and types[relation["rowType"]]["composite"]
            and ["public","test_01"] in state["visibleRelations"]
            and not any([ns,"test_01"] in state["visibleRelations"] for ns in state["searchPath"][:-1]),
            "invalid live record binding")
    data["fields"] = relation["columns"]
    for b in data["plpgsqlScalarTypes"]:
        oid = b.pop("oid")
        require(lookup(oid) == [b["schema"],b["name"]] and not types[oid]["composite"]
                and types[oid]["ordinary"] and not any(t["name"] == b["name"] and t["schema"] in state["searchPath"][:-1]
                                                    for t in types.values()), "invalid DO type binding")
    facts = data["plpgsqlInlineFacts"]
    for p in facts["predicates"]:
        require(p.pop("functionOid") >= 16384, "invalid predicate routine identity")
        p["domainOid"] = lookup(p["domainOid"])
    for h in facts["handlers"]:
        require(h.pop("handlerOid") >= 16384, "invalid subscript handler identity")
        h["typeOid"] = lookup(h["typeOid"])
    return data


INVENTORY = "f2ae4a20af7c904ce622e6cf574fce06e54927649caa11a85f96b2ec40817b23"


def static(binary, sql, path, expected, body_sha):
    def run(*args):
        p = subprocess.run([binary, *args, "--schema", path], input=sql, text=True,
                           capture_output=True, timeout=45)
        doc = strict_json(p.stdout)
        exit_code = 0 if args[0] == "--postgres-typed" else EXIT_CODES[doc["status"]]
        require(not p.stderr and p.returncode == exit_code, ("bad inline command output", p.stderr))
        return doc
    doc = run("--postgres-typed")
    item, = doc["statements"]
    claim = item["static"]
    compiled = claim.pop("inlineCompilation")
    require(doc["status"] == "typed" and doc["contextMode"] == "shared-snapshot"
            and "doBlock" in item["ast"] and item["canonical"] == expected + ";"
            and compiled["status"] == "valid" and compiled["stage"] == "plpgsql-inline-compilation"
            and sha256(compiled["source"].encode()).hexdigest() == body_sha
            and claim == run("--assurance", "contract"), ("DO compilation or contract drift", sql, claim, compiled))
    checked = run("--assurance", "checked")
    for answer, assurance in ((claim, "declarative"), (checked, "executable")):
        require(answer["assurance"] == assurance and answer["profile"] == "sqlean-pg16-plpgsql-block-v0.1",
                ("wrong DO assurance", sql, answer))
    return [[reply["status"],reply.get("diagnostic",{}).get("code"),reply["evidence"]] for reply in (claim,checked)]


def weaken(catalog, line):
    test = deepcopy(catalog)
    if line == 387:
        test["plpgsqlInlineFacts"]["handlers"].clear()
    elif line in (2686,2696):
        test["plpgsqlStrictMultiAssignment"] = False
    else:
        for predicate in test["plpgsqlInlineFacts"]["predicates"]:
            predicate["body"] = "BEGIN RETURN true; END"
    return test


def evidence(row, forms):
    return {"source":row["source"], "line":row["line"], "sqlSha256":row["sqlSha256"],
            "canonicalSha256":REVIEWED[row["sqlSha256"]], "initialCompilation":"42704", "forms":forms}


def replay(args, pl, scalars, descriptors):
    import psycopg
    selected = review(pl)
    pairs = {}
    for line,(sql,row) in selected.items():
        rendered = canon(args.binary, sql)
        require(sha256(rendered.encode()).hexdigest() == REVIEWED[row["sqlSha256"]], "changed DO rendering")
        pairs[line] = {"source":sql, "canonical":rendered}
    observations = []
    with TemporaryDirectory() as tmp, connection(args) as pg:
        library, hashes = compile_tracer(args.local_bin.resolve(), Path(tmp))
        require(hashes == pl["nativeDefinitionReplay"]["compilerSources"], "changed inline compiler")
        lib = str(library).replace("'","''")
        path = Path(tmp)/"schema.json"
        settings = dict(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres",
                        autocommit=True, options="-c statement_timeout=5000")
        with psycopg.connect(**settings) as conn, psycopg.connect(**settings) as compiler:
            require(conn.execute("SHOW server_version_num").fetchone()[0] == "160015", "wrong PostgreSQL version")
            conn.execute(SETUP)
            catalog = context(conn, scalars, descriptors)
            require(digest(normalized(catalog)) == INVENTORY, "unexpected DO fixtures")
            compiler.execute(f"""
             CREATE FUNCTION pg_temp.do_source(text) RETURNS text AS '{lib}','sqlean_pl_do_source' LANGUAGE C STRICT;
             CREATE FUNCTION pg_temp.compile_inline(text) RETURNS void AS '{lib}','sqlean_pl_compile' LANGUAGE C STRICT;
             SET plpgsql.extra_errors='strict_multi_assignment';""")
            for line in RESULTS:
                row = selected[line][1]
                facts = {}
                for form,sql in pairs[line].items():
                    with compiler.transaction(force_rollback=True):
                        (stored,), = compiler.execute("SELECT pg_temp.do_source(%s)",(sql,)).fetchall()
                        compiler.execute("SELECT pg_temp.compile_inline(%s)",(stored,))
                    body_sha = sha256(stored.encode()).hexdigest()
                    path.write_text(json.dumps(catalog))
                    tiers = static(args.binary,sql,path,pairs[line]["canonical"],body_sha)
                    path.write_text(json.dumps(weaken(catalog,line)))
                    control = static(args.binary,sql,path,pairs[line]["canonical"],body_sha)
                    try:
                        with conn.transaction(force_rollback=True):
                            conn.execute(sql)
                        state = "00000"
                    except psycopg.Error as exc:
                        state = exc.sqlstate
                    facts[form] = {"bodySha256":body_sha, "nativeCompilation":"00000", "nativeExecution":state,
                                   "tiers":tiers, "control":[t[0] for t in control]}
                observations.append(evidence(row,facts))
    return {"catalog":catalog, "observations":observations, "setupSha256":digest([SETUP,SESSION])}


def validate(pl, raw):
    selected = review(pl)
    catalog = raw["catalog"]
    require(digest(normalized(catalog)) == INVENTORY and raw["setupSha256"] == digest([SETUP,SESSION]),
            "wrong DO context")
    for (line,state), entry in zip(RESULTS.items(), raw["observations"], strict=True):
        row = selected[line][1]
        tiers = ([["valid",None,"declarative-derivation"],["checked",None,"checker-acceptance"]]
                 if state == "00000" else [["invalid","postgresql."+state,"none"],["rejected","postgresql."+state,"none"]])
        forms = {form: {"bodySha256":row["nativeDefinition"][form+"BodySha256"],
                        "nativeCompilation":"00000", "nativeExecution":state,
                        "tiers":tiers, "control":["unsupported","unsupported"]} for form in FORMS}
        require(entry == evidence(row,forms), ("changed DO execution or assurance", line))
    counts = Counter(RESULTS.values())
    return {"occurrences":len(selected), "forms":len(selected)*2, "initialRejections":{"42704":len(selected)},
            "nativeCompilations":len(selected), "bodyContracts":{"valid":counts["00000"],"invalid":len(selected)-counts["00000"]},
            "executionSqlstates":dict(counts), "observationsSha256":digest(raw)}
