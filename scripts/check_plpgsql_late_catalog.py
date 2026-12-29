"""First-use dependencies for seven PL declarations with explicit snapshots.

The two rejected declarations have no invocation. The duplicate-extension
case stops at the first CREATE EXTENSION and does not install an operator.
The dynamic call is reviewed at exactly the relation-name argument eifoo.
"""
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_plpgsql_delayed_compilation_cli as delayed
from check_language_routines_cli import PROC_ROW, SNAPSHOT_SQL
from check_plpgsql_source_bodies import SOURCES, language_catalog
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_prepared_materialization_cli import canon
from check_plpgsql_inline_catalog import FIELDS, FORMS, digest
from check_initial_pl_bodies_cli import stock_caller

SETUP = """
CREATE TEMP TABLE probe(i int);
CREATE TYPE myint;
CREATE FUNCTION myintin(cstring) RETURNS myint STRICT IMMUTABLE LANGUAGE internal AS 'int4in';
CREATE FUNCTION myintout(myint) RETURNS cstring STRICT IMMUTABLE LANGUAGE internal AS 'int4out';
CREATE TYPE myint (input = myintin, output = myintout, like = int4);
CREATE CAST (int4 AS myint) WITHOUT FUNCTION;
CREATE CAST (myint AS int4) WITHOUT FUNCTION;
CREATE FUNCTION myinteq(myint, myint) RETURNS bool AS $$
begin
  if $1 is null and $2 is null then
    return true;
  else
    return $1::int = $2::int;
  end if;
end;
$$ LANGUAGE plpgsql IMMUTABLE;
CREATE FUNCTION fipshash(text) RETURNS text STRICT IMMUTABLE PARALLEL SAFE LEAKPROOF
RETURN substr(encode(sha256($1::bytea), 'hex'), 1, 32);
CREATE TABLE wslot(slotname char(20), roomno char(8), slotlink char(20), backlink char(20));
CREATE TYPE record_type AS (x text, y int, z boolean);
CREATE TYPE rngfunc_rescan_t AS (i integer, s bigint);
CREATE TEMPORARY SEQUENCE rngfunc_rescan_seq2;
CREATE TABLE eifoo (i integer, y integer);
CREATE TYPE eitype AS (i integer, y integer);
CREATE SCHEMA regress_seg_schema;
CREATE EXTENSION seg;
"""
SEG = "contrib/seg/sql/security.sql"
EXP = "src/test/regress/sql/expressions.sql"
PL = "src/test/regress/sql/plpgsql.sql"
RANGE = "src/test/regress/sql/rangefuncs.sql"
CASES = {
    (SEG, 11): ("exfun", "SELECT regress_seg_schema.exfun(3)", "42710"),
    (EXP, 165): ("myintne", "SELECT myintne(v,w) FROM (VALUES (1,NULL::myint,NULL::myint),"
        "(2,1::myint,2::myint),(3,1::myint,1::myint),(4,NULL::myint,0::myint)) t(i,v,w) ORDER BY i",
        [[False],[True],[False],[None]]),
    (PL, 2192): ("execute_into_test", "SELECT * FROM execute_into_test('eifoo') AS t(i integer, y integer)", [[1,2]]),
    (PL, 2876): ("ret_query2", "SELECT * FROM ret_query2(-6) ORDER BY y",
        [["e91592205d3881e3ea35d66973bb4898",-8,False],["03b26944890929ff751653acb2f2af79",-6,False]]),
    (PL, 3025): ("forc_bad", None, "42601"),
    (PL, 4752): ("fx", None, "42601"),
    (RANGE, 237): ("rngfunc_mat", "SELECT * FROM rngfunc_mat(1,2) ORDER BY i", [[1,1],[2,2]]),
}
CLOSED = sorted([name for name,_,_ in CASES.values()]+["myinteq","fipshash","nextval"])
FUNCTIONS = """
SELECT json_build_object('oid',p.oid::bigint,'schema',n.nspname,'name',p.proname,
  'args',p.proargtypes::oid[]::bigint[],'result',p.prorettype::bigint,
  'execute',has_function_privilege(current_user,p.oid,'EXECUTE'))
FROM pg_proc p JOIN pg_namespace n ON p.pronamespace=n.oid
WHERE p.proname IN ('myinteq','fipshash') AND p.prokind='f' AND p.provariadic=0 AND NOT p.proretset
  AND p.proargmodes IS NULL AND p.pronargdefaults=0
ORDER BY p.proname COLLATE "C"
"""
SEQUENCES = """
SELECT json_build_object('oid',c.oid::bigint,'schema',n.nspname,'name',c.relname,
  'usage',has_sequence_privilege(current_user,c.oid,'USAGE'))
FROM pg_class c JOIN pg_namespace n ON c.relnamespace=n.oid
WHERE c.relname='rngfunc_rescan_seq2' AND c.relkind='S' AND pg_table_is_visible(c.oid)
"""
INSTALLED = """
SELECT json_build_object('name',e.extname,'owner',pg_get_userbyid(e.extowner),'schema',n.nspname,
  'version',e.extversion,'relocatable',e.extrelocatable,'requires',ARRAY[]::text[],
  'comment',obj_description(e.oid,'pg_extension'),'config',ARRAY[]::text[])
FROM pg_extension e JOIN pg_namespace n ON n.oid=e.extnamespace
WHERE e.extconfig IS NULL AND e.extname IN ('plpgsql','seg')
ORDER BY e.extname COLLATE "C"
"""
REVIEWED = "60f590c2f4f1ec7b2645dca95ea77ab4044d8d820be51a9e1023744efd1f3c1c"
INVENTORY = "36a8529d87a6a669ab0645443ddfd74bc0528250d3f898b97d3413ab3ba1700f"
REGISTERED = "7c4cf0b6a37b02fc0014ede2b5cc6400f136f3d83f08a1cdfc0e8dec38d536e6"


def review(pl):
    chosen = {}
    for row in pl["definitions"]:
        key = (row["source"],row["line"])
        if key not in CASES:
            continue
        require(key not in chosen and row["body"] == "typed", "unexpected PL definition")
        text = (SOURCES/key[0]).read_text()
        a,b = row["startChar"], row["endChar"]
        sql = text[a:b]
        require(0 <= a < b <= len(text) and text.count("\n",0,a)+1 == key[1]
                and sha256(sql.encode()).hexdigest()==row["sqlSha256"], ("changed PL source",key))
        initial = {11:"3F000",2192:"42P01",3025:"42601"}.get(key[1],"42704")
        native = row["nativeDefinition"]
        require(native["stage"] == "create" and all(
                native[form+"Sqlstate"] == initial
                and stock_caller(row["initialBodyContract"][form], compact=True)["status"] == delayed.status(key)
                and row["creationContracts"][form]["status"] == "invalid"
                and row["creationContracts"][form]["diagnostic"]["code"] == "postgresql."+initial
                for form in FORMS), ("wrong initial registration",key))
        chosen[key] = (sql,row["sqlSha256"],native["canonicalSha256"],initial)
    require(chosen.keys()==CASES.keys() and digest([[*k,*chosen[k][1:]] for k in CASES]) == REVIEWED,
            "changed PL call-site population")
    return chosen


def context(conn, descriptors):
    conn.execute(SETUP)
    snap = conn.execute(SNAPSHOT_SQL.format(existing="p.proname = ANY(%s)"), (CLOSED,)).fetchone()[0]
    catalog = language_catalog(json.dumps(snap),CLOSED)
    snap = catalog["languageRoutineState"]
    snap["declarationRelations"] = [r for r, in conn.execute(FIELDS.replace("test_01","eifoo"))]
    catalog["plpgsqlCompositeTypes"] = []
    for ns, name, kind, visible, fields in conn.execute(descriptors):
        catalog["tables" if kind=="r" else "plpgsqlCompositeTypes"].append(
            {"name":name,"schema":ns,"exposeUnqualified":visible,"columns":fields})
    catalog["plpgsqlInvocationBindings"] = {"functions":[r for r, in conn.execute(FUNCTIONS)],
        "sequences":[r for r, in conn.execute(SEQUENCES)],"relationArgument":None}
    catalog["extensionState"] = {"database":"postgres","actor":snap["actor"],"superuser":snap["superuser"],
        "databaseCreate":True,"ownedRoles":[],"schemas":snap["schemas"],"creationSchema":snap["creationSchema"],
        "usableSchemas":snap["schemas"],"searchPath":snap["searchPath"],"closedPackages":[],"packages":[],
        "installed":[r for r, in conn.execute(INSTALLED)],"closedObjects":[],"objects":[]}
    return catalog


def specialize(catalog, line):
    c = deepcopy(catalog)
    if line == 2192:
        c["plpgsqlExpectedRecord"] = [{"name":"i","type":"int"},{"name":"y","type":"int"}]
        c["plpgsqlInvocationBindings"]["relationArgument"] = "eifoo"
    return c


def normalized(catalog):
    c = deepcopy(catalog)
    state = c.pop("languageRoutineState")
    facts = c["plpgsqlInvocationBindings"]
    types = {t["oid"]: t for t in state["types"]}
    identity = lambda oid: types[oid]["schema"]+"."+types[oid]["name"]
    require(len(types)==len(state["types"]) and state["closedTypes"] and state["closedRoutines"]==CLOSED
            and state["searchPath"]==[state["temporarySchema"],"pg_catalog","public"]
            and state["closedLanguages"]==["plpgsql"] and state["checkFunctionBodies"] and state["superuser"]
            and state["actor"]=="sqlean_test" and state["creationSchema"]=="public"
            and any(l["name"]=="plpgsql" and l["validator"]==state["plpgsqlValidator"] and l["trusted"]
                    and l["usage"] for l in state["languages"]), "unexpected call-site catalog")
    require(sorted(state["existing"],key=lambda r:r["name"]) ==
            [{k:p[k] for k in ("name","schema","args")} for p in facts["functions"]] +
            [{"schema":"pg_catalog","name":"nextval","args":[2205]}], "wrong installed functions")
    for p in facts["functions"]:
        require(p.pop("oid")>=16384 and not any(t["name"]==p["name"] for t in types.values()), "wrong function")
        p["args"] = [identity(i) for i in p["args"]]
        p["result"] = identity(p["result"])
    seq, = facts["sequences"]
    require(seq.pop("oid")>=16384 and seq["schema"]==state["temporarySchema"]
            and [seq["schema"],seq["name"]] in state["visibleRelations"], "wrong sequence identity")
    seq["schema"] = "pg_temp"
    rel, = state["declarationRelations"]
    require(identity(rel.pop("rowType")) == "public.eifoo" and ["public","eifoo"] in state["visibleRelations"]
            and not any([ns,"eifoo"] in state["visibleRelations"] for ns in state["searchPath"][:-1]),
            "wrong dynamic relation")
    c["declared"] = rel
    ext = c["extensionState"]
    for field in ("schemas","searchPath","usableSchemas"):
        require(ext.pop(field)==state["searchPath" if field=="searchPath" else "schemas"], "wrong extension namespace")
    return c


def dynamic_site(catalog):
    """Recover the exact positional identifier and both live int4 descriptors."""
    bound = specialize(catalog, 2192)
    declaration, = bound["languageRoutineState"]["declarationRelations"]
    argument = bound["plpgsqlInvocationBindings"]["relationArgument"]
    require(declaration["schema"] == "public" and declaration["name"] == argument,
            "dynamic relation argument does not resolve to the referenced row type")

    def fields(group, name):
        entry, = [r for r in bound[group] if r["name"] == name and r["exposeUnqualified"]]
        require(entry["schema"] == "public" and len(entry["columns"]) == 2 and
                all(c["type"] == "integer" and c["nullable"] for c in entry["columns"]),
                ("wrong dynamic descriptor", name))
        return [[c["name"], 23] for c in entry["columns"]]

    table = fields("tables", argument)
    require(table == declaration["columns"], "mismatched row type and relation")
    caller = bound["plpgsqlExpectedRecord"]
    require([c["name"] for c in caller] == [n for n, _ in table] and
            all(c["type"] == "int" for c in caller), "changed expected record")
    return {"relationArgument": argument, "table": declaration["name"], "outputType": "eitype",
            "tableFields": table, "compositeFields": fields("plpgsqlCompositeTypes", "eitype"),
            "callerTypes": [23 for _ in caller]}


def observe_dynamic(conn, call, table="eifoo"):
    """Capture the inserted row, actual output descriptor and all PL RAISE NOTICE messages."""
    from psycopg import sql as pgsql

    def rows():
        query = pgsql.SQL("SELECT i,y FROM public.{} ORDER BY i,y").format(pgsql.Identifier(table))
        return [list(row) for row in conn.execute(query).fetchall()]

    before = rows()
    notices = []

    def capture(diag):
        notices.append([diag.severity_nonlocalized, diag.message_primary])

    conn.add_notice_handler(capture)
    try:
        cursor = conn.execute(call)
        result = [list(row) for row in cursor.fetchall()]
        output = [[d.name, d.type_code] for d in cursor.description]
    finally:
        conn.remove_notice_handler(capture)
    return result, {"before": before, "after": rows(), "notices": notices, "fields": output}


DYNAMIC_EFFECTS = {"before": [], "after": [[10, 15]], "fields": [["i", 23], ["y", 23]],
                   "notices": [["NOTICE", s] for s in ("10 1", "10 15", "10 15 20")]}


def observe(conn, sql, name, call):
    import psycopg
    with conn.transaction(force_rollback=True):
        if name=="rngfunc_mat":
            conn.execute("SELECT setval('rngfunc_rescan_seq2',1,false)")
        try:
            conn.execute(sql)
        except psycopg.Error as exc:
            return exc.sqlstate,None,None,None
        require(call is not None, ("unexpected successful registration",name))
        ns = "regress_seg_schema" if name=="exfun" else "public"
        (proc,), = conn.execute(PROC_ROW+" WHERE n.nspname=%s AND p.proname=%s",(ns,name)).fetchall()
        effects = None
        try:
            if name == "execute_into_test":
                result, effects = observe_dynamic(conn, call)
            else:
                result = [list(row) for row in conn.execute(call).fetchall()]
            outcome = {"sqlstate":"00000","rows":result}
        except psycopg.Error as exc:
            outcome = {"sqlstate":exc.sqlstate}
        return "00000",proc,outcome,effects


def canonical_proc(state, proc):
    types = {t["oid"]: t["schema"]+"."+t["name"] for t in state["types"]}
    require(proc["language"]==next(l["oid"] for l in state["languages"] if l["name"]=="plpgsql"),
            "unexpected installed language")
    return {**proc, "language":"plpgsql","result":types[proc["result"]],"args":[types[t] for t in proc["args"]]}


def weaken(catalog, line):
    c = deepcopy(catalog)
    facts = c["plpgsqlInvocationBindings"]
    if line in (165,2876):
        facts["functions"].clear()
    elif line == 2192:
        facts["relationArgument"] = None
    elif line == 237:
        facts["sequences"].clear()
    else:
        c["extensionState"]["installed"] = [e for e in c["extensionState"]["installed"] if e["name"] != "seg"]
    return c


def record(key, selected, catalog, forms):
    return {"source":key[0],"line":key[1],"sqlSha256":selected[1],"canonicalSha256":selected[2],
            "initialCreationSqlstate":selected[3],"call":CASES[key][1],"catalogSha256":digest(catalog),"forms":forms}


def verdict(result):
    return [result["status"], result.get("diagnostic",{}).get("code"), result["evidence"]]


def replay(args, pl, descriptors, static):
    import psycopg
    selected = review(pl)
    pairs = {}
    for key,(sql,_,expected,_) in selected.items():
        rendered = canon(args.binary,sql)
        require(sha256(rendered.encode()).hexdigest() == expected, ("changed first-use rendering",key))
        pairs[key] = {"source":sql,"canonical":rendered}
    observations = []
    with TemporaryDirectory() as tmp, connection(args) as pg, psycopg.connect(
            host=pg[pg.index("-h")+1],user=pg[pg.index("-U")+1],dbname="postgres",
            autocommit=True, options="-c statement_timeout=5000") as conn:
        require(conn.execute("SHOW server_version_num").fetchone()[0] == "160015", "wrong PG version")
        path = Path(tmp)/"catalog.json"
        catalog = context(conn,descriptors)
        require(digest(normalized(catalog)) == INVENTORY, "wrong supplied first-use context")
        for key,(name,call,_) in CASES.items():
            current = specialize(catalog,key[1])
            facts = {}
            for form,sql in pairs[key].items():
                path.write_text(json.dumps(current))
                results = static(args.binary,path,sql,pairs[key]["canonical"])
                state,proc,outcome,effects = observe(conn,sql,name,call)
                tiers = {}
                for tier,result,assurance in zip(("contract","checked"),results,("declarative","executable"),strict=True):
                    body = result["bodyAssurance"]
                    require(result["assurance"] == body["assurance"] == assurance and
                            result["stage"] == "plpgsql-creation" and body["stage"] == "plpgsql-body" and
                            result["profile"] == "sqlean-pg16-language-routines-v0.1" and
                            body["profile"] == "sqlean-pg16-routine-body-v0.1" and
                            result.get("outputRoutine") == proc and (proc is not None) == ("outputRoutine" in result),
                            ("inconsistent first-use stage", key, form, result))
                    if key[1] == 2192:
                        require(any("exactly 'eifoo'" in text for text in body.get("externalConditions",[])),
                                "missing dynamic SQL argument condition")
                    tiers[tier] = {"creation":verdict(result),"body":verdict(body)}
                control = None
                if proc is not None:
                    path.write_text(json.dumps(weaken(current,key[1])))
                    other = static(args.binary,path,sql,pairs[key]["canonical"])
                    require(all(r.get("outputRoutine") == proc for r in other), ("changed control registration",key))
                    control = [r["bodyAssurance"]["status"] for r in other]
                facts[form] = {"tiers":tiers,"nativeCreationSqlstate":state,"pgProc":proc,"firstUse":outcome,
                               "control":control}
                if effects is not None:
                    facts[form]["nativeEffects"] = effects
            observations.append(record(key,selected[key],current,facts))
    return {"catalog":catalog,"observations":observations,"setupSha256":digest(SETUP)}


def validate(pl, raw, expected_tiers):
    selected = review(pl)
    catalog = raw["catalog"]
    require(digest(normalized(catalog)) == INVENTORY and raw["setupSha256"] == digest(SETUP),
            "wrong supplied first-use inventory or fixture")
    procedures, initial, creation, bodies, first, blocked = [], Counter(), Counter(), Counter(), Counter(), Counter()
    for key,row in zip(CASES,raw["observations"],strict=True):
        current = specialize(catalog,key[1])
        forms = row["forms"]
        require(set(forms)==set(FORMS) and row == record(key,selected[key],current,forms), ("wrong PL identity",key))
        initial[row["initialCreationSqlstate"]] += 1
        _,call,expected = CASES[key]
        tiers = expected_tiers(expected)
        code = "00000"
        if call is None:
            code = expected
            blocked[code] += 1
            outcome = control = None
            reason = "plpgsql_cursor_binding" if key[1]==3025 else "plpgsql_diagnostic_target"
            for pair in tiers.values():
                pair["creation"] = pair["body"]
                pair["body"] = ["unsupported",reason,"none"]
        else:
            outcome = {"sqlstate":expected} if isinstance(expected,str) else {"sqlstate":"00000","rows":expected}
            control = ["unsupported","unsupported"]
            bodies[tiers["contract"]["body"][0]] += 1
            first[outcome["sqlstate"]] += 1
        creation[tiers["contract"]["creation"][0]] += 1
        for form in FORMS:
            facts = forms[form]
            proc = facts["pgProc"]
            require((proc is None) == (call is None) and digest(facts) == digest(
                {"tiers":tiers, "nativeCreationSqlstate":code,"pgProc":proc,"firstUse":outcome,"control":control,
                 **({"nativeEffects": DYNAMIC_EFFECTS} if key == (PL,2192) else {})}),
                ("wrong supplied call-site observation", key, form, facts))
            if proc is not None:
                procedures.append(canonical_proc(catalog["languageRoutineState"],proc))
    require(digest(procedures) == REGISTERED, "wrong installed call-site routines")
    return {"occurrences":len(selected),"forms":len(selected)*2,"initialRejections":dict(initial),
            "nativeCreations":len(procedures)//2,"creationContracts":dict(creation),"bodyContracts":dict(bodies),
            "blockedByCompiler":dict(blocked),"firstUseSqlstates":dict(first),"observationsSha256":digest(raw)}
