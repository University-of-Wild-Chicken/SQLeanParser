"""First-use controls for the pinned PG16 extension DO blocks.

The caller verifies the source hashes, stable rendering and both ASTs.
Only fixed read-only catalog queries are submitted here. Upgrade scripts,
DO, UPDATE, external code and CREATE EXTENSION are never sent to PostgreSQL.
"""
import re
from check_initial_routine_options_cli import assurance
from check_postgresql_grammar_cli import require


STRICT = {
    6: ("pg_proc", "public.min(public.citext)", "42704"),
    7: ("pg_aggregate", "public.min(public.citext)", "42704"),
    25: ("pg_depend", "public.g_cube_compress(pg_catalog.internal)", "42883"),
    44: ("pg_proc", "public.int_array_aggregate(int4)", "42883"),
    55: ("pg_depend", "public.gseg_compress(internal)", "42883"),
}
SOFT = {3:(46,0), 24:(2,0), 43:(5,1), 45:(5,1), 47:(4,2), 53:(3,1), 54:(1,0)}


def verify_entry(binary, tmp, i, sql, info):
    entry = info["extensionEntry"]
    require(info["stage"] == "plpgsql-body" and entry["priorDiagnostic"]["code"] == "plpgsql_local_type"
            and len(info["externalConditions"]) >= 2, (i,info))
    if i in STRICT:
        table, key, code = STRICT[i]
        require(entry["rule"] == "strict-regprocedure" and entry["table"] == table
                and entry["signature"] == key and entry["evaluation"] == "evaluate-selector", (i,entry))
        if table == "pg_depend":
            require("scalar subquery" in info["externalConditions"][-1], (i,info))
    elif i == 42:
        code = "42704"
        require(entry["rule"] == "not-found-signature" and entry["extension"] == "hstore"
                and entry["evaluation"] == "evaluate-branch" and entry["found"] is False
                and entry["missingType"] == "hstore" and entry["routine"] == "hstore_to_json"
                and entry["loaderReached"] is False, (i,entry))
    else:
        code = None
        require(i in SOFT and entry["rule"] == "soft-regprocedure"
                and (len(entry["batch"]),len(entry["later"])) == SOFT[i]
                and entry["evaluation"] == "filter-before-projection"
                and "LATERAL" in info["externalConditions"][-1] and entry["matchedRows"] == 0
                and entry["searchPathRestored"] is True and entry["unavailableProjections"], (i,entry))
    for tier in ("contract","checked"):
        doc = assurance(binary,sql,tier)
        require(doc["extensionEntry"] == entry and doc["independentBody"] == info["independentBody"]
                and doc["externalConditions"] == info["externalConditions"], (i,tier,doc))
        if tier == "contract":
            require({k:v for k,v in info.items() if k!="inlineCompilation"} == doc, (i,tier,doc))
        if code:
            require(doc["status"] == ("invalid" if tier=="contract" else "rejected")
                    and doc["diagnostic"]["code"] == "postgresql." + code, (i,tier,doc))
        else:
            require(doc["status"] == ("valid" if tier=="contract" else "checked")
                    and doc["outputColumns"] == [], (i,tier,doc))
    path = tmp/"explicit.json"
    path.write_text('{"tables":[]}')
    explicit = assurance(binary,sql,"contract",path)
    require(explicit["extensionEntry"] == entry and explicit["status"] == info["status"]
            and explicit["externalConditions"] == info["externalConditions"]
            and explicit["priorDiagnostic"]["code"] == "plpgsql_local_type", (i,explicit))
    path.write_text('{"tables":[],"rawModeVariables":["custom"]}')
    explicit = assurance(binary,sql,"contract",path)
    require(explicit["status"]=="unsupported" and "extensionEntry" not in explicit, (i,explicit))


def negative_controls(binary, pairs):
    # A different clause, namespace, condition, selector grammar or suffix
    # must not reuse a proof with unverified assumptions.
    for i,old,new in [
        (6,"'.citext)'","'.citext??)'"),
        (7,"WHERE aggfnoid","WHERE oid"),
        (25,"AND deptype = 'i'", "AND deptype = 'e'"),
        (42,"IF NOT FOUND", "IF FOUND"),
        (42,"x.extname = 'hstore'", "x.extname = 'plpgsql'"),
        (42,"hstore_to_json(hstore)","hstore_to_json(text)"),
        (42,"MODULE_PATHNAME","$libdir/another_module"),
        (54,"{internal,SCH.seg,int2,oid,internal}", "{internal,SCH.seg,,oid,internal}"),
        (54,"WHERE oid =", "WHERE oid <>"),
        (54,"'search_path', old_path", "'search_path', my_schema"),
        (43,"ghstore_union(internal,internal)", "ghstore_union(?,internal)"),
        (47,"PERFORM pg_catalog.set_config('search_path', old_path", "PERFORM 1; PERFORM pg_catalog.set_config('search_path', old_path"),
    ]:
        source = pairs[i][0]
        require(old in source,(i,old))
        doc = assurance(binary,source.replace(old,new,1),"contract")
        require(doc["status"]=="unsupported" and "extensionEntry" not in doc,(i,old,doc))


def read(conn, sql, params=(), expected=None, local=True):
    import psycopg
    try:
        with conn.transaction(force_rollback=True):
            conn.execute("SET TRANSACTION READ ONLY")
            if local:
                conn.execute("SET LOCAL search_path = pg_catalog, pg_temp")
            rows = conn.execute(sql,params).fetchall()
    except psycopg.Error as exc:
        require(expected and expected == exc.sqlstate, (expected,exc.sqlstate,str(exc),sql))
        return None
    require(expected is None,(expected,rows,sql))
    return rows


def project(conn, key, assigned):
    params = key.partition("(")[2][:-1].split(",")
    oids = read(conn,"""SELECT to_regtype(n)::oid FROM unnest(%s::text[]) WITH ORDINALITY u(n,i)
                         ORDER BY i""",(params+assigned,))
    ids = [v for v, in oids]
    return dict(signature=key, argumentOids=ids[:len(params)],
                projection=assigned, projectionOids=ids[len(params):])


def strict_probe(conn, i, entry):
    table, key, code = STRICT[i]
    require(project(conn,key,[])["argumentOids"]==entry["argumentOids"], (i,entry))
    read(conn,"SELECT %s::regprocedure",(key,),code)
    require(read(conn,"SELECT to_regprocedure(%s)",(key,))==[(None,)], (i,key))
    if table == "pg_depend":
        read(conn,"""SELECT 'a' FROM pg_depend
            WHERE classid='pg_catalog.pg_amproc'::regclass AND objid=(
              SELECT objid FROM pg_depend WHERE classid='pg_catalog.pg_amproc'::regclass
                AND refclassid='pg_catalog.pg_proc'::regclass AND refobjid=(%s||%s)::regprocedure)
            AND refclassid='pg_catalog.pg_opclass'::regclass AND deptype='i'""",("public",key[6:]),code)
    elif table == "pg_aggregate":
        read(conn,"""SELECT (%s||'.citext_smaller')::regproc FROM pg_aggregate
            WHERE aggfnoid=(%s||'.min('||%s||'.citext)')::regprocedure""",("public",)*3,code)
    elif i == 6:
        read(conn,"SELECT 's' FROM pg_proc WHERE oid=(%s||'.min('||%s||'.citext)')::regprocedure",
             ("public",)*2,code)
    else:
        read(conn,"SELECT 's' FROM pg_proc WHERE oid=(%s||'.int_array_aggregate(int4)')::regprocedure",
             ("public",),code)


def soft_probe(conn, i, source, entry):
    raw = re.findall(r"\('([^']+)',\s*'(\{[^}]*\})'\)",source)
    later = re.findall(r"prorettype = \(my_schema \|\| '([^']+)'\)::pg_catalog.regtype\s+"
                       r"WHERE oid = pg_catalog.to_regprocedure\(\(?my_schema \|\| '([^']+)'",source)
    require((len(raw),len(later)) == SOFT[i], (i,raw,later))
    batch = [project(conn,"public."+sig.replace("SCH","public"),types[1:-1].replace("SCH","public").split(","))
             for sig,types in raw]
    tail = [project(conn,"public"+sig,["public"+typ]) for typ,sig in later]
    missed = list(dict.fromkeys(typ for x in batch+tail
                    for typ,oid in zip(x["projection"],x["projectionOids"],strict=True) if oid is None))
    require(entry["batch"]==batch and entry["later"]==tail and entry["unavailableProjections"]==missed,
            (i,batch,tail,entry))
    for name in missed:
        read(conn,"SELECT %s::regtype",(name,),"42704")
    names = [None] + [x["signature"] for x in batch+tail]
    require(read(conn,"SELECT to_regprocedure(n) FROM unnest(%s::text[]) u(n)",(names,)) ==
            [(None,)]*len(names), (i,names))
    # Keep a typed NULL sentinel. Only the count of bound pairs varies
    # in the SQL text. All source-derived strings are data parameters.
    slots = ",".join(["(%s,%s)"]*len(raw))
    query = """SELECT array_to_string(newtypes::oid[], ' ')::oidvector,array_length(newtypes,1)::smallint
        FROM pg_proc,(VALUES (NULL::text,NULL::text[]),""" + slots + """) AS update_data(oldproc,newtypestext),
        LATERAL (SELECT array_agg(replace(typ,'SCH',%s)::regtype) AS newtypes FROM unnest(newtypestext) typ) ls
        WHERE oid=to_regprocedure(%s || '.' || replace(oldproc,'SCH',%s))"""
    args = tuple(x for pair in raw for x in pair)+("public",)*3
    require(read(conn,query,args) == [], (i,"nonempty lateral join"))
    for typ,sig in later:
        require(read(conn,"SELECT (%s||%s)::regtype FROM pg_proc WHERE oid=to_regprocedure(%s||%s)",
                     ("public",typ,"public",sig)) == [], (i,"nonempty return selector"))


def projection_types(conn):
    require(read(conn,"""SELECT attname,atttypid FROM pg_attribute
            WHERE attrelid='pg_proc'::regclass AND attname IN ('oid','proargtypes','pronargs','prorettype')
            ORDER BY 1""") == [('oid',26),('proargtypes',30),('pronargs',21),('prorettype',26)],
            "wrong pg_proc target types")
    require(read(conn,"""SELECT castsource,casttarget,castcontext::text,castmethod::text FROM pg_cast
            WHERE (castsource,casttarget) IN ((23,21),(2202,26),(2206,26)) ORDER BY 1,2""")
            == [(23,21,'a','f'),(2202,26,'i','b'),(2206,26,'i','b')], "wrong assignment/oid casts")
    # Demand the whole projection on a benign nonempty synthetic input.
    # This checks concrete array polymorphism and target types even though
    # every join on the absent source functions returns no rows.
    require(read(conn,"""SELECT pg_typeof(newtypes)::oid,pg_typeof(newtypes::oid[])::oid,
              pg_typeof(array_to_string(newtypes::oid[], ' ')::oidvector)::oid,
              pg_typeof(array_length(newtypes,1))::oid,
              array_to_string(newtypes::oid[], ' ')::oidvector::text,array_length(newtypes,1)::int2,
              pg_typeof(to_regprocedure('public.' || replace(oldproc,'SCH','public')))::oid
            FROM (VALUES ('probe(int4,text)'::text, ARRAY['int4','text'])) AS data(oldproc,newtypestext),
              LATERAL (SELECT array_agg(replace(typ,'SCH','public')::regtype ORDER BY n) AS newtypes
                       FROM unnest(newtypestext) WITH ORDINALITY u(typ,n)) ls""")
            == [(2211,1028,30,23,'23 25',2,2202)], "wrong projection types")


def probe_entries(conn, pairs, items):
    projection_types(conn)
    require(read(conn,"""SELECT current_schema(),quote_ident(current_schema()),
                NOT EXISTS (SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace),
                NOT EXISTS (SELECT FROM pg_type WHERE typnamespace='public'::regnamespace),
                EXISTS (SELECT FROM pg_proc), EXISTS (SELECT FROM pg_aggregate),
                NOT EXISTS (SELECT FROM pg_depend WHERE classid='pg_amproc'::regclass
                  AND refclassid='pg_proc'::regclass),
                NOT EXISTS (SELECT FROM pg_depend WHERE classid='pg_amproc'::regclass
                  AND refclassid='pg_opclass'::regclass AND deptype='i')""",local=False)
            == [("public","public",True,True,True,True,True,True)], "wrong standalone catalog snapshot")
    for i in [*STRICT,*SOFT,42]:
        for item in items[i]:
            entry = item["static"]["extensionEntry"]
            if i in STRICT:
                strict_probe(conn,i,entry)
            elif i in SOFT:
                soft_probe(conn,i,pairs[i][0],entry)
            else:
                require(read(conn,"""SELECT 1 FROM pg_proc p JOIN pg_depend d
                    ON p.proname='hstore_to_json_loose' AND d.classid='pg_proc'::regclass
                      AND d.objid=p.oid AND d.refclassid='pg_extension'::regclass
                    JOIN pg_extension x ON d.refobjid=x.oid AND x.extname='hstore'""") == [], (i,entry))
                # Parameter lookup after the search path is restored.
                read(conn,"SELECT NULL::hstore",expected="42704",local=False)
