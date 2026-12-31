#!/usr/bin/env python3
"""PostgreSQL 16.15 shipped SQL and PL/pgSQL extension definitions, without extension installation."""
import argparse
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_extension_entry_cli import negative_controls, probe_entries, verify_entry
from check_initial_routine_options_cli import assurance, fingerprint, typed
from check_plpgsql_source_bodies import is_plpgsql
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_sql_source_bodies import is_sql_routine
from extract_statement_corpus import statement_spans


# Only these pinned install/upgrade scripts, never a directory glob on
# user content. No extension script or anonymous block is executed.
SOURCES = {
    'adminpack--1.0.sql': 'cd4ab224700cfeed7ce07f8250b42b45575bd961374618b38e4f943fc749a26c',
    'adminpack--1.1--2.0.sql': '79b1cfc03528bc75d8f6240a8f7cd8e0c58009b0cf8f49a020e3ce93a1017d25',
    'btree_gist--1.1--1.2.sql': '2d3caf344f62e7367e7b9227e42196fcabbf3a666b5a2216e44854675f643033',
    'citext--1.0--1.1.sql': '8e522f09d70ccaa6794ba3aa9e0eb19e4c4235b6772605506e619f5b77ba23c4',
    'citext--1.1--1.2.sql': '9f9fe637eab0a2af2a3b6c1595d73fe8a24c8f23668c9ac43190f050055400cf',
    'citext--1.2--1.3.sql': '7d28362af43aa2cbfe46785afeafea351dc47c75257876aa07e466f7e1c4901f',
    'citext--1.3--1.4.sql': '7289ff58c1cb20ca73b4c5a0e1c55808661b07d196f28a0b9a1c1dd7679a736e',
    'citext--1.4.sql': 'ca0e42530cef4281e9ee788739c6774cf4d5e1ce8eeb1a84964150a9659d3e0b',
    'cube--1.1--1.2.sql': '5815a7165eaec913b651bc1aabbecddb0a85a0c5eb67b995d86f185ac07dd8fa',
    'cube--1.3--1.4.sql': '1ece52185fcbeaf78b43984c9923d1949ddca64d30350a5b96e3d42fe5e1ee72',
    'earthdistance--1.1--1.2.sql': 'a7bc619b81e8204ddec34fd9109b34a50e6c93c4725fb281b437e5164a701781',
    'earthdistance--1.1.sql': 'ebd715f3f22ec5287c4d5c42b4301fb82fbc9d2f5037656b1943cc542444ea15',
    'hstore--1.1--1.2.sql': '8e166794ad480bd9141f5627b838d9c9076a76f63237c9058b836c36f0600df7',
    'hstore--1.3--1.4.sql': '7e8df8d33964ce7ab39d32be90e94b64f9776588fe43b53e70077a3e58ec95f9',
    'intagg--1.0--1.1.sql': '7d1dc1395321cf717ccb84383f95bf5f34f9691a303ee16c5a32bb2387d60e57',
    'intarray--1.1--1.2.sql': '999a398ea4c6c568c9c539223fd6fa22582e5cfbce48efeaff73cb88157c7737',
    'lo--1.1.sql': 'd045cbbb5385d15052b9dacd213d896d994ba51af55695e1685681b2f7637d5e',
    'ltree--1.0--1.1.sql': '069cf8d289005a3ce19bbd4f7c0b7aa84fccac2763392a1c7ebe1fcfe641a25f',
    'pageinspect--1.3--1.4.sql': '77ea8f779d43ca5fbf04b81170e9971459c9667f0d3e340b5d1ae2c055d35f41',
    'pageinspect--1.5.sql': 'c8ae5e8b5b2a4ddd91606768bb97a15b20d9801bf221dc5f5a6b9d04f8728582',
    'pg_freespacemap--1.1.sql': 'af0b659e01f3d1c49cdae9857be584e7ee0358b80c917eb810e8a808b5a3d087',
    'pg_trgm--1.2--1.3.sql': '29caec4ef2830920c74c2594c11e0255c3a17102c59d244d9aacb3b1add541ea',
    'seg--1.0--1.1.sql': '7375ad8d52499dde1fa5a574ce106c926068ce97d5282bbcfa7fb067259912cb',
    'seg--1.2--1.3.sql': '59e7d2875e78467c18349da9b0648e213be07654c0c52c0ef4cf89e719acc78f',
    'xml2--1.1.sql': '287954e902826960e9dec8f7e86bc0e39ca1e257fe25c0641f9f9fd5a4594e0d',
}
PAIRS = "1d46cecf7f736d4843d3a37915ec99c26b4120676dced63bfa6e4acb7552d7db"
REFS = {
    0:"pg_file_rename", 2:"pg_file_rename",
    27:"earth", 28:"earth", 35:"earth", 36:"earth",
    48:"heap_page_items", 49:"heap_page_item_attrs", 50:"heap_page_items", 51:"heap_page_item_attrs",
    52:"pg_freespace", 56:"xpath_list", 57:"xpath_nodeset", 58:"xpath_nodeset",
}
TYPE_ABSENT = {4,5,46, *range(8,24), *range(29,34), *range(37,42)}
BASELINE = {1,26,34}
HEAP = [("lp",21), ("lp_off",21), ("lp_flags",21), ("lp_len",21), ("t_xmin",28), ("t_xmax",28),
        ("t_field3",23), ("t_ctid",27), ("t_infomask2",23), ("t_infomask",23), ("t_hoff",21),
        ("t_bits",25), ("t_oid",26)]
TYPES = {16:"boolean",17:"bytea",20:"bigint",21:"smallint",23:"integer",25:"text",26:"oid",27:"tid",
         28:"xid", 701:"float8",1001:"bytea[]",2205:"regclass",2249:"record"}
LINKS = {
    "pg_file_rename": ([25,25,25],16,[]), "earth": ([],701,[]),
    "xpath_list": ([25,25,25],25,[]), "xpath_nodeset": ([25,25,25,25],25,[]),
    "heap_page_items": ([17],2249, HEAP+[("t_data",17)]),
    "heap_page_item_attrs": ([17,2205,16],2249, HEAP+[("t_attrs",1001)]),
    "tuple_data_split": ([26,17,23,23,25,16],1001,[]),
    "pg_freespace": ([2205,20],21,[]),
}


def expected_links(i):
    out = []
    for name in [REFS[i]] + (["tuple_data_split"] if REFS[i] == "heap_page_items" else []):
        args, result, cols = LINKS[name]
        out.append(dict(name=name, args=args, result=result, setResult=bool(cols),
                        schema="pg_catalog" if name == "pg_file_rename" else "public",
                        columns=[dict(name=n,oid=oid) for n,oid in cols]))
    return out


def sources(base):
    rows = []
    for name, expected in SOURCES.items():
        raw = (base/name).read_bytes()
        require(hashlib.sha256(raw).hexdigest() == expected, ("extension script changed", name))
        src = re.sub(r"(?m)^\\echo[^\n]*", lambda m: " "*len(m.group()), raw.decode())
        for start,end in statement_spans(src):
            sql = src[start:end]
            if is_sql_routine(sql) or is_plpgsql(sql):
                # The extension manager would expand this placeholder. Fix
                # the dependency schema, preserving source positions otherwise.
                rows.append(sql.replace("@extschema:cube@", "public"))
    require(len(rows) == 59 and sum(map(is_plpgsql, rows)) == 13, "extension body census")
    return rows


def declarations(binary, base):
    pairs, items = [], []
    for sql in sources(base):
        original = typed(binary,sql)
        rendered = typed(binary,original["canonical"])
        require(original["ast"] == rendered["ast"] and original["canonical"] == rendered["canonical"],
                ("embedded AST roundtrip",sql))
        pairs.append((sql, original["canonical"]))
        items.append((original, rendered))
    require(fingerprint(pairs)==PAIRS,"unreviewed original or canonical extension definitions")
    return pairs, items


def block(item, sql):
    body = item["ast"]["doBlock"]["body"]
    info = item["static"]
    compiler = info["inlineCompilation"]
    require(compiler["status"] == "valid"
            and info["independentBody"]["localTypeOids"] == [25,25]
            and info["independentBody"]["stage"] == "compiled-prelude", ("inline boundary",sql,info))
    if "MODULE_PATHNAME" in sql:
        units = body["body"]["next"]["next"]["yes"]
        commands = []
        while units["constructor"] != "done":
            if units["constructor"] == "sqlStatement":
                commands.append(units["command"])
            units = units["next"]
        require([list(c) for c in commands] == [["linkRoutine"],["conversion"],["linkRoutine"]],
                ("nested function/cast syntax",commands))
        require("createCast" in commands[1]["conversion"]["command"], ("cast node",commands[1]))


def cli(binary, tmp, i, sql, item):
    actual = item["static"]
    if i not in REFS:
        if i in BASELINE:
            require(actual["status"] == "valid", (i,actual))
        elif i in TYPE_ABSENT:
            require(actual["status"] == "invalid" and actual["diagnostic"]["code"] == "postgresql.42704", (i,actual))
        else:
            block(item,sql)
            verify_entry(binary,tmp,i,sql,actual)
        return
    links = expected_links(i)
    require(actual["status"] == "invalid" and actual["diagnostic"]["code"] == "postgresql.42883"
            and actual["requiredSqlBindings"] == links and actual["stage"] == "sql-body"
            and actual == assurance(binary,sql,"contract"), (i,actual))
    checked = assurance(binary,sql,"checked")
    require(checked["status"] == "rejected" and checked["diagnostic"] == actual["diagnostic"],(i,checked))
    path = tmp/"bindings.json"
    path.write_text('{"tables":[]}')
    compact = assurance(binary,sql,"contract",path)
    require(compact["status"] == "invalid" and compact["diagnostic"] == actual["diagnostic"]
            and compact["requiredSqlBindings"] == links
            and compact["priorDiagnostic"]["code"] in ("routine_signature","function_signature","cast_type"),
            (i,compact))
    path.write_text('{"tables":[],"rawModeVariables":["custom"]}')
    old = assurance(binary,sql,"contract",path)
    require(old["status"] == "unsupported" and "requiredSqlBindings" not in old, (i,old))
    path.write_text(json.dumps({"tables":[], "sqlBodyBindings":links}))
    for tier,expected in (("contract","valid"),("checked","checked")):
        supplied = assurance(binary,sql,tier,path)
        require(supplied["status"] == expected and supplied["requiredSqlBindings"] == links
                and supplied["sqlBodyResultOids"] == actual["sqlBodyResultOids"], (i,supplied))
    wrong = deepcopy(links)
    wrong[-1]["result"] += 1
    path.write_text(json.dumps({"tables":[], "sqlBodyBindings":wrong}))
    require(assurance(binary,sql,"contract",path)["status"]=="unsupported",("unverified dependency",i))


def standin(link):
    # A zero-row descriptor for a table function, or a typed NULL for a
    # scalar. The bodies have no effects and nobody invokes the stubs.
    name = link["name"]
    args = [TYPES[x] for x in link["args"]]
    out = link["columns"]
    if out:
        args.extend(f'OUT {col["name"]} {TYPES[col["oid"]]}' for col in out)
        body = "SELECT " + ",".join(f'NULL::{TYPES[x["oid"]]}' for x in out) + " WHERE false"
        result = "SETOF record"
    else:
        result = TYPES[link["result"]]
        body = "SELECT NULL::"+result
    return f"CREATE FUNCTION public.{name}({','.join(args)}) RETURNS {result} LANGUAGE sql AS '{body}'"


def surrogate(i, sql):
    # Never write to pg_catalog. A pair of corresponding public bindings
    # models the two-argument wrapper and the three-argument declaration.
    require(i in REFS or i in BASELINE or i in TYPE_ABSENT, "anonymous block excluded")
    raw = re.sub(r'^CREATE\s+(?:OR\s+REPLACE\s+)?FUNCTION\s+(?:"?pg_catalog"?\.)?', "CREATE FUNCTION public.",
                 sql, count=1, flags=re.I)
    require(raw.startswith("CREATE FUNCTION public.") and
            not re.search(r'MODULE_PATHNAME|LANGUAGE\s+"?(?:c|internal|plpgsql)\b',raw,re.I), "not SQL")
    if i in TYPE_ABSENT:
        # Only the header participates in this earlier diagnostic.
        return re.split(r"\s+(?:AS|LANGUAGE)\s+",raw,maxsplit=1,flags=re.I)[0]+" LANGUAGE sql AS 'SELECT 1'"
    if i in (0,2):
        raw = re.sub(r'"?pg_catalog"?\."?pg_file_rename"?\(', "public.pg_file_rename(", raw, flags=re.I)
    if i == 1:
        # Compare a harmless SQL-only range function of the same shape.
        raw = re.sub(r'"?pg_catalog"?\."?pg_stat_file"?\(', "public.info(", raw, flags=re.I)
    return raw


def observe(conn, i, sql, bound):
    import psycopg
    status, oids, message = "00000", None, ""
    try:
        with conn.transaction(force_rollback=True):
            conn.execute("SET LOCAL statement_timeout='2s'")
            if i == 1:
                conn.execute("CREATE FUNCTION public.info(text) RETURNS TABLE (size bigint) LANGUAGE sql AS 'SELECT NULL::bigint WHERE false'")
            if bound:
                for link in expected_links(i):
                    conn.execute(standin(link))
            previous = conn.execute("SELECT oid FROM pg_proc WHERE pronamespace='public'::regnamespace").fetchall()
            conn.execute(surrogate(i,sql))
            result, = conn.execute("""SELECT prorettype::oid,proallargtypes::oid[],proargmodes
                    FROM pg_proc WHERE pronamespace='public'::regnamespace AND NOT (oid=ANY(%s::oid[]))""",
                    ([x for x, in previous],)).fetchall()
            typ, alltypes, modes = result
            oids = [typ] if not modes else [oid for oid, mode in zip(alltypes,modes,strict=True) if mode == "o"]
    except psycopg.Error as e:
        status, message = e.sqlstate, e.diag.message_primary
    expected = "42704" if i in TYPE_ABSENT else "42883" if not bound and i in REFS else "00000"
    require(status == expected and (expected != "42883" or REFS[i] in message), (i,status,message,expected,sql))
    return oids


def native(args,pairs,items):
    import psycopg
    require(fingerprint(pairs)==PAIRS, "unreviewed extension pair")
    with connection(args) as pg, psycopg.connect(host=pg[pg.index("-h")+1], user="sqlean_test",
            dbname="postgres", autocommit=True) as conn:
        require(conn.info.server_version == 160015, "expected PostgreSQL 16.15")
        require(conn.execute("""SELECT NOT EXISTS (SELECT FROM pg_extension WHERE extname<>'plpgsql'),
            NOT EXISTS (SELECT FROM pg_proc WHERE proname=ANY(%s)), current_schema(), current_setting('check_function_bodies'),
            (SELECT castcontext::text FROM pg_cast WHERE castsource=2205 AND casttarget=26)""",
            (list(LINKS),)).fetchone() == (True,True,"public","on","i"), "wrong stock function environment")
        require(conn.execute("""SELECT proname,proargtypes::text,prorettype FROM pg_proc
                    WHERE pronamespace='pg_catalog'::regnamespace
                      AND proname IN ('quote_ident','current_schema','current_setting','set_config')
                    ORDER BY 1,2""").fetchall() == [
                        ('current_schema','',19),('current_setting','25',25),('current_setting','25 16',25),
                        ('quote_ident','25',25),('set_config','25 25 16',25)]
                and conn.execute("SELECT castcontext::text FROM pg_cast WHERE castsource=19 AND casttarget=25")
                        .fetchall() == [('i',)], "prelude call signatures or implicit name cast changed")
        probe_entries(conn,pairs,items)
        # Compile, without invoking, the common PL declaration prefix
        # and safe nested signature substitutes. No upgrade commands or
        # library references enter the backend.
        with conn.transaction(force_rollback=True):
            conn.execute("""CREATE FUNCTION public.plan_check() RETURNS void LANGUAGE plpgsql AS $outer$
                DECLARE my_schema pg_catalog.text := pg_catalog.quote_ident(pg_catalog.current_schema());
                        old_path pg_catalog.text := pg_catalog.current_setting('search_path');
                BEGIN
                  PERFORM pg_catalog.set_config('search_path','pg_catalog, pg_temp',true);
                  IF false THEN
                    CREATE FUNCTION public.entry(text) RETURNS json LANGUAGE SQL AS 'SELECT NULL::json';
                    CREATE CAST (text AS json) WITH FUNCTION public.entry(text);
                  END IF;
                  PERFORM pg_catalog.set_config('search_path',old_path,true);
                END $outer$""")
        for i,(pair,results) in enumerate(zip(pairs,items,strict=True)):
            if i not in REFS and i not in TYPE_ABSENT and i not in BASELINE:
                continue
            for sql,item in zip(pair,results,strict=True):
                observe(conn,i,sql,False)
                if i in REFS:
                    oids = observe(conn,i,sql,True)
                    require(oids == item["static"]["sqlBodyResultOids"], ("wrapper outputs",i,oids))
        require(not conn.execute("SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace").fetchall(),
                "rollback left a routine")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--extension-dir", type=Path)
    args = parser.parse_args()
    root = args.extension_dir or args.local_bin.resolve().parents[3] / "share/postgresql/16/extension"
    pairs,items = declarations(args.binary,root)
    with TemporaryDirectory() as tmp:
        for i,(pair,results) in enumerate(zip(pairs,items,strict=True)):
            for sql,item in zip(pair,results,strict=True):
                cli(args.binary,Path(tmp),i,sql,item)
    negative_controls(args.binary,pairs)
    native(args,pairs,items)
    print("Checked 46 SQL and 13 PL/pgSQL definitions in both forms, with 14 supplied binding sets and 13 guarded standalone DO entries.")


if __name__ == "__main__":
    main()
