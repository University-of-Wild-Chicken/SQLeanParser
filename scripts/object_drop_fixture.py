"""Real catalog metadata shared by the PostgreSQL DropStmt oracle cases."""
import json

from check_create_schema_cli import native
from check_object_owner_cli import catalog_row
from check_routine_drop_catalog_cli import queries, USER_SCHEMAS


SETUP = """
CREATE SCHEMA dispose; GRANT USAGE,CREATE ON SCHEMA dispose TO drop_guest;
CREATE TABLE dispose.scratch(i int);
CREATE SEQUENCE r_drop.free_seq;
CREATE SEQUENCE r_drop.used_seq;
ALTER TABLE r_drop.goods ADD COLUMN counter integer DEFAULT nextval('r_drop.used_seq');
CREATE LANGUAGE drop_pl HANDLER pg_catalog.plpgsql_call_handler;
CREATE PUBLICATION drop_pub FOR TABLE r_drop.goods;
CREATE FUNCTION r_drop.ignore_events() RETURNS event_trigger LANGUAGE plpgsql AS $$BEGIN RETURN; END$$;
CREATE EVENT TRIGGER drop_evt ON ddl_command_start EXECUTE FUNCTION r_drop.ignore_events();
ALTER EVENT TRIGGER drop_evt DISABLE;
CREATE ACCESS METHOD drop_method TYPE INDEX HANDLER pg_catalog.bthandler;
CREATE COLLATION r_drop.drop_coll FROM "C";
DO $$DECLARE f regproc; BEGIN
 SELECT conproc INTO STRICT f FROM pg_conversion WHERE connamespace='pg_catalog'::regnamespace
 AND conforencoding=pg_char_to_encoding('UTF8') AND contoencoding=pg_char_to_encoding('LATIN1');
 EXECUTE format('CREATE CONVERSION r_drop.drop_conv FOR %L TO %L FROM %s','UTF8','LATIN1',f);
END$$;
CREATE STATISTICS r_drop.goods_stats ON id,cost FROM r_drop.goods;
CREATE TEXT SEARCH TEMPLATE r_owned.owned_tpl (LEXIZE=pg_catalog.dsimple_lexize);
CREATE TEXT SEARCH TEMPLATE r_drop.drop_tpl (INIT=pg_catalog.dsimple_init,LEXIZE=pg_catalog.dsimple_lexize);
CREATE TEXT SEARCH DICTIONARY r_drop.drop_dict (TEMPLATE=r_drop.drop_tpl);
CREATE TEXT SEARCH PARSER r_drop.drop_parser (START=pg_catalog.prsd_start,GETTOKEN=pg_catalog.prsd_nexttoken,
 END=pg_catalog.prsd_end,LEXTYPES=pg_catalog.prsd_lextype,HEADLINE=pg_catalog.prsd_headline);
CREATE TEXT SEARCH CONFIGURATION r_drop.drop_cfg (PARSER=r_drop.drop_parser);
ALTER TEXT SEARCH CONFIGURATION r_drop.drop_cfg ADD MAPPING FOR asciiword WITH r_drop.drop_dict;
CREATE RULE goods_rule AS ON UPDATE TO r_drop.goods DO INSTEAD NOTHING;
CREATE POLICY goods_policy ON r_drop.goods USING (true);
CREATE POLICY own_schema_policy ON r_owned.mytable USING (true);
CREATE FUNCTION r_drop.ignore_updates() RETURNS trigger LANGUAGE plpgsql AS $$BEGIN RETURN NEW; END$$;
CREATE TRIGGER goods_trigger BEFORE UPDATE ON r_drop.goods FOR EACH ROW EXECUTE FUNCTION r_drop.ignore_updates();
"""

CASES = [
    ("SCHEMA dispose", "2BP01"), ("SCHEMA dispose CASCADE",None), ("SCHEMA missing","3F000"),
    ("SCHEMA r_alt CASCADE",None), ("SCHEMA IF EXISTS missing,dispose CASCADE",None),
    ("SEQUENCE free_seq",None), ("SEQUENCE used_seq","2BP01"), ("SEQUENCE used_seq CASCADE",None),
    ("SEQUENCE goods","42809"), ("SEQUENCE missing","42P01"),
    ("VIEW r_drop.colours, r_drop.price_view",None), ("VIEW colours",None), ("VIEW missing","42P01"),
    ("PROCEDURAL LANGUAGE drop_pl",None), ("LANGUAGE missing","42704"),
    ("LANGUAGE plpgsql CASCADE","2BP01"), ("EVENT TRIGGER drop_evt",None),
    ("ACCESS METHOD drop_method",None), ("PUBLICATION drop_pub",None),
    ("PUBLICATION IF EXISTS missing,drop_pub",None), ("SERVER remote_server","2BP01"),
    ("SERVER remote_server CASCADE",None), ("FOREIGN DATA WRAPPER empty_fdw","2BP01"),
    ("FOREIGN DATA WRAPPER empty_fdw CASCADE",None),
    ("COLLATION r_drop.drop_coll",None), ("COLLATION missing","42704"),
    ("CONVERSION drop_conv",None), ("STATISTICS goods_stats",None),
    ("TEXT SEARCH CONFIGURATION drop_cfg",None),
    ("TEXT SEARCH DICTIONARY drop_dict","2BP01"), ("TEXT SEARCH DICTIONARY drop_dict CASCADE",None),
    ("TEXT SEARCH PARSER drop_parser","2BP01"), ("TEXT SEARCH PARSER drop_parser CASCADE",None),
    ("TEXT SEARCH TEMPLATE drop_tpl","2BP01"), ("TEXT SEARCH TEMPLATE drop_tpl CASCADE",None),
    ("POLICY goods_policy ON goods",None), ("POLICY missing ON goods","42704"),
    ("RULE goods_rule ON goods",None), ("RULE \"_RETURN\" ON r_drop.colours","2BP01"),
    ("TRIGGER goods_trigger ON goods",None), ("TRIGGER IF EXISTS xyz ON missing",None),
    ("TRIGGER xyz ON missing","42P01"),
]
GUEST = [
    ("TEXT SEARCH TEMPLATE r_owned.owned_tpl",None),("ACCESS METHOD drop_method","42501"),("PUBLICATION drop_pub","42501"),
    ("FOREIGN DATA WRAPPER empty_fdw","42501"),("SCHEMA r_owned CASCADE",None),
    ("TEXT SEARCH PARSER drop_parser","42501"),("TRIGGER goods_trigger ON goods","42501"),
    ("POLICY own_schema_policy ON r_owned.mytable","42501"),
]

# These namespaced catalogs expose unique names except for collation encoding.
CATALOGS = [
 ("pg_collation","collname","collowner","collnamespace"),
 ("pg_conversion","conname","conowner","connamespace"),
 ("pg_statistic_ext","stxname","stxowner","stxnamespace"),
 ("pg_ts_config","cfgname","cfgowner","cfgnamespace"),
 ("pg_ts_dict","dictname","dictowner","dictnamespace"),
 ("pg_ts_template","tmplname",None,"tmplnamespace"),
 ("pg_ts_parser","prsname",None,"prsnamespace"),
 ("pg_language","lanname","lanowner",None),
 ("pg_publication","pubname","pubowner",None),
 ("pg_event_trigger","evtname","evtowner",None),
 ("pg_am","amname",None,None),
 ("pg_foreign_data_wrapper","fdwname","fdwowner",None),
 ("pg_foreign_server","srvname","srvowner",None),
]
ATTACHED=[("pg_policy","polname","polrelid"),("pg_rewrite","rulename","ev_class"),("pg_trigger","tgname","tgrelid")]


def object_queries():
    # Retrieve every owner and real schema for fixture objects. The common
    # inventory needs an owner slot for ownerless pg_am/pg_ts_parser/template;
    # their authorization branches independently require superuser or schema ownership.
    result=[q.replace(USER_SCHEMAS,USER_SCHEMAS+",'dispose'") for q in queries()]
    result.append(catalog_row("pg_extension","extname","extowner","extname='plpgsql'"))
    for c,n,o,ns in CATALOGS:
        pred=f"{ns} IN ('r_drop'::regnamespace,'r_owned'::regnamespace)" if ns else f"{n} IN ('drop_pl','plpgsql','drop_method','drop_pub','drop_evt','remote_server','empty_fdw')"
        q=catalog_row(c,n,o or "unused",pred,ns=ns,kind="collprovider" if c=="pg_collation" else "''")
        result.append(q if o else q.replace("pg_get_userbyid(o.unused)","session_user"))
    return result


def add_members(pg,graph):
    ids=",".join(str(o["oid"]) for o in graph["names"]["owners"]["objects"] if o["catalog"]=="pg_class")
    pieces=[f"SELECT '{c}' AS cat,oid,{col} AS name,{parent} AS parent FROM {c} WHERE {parent} IN ({ids})" for c,col,parent in ATTACHED]
    data=json.loads(native(pg,"SELECT coalesce(json_agg(row_to_json(q)),'[]') FROM ("+" UNION ALL ".join(pieces)+") q"))
    graph["names"]["members"]=[dict(catalog=r["cat"],oid=int(r["oid"]),subId=0,parentCatalog="pg_class",parent=int(r["parent"]),
                                    name=r["name"],inheritedCount=0,inheritable=False,index=None) for r in data]


def encodings(pg):
    return dict(databaseEncoding=int(native(pg,"SELECT pg_char_to_encoding(current_setting('server_encoding'))")),
                collationEncodings=json.loads(native(pg,"SELECT coalesce(json_agg(json_build_array(oid::bigint,collencoding)),'[]') "
                                                    "FROM pg_collation WHERE collnamespace='r_drop'::regnamespace")))
