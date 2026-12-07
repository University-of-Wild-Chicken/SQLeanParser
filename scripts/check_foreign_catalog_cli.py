#!/usr/bin/env python3
"""Compare wrapper, server and user mapping catalogs on an isolated PostgreSQL 16 instance."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, ROOT, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import connection

PROFILE = "sqlean-pg16-foreign-catalog-v0.1"
FAMILIES = {"CreateFdwStmt","AlterFdwStmt","CreateForeignServerStmt","AlterForeignServerStmt",
            "CreateUserMappingStmt","AlterUserMappingStmt","DropUserMappingStmt"}
BOOT = "sqlean_test"
USER = "mapping_user"
CASES = [
    (BOOT, "CREATE FOREIGN DATA WRAPPER demo NO HANDLER NO VALIDATOR OPTIONS (mode 'a=b')", None),
    (BOOT, "CREATE FOREIGN DATA WRAPPER demo", "42710"),
    (USER, "ALTER FOREIGN DATA WRAPPER demo NO VALIDATOR", "42501"),
    (BOOT, "ALTER FOREIGN DATA WRAPPER demo OPTIONS (SET mode 'b', ADD size '2', DROP mode, ADD mode 'again')", None),
    (BOOT, "ALTER FOREIGN DATA WRAPPER demo OPTIONS (SET missing 'x')", "42704"),
    (BOOT, "ALTER FOREIGN DATA WRAPPER demo NO HANDLER NO HANDLER", "42601"),
    (BOOT, "CREATE FOREIGN DATA WRAPPER bad OPTIONS (a 'first', a 'second')", "42710"),
    (BOOT, 'ALTER FOREIGN DATA WRAPPER demo OPTIONS ("a=b" \'value\')', "22023"),
    (USER, "CREATE SERVER forbidden FOREIGN DATA WRAPPER demo", "42501"),
    (BOOT, "CREATE SERVER remote TYPE 'test' VERSION '1' FOREIGN DATA WRAPPER demo OPTIONS (mode 'initial')", None),
    (USER, "CREATE SERVER IF NOT EXISTS remote FOREIGN DATA WRAPPER absent", None),
    (BOOT, "CREATE SERVER remote FOREIGN DATA WRAPPER demo", "42710"),
    (BOOT, "ALTER SERVER remote VERSION NULL OPTIONS (SET mode 'a=b', ADD path 'here')", None),
    (BOOT, "ALTER SERVER remote VERSION '2'", None),
    (BOOT, "ALTER SERVER remote OPTIONS (DROP path, ADD path 'there')", None),
    (USER, "ALTER SERVER remote VERSION '3'", "42501"),
    (BOOT, "CREATE USER MAPPING FOR PUBLIC SERVER remote OPTIONS (k 'v')", None),
    (USER, "CREATE USER MAPPING FOR USER SERVER remote", "42501"),
    (BOOT, "CREATE USER MAPPING FOR mapping_user SERVER remote OPTIONS (name 'fixture')", None),
    (BOOT, "CREATE USER MAPPING IF NOT EXISTS FOR mapping_user SERVER remote OPTIONS (x 'y')", None),
    (BOOT, "ALTER USER MAPPING FOR PUBLIC SERVER remote OPTIONS (DROP k, ADD k 'PUBLIC')", None),
    (BOOT, "DROP USER MAPPING IF EXISTS FOR role_absent SERVER remote", None),
    (BOOT, "DROP USER MAPPING IF EXISTS FOR PUBLIC SERVER absent", None),
    (BOOT, "DROP USER MAPPING FOR mapping_user SERVER remote", None),
    (BOOT, "DROP USER MAPPING FOR mapping_user SERVER remote", "42704"),
    (BOOT, "DROP USER MAPPING FOR PUBLIC SERVER remote", None),
]


def options(field):
    return f"""(SELECT coalesce(json_agg(json_build_array(option_name,option_value) ORDER BY ord),'[]')
        FROM pg_options_to_table({field}) WITH ORDINALITY AS o(option_name,option_value,ord))"""


def snapshot(psql,actor):
    def rows(query):
        return json.loads(native(psql,f"SELECT coalesce(json_agg(rowdoc),'[]') FROM ({query}) q(rowdoc)"))
    wrappers = rows(f"""SELECT json_build_object('name',fdwname,'owner',pg_get_userbyid(fdwowner),'usage',
        has_foreign_data_wrapper_privilege('{actor}',oid,'USAGE'),'handler',NULL,'validator',NULL,'options',{options("fdwoptions")})
        FROM pg_foreign_data_wrapper WHERE fdwname IN ('demo','bad') ORDER BY fdwname""")
    servers = rows(f"""SELECT json_build_object('name',srvname,'owner',pg_get_userbyid(srvowner),'wrapper',fdwname,
        'kind',srvtype,'version',srvversion,'options',{options("srvoptions")},'usage',has_server_privilege('{actor}',v.oid,'USAGE'))
        FROM pg_foreign_server v JOIN pg_foreign_data_wrapper w ON w.oid=srvfdw ORDER BY srvname""")
    mappings = rows(f"""SELECT json_build_object('role',CASE WHEN umuser<>0 THEN pg_get_userbyid(umuser) END,'server',srvname,
        'options',{options("umoptions")}) FROM pg_user_mapping JOIN pg_foreign_server ON umserver=oid ORDER BY srvname,umuser""".replace(
            "ON umserver=oid", "ON umserver=pg_foreign_server.oid"))
    return {"actor":actor,"sessionUser":BOOT,"superuser":actor==BOOT,"roles":[BOOT,USER],"wrappers":wrappers,"servers":servers,"mappings":mappings}


def normalize(state):
    return {**state, **{key: sorted(state[key],key=lambda x:json.dumps(x,sort_keys=True)) for key in ("wrappers","servers","mappings")}}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local-bin",required=True)
    args=ap.parse_args()
    rows=[json.loads(l) for l in (ROOT/"fixtures/statement_families/concrete.jsonl").read_text().splitlines()]
    sources=[r["sql"] for r in rows if r["grammar_family"] in FAMILIES]
    for sql in sources:
        text=canonical(sql)
        assert canonical(text)==text,sql
    checks=0
    for render in (False,True):
        with connection(args) as psql, TemporaryDirectory() as d:
            native(psql,"CREATE ROLE mapping_user")
            path=Path(d)/"foreign.json"
            def check(actor,sql,state):
                text=canonical(sql) if render else sql
                before=snapshot(psql,actor)
                path.write_text(json.dumps({"tables":[],"foreignState":before}))
                proc=invoke(["--assurance","contract","--schema",str(path)],stdin=text)
                report=json.loads(proc.stdout)
                status="invalid" if state else "valid"
                assert (proc.returncode,report["profile"],report["status"]) == (EXIT_CODES[status],PROFILE,status),(text,report)
                if state: assert report["diagnostic"]["code"] == "postgresql."+state,(text,report)
                native(psql,"SET ROLE "+actor+"; "+text,state)
                after=snapshot(psql,actor)
                if not state: assert normalize(report["outputForeignState"])==normalize(after),(sql,report,after)
                else: assert before==after,(sql,before,after)
            for case in CASES:
                check(*case)
                checks+=1
            native(psql,"GRANT USAGE ON FOREIGN DATA WRAPPER demo TO mapping_user; GRANT USAGE ON FOREIGN SERVER remote TO mapping_user")
            for case in [(USER,"CREATE SERVER self_owned FOREIGN DATA WRAPPER demo",None),
                         (USER,"CREATE USER MAPPING FOR CURRENT_USER SERVER remote",None),
                         (USER,"ALTER USER MAPPING FOR USER SERVER remote OPTIONS (auth 'local')",None),
                         (USER,"DROP USER MAPPING FOR USER SERVER remote",None),
                         (USER,"CREATE USER MAPPING FOR PUBLIC SERVER remote","42501")]:
                check(*case)
                checks+=1
    print(f"PASS: {len(sources)} original foreign DDL syntax round trips and {checks} PostgreSQL catalog, option and privilege checks")


if __name__=="__main__":
    main()
