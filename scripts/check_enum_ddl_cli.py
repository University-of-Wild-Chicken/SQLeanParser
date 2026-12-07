#!/usr/bin/env python3
"""Compare exact enum label ordering and implicit array names to PostgreSQL after each committed DDL command."""
import argparse
from copy import deepcopy
from dataclasses import dataclass
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_postgresql_cli import connection, run, sql_literal
from check_postgresql_grammar_cli import require, strict_json


@dataclass(frozen=True)
class Case:
    sql: str
    status: str = "valid"
    state: str = "00000"


CASES = [
    Case("CREATE TYPE app.phase AS ENUM ('start','end')"),
    Case("CREATE TYPE ATTRIBUTE AS ENUM ('x')"),
    Case("ALTER TYPE ATTRIBUTE ADD VALUE 'value_1'"),
    Case("ALTER TYPE postgres.app.phase ADD VALUE 'qualified'"),
    Case("ALTER TYPE other.app.phase ADD VALUE 'absent'", "invalid", "0A000"),
    Case("ALTER TYPE phase ADD VALUE 'middle' BEFORE 'end'"),
    Case("ALTER TYPE app.phase ADD VALUE 'wait' AFTER 'start'"),
    Case("ALTER TYPE phase ADD VALUE IF NOT EXISTS 'wait' BEFORE 'absent'"),
    Case("ALTER TYPE phase RENAME VALUE 'middle' TO 'in progress'"),
    Case("ALTER TYPE phase ADD VALUE 'it''s done'"),
    Case("CREATE TYPE empty_labels AS ENUM ()"),
    Case("ALTER TYPE empty_labels ADD VALUE ''"),
    Case("CREATE TYPE app.\"Quoted Name\" AS ENUM ($s$label's$s$)"),
    Case("ALTER TYPE phase ADD VALUE '" + "é"*31 + "a'"),
    Case("ALTER TYPE phase ADD VALUE '" + "é"*32 + "'", "invalid", "42602"),
    Case("CREATE TYPE phase AS ENUM ('z')", "invalid", "42710"),
    Case("CREATE TYPE duplicate_labels AS ENUM ('a','a')", "invalid", "23505"),
    Case("ALTER TYPE phase ADD VALUE 'wait'", "invalid", "42710"),
    Case("ALTER TYPE phase ADD VALUE 'v' AFTER 'absent'", "invalid", "22023"),
    Case("ALTER TYPE phase RENAME VALUE 'absent' TO 'valid'", "invalid", "22023"),
    Case("ALTER TYPE phase RENAME VALUE 'wait' TO 'wait'", "invalid", "42710"),
    Case("CREATE TYPE app._phase AS ENUM ('a')", "unsupported"),
    Case("ALTER TYPE missing_enum ADD VALUE 'new'", "unsupported", "42704"),
]


def initial():
    return {"tables":[], "unrelated":{"preserve":["x",2]}, "typeCatalog":{
        "searchPath":["pg_catalog","app"], "creationSchema":"app", "database":"postgres", "closedNamespaces":["app"],
        "enums":[], "relations":[], "otherTypes":[]}}


def report(sql, schema, wanted):
    proc=invoke(["--assurance","contract","--schema",str(schema)],stdin=sql)
    result=strict_json(proc.stdout)
    require(proc.returncode==EXIT_CODES[wanted] and result["status"]==wanted and
            result["profile"]=="sqlean-pg16-enum-ddl-v0.1", (sql,result))
    return result


def snapshot(psql):
    rows = run([*psql,"-XAtc","SELECT t.typname, a.typname, coalesce(json_agg(e.enumlabel ORDER BY e.enumsortorder) "
                "FILTER (WHERE e.oid IS NOT NULL),'[]') FROM pg_type t JOIN pg_type a ON a.oid=t.typarray "
                "JOIN pg_namespace n ON n.oid=t.typnamespace LEFT JOIN pg_enum e ON e.enumtypid=t.oid "
                "WHERE n.nspname='app' AND t.typtype='e' GROUP BY t.typname,a.typname ORDER BY t.typname"]).stdout.splitlines()
    return {name:(arr,json.loads(labels)) for name,arr,labels in (r.split("|",2) for r in rows)}


def native(psql, sql, expected, commit):
    # The explicit transaction makes unsupported-but-native-valid controls safe to replay.
    text="BEGIN; SET LOCAL search_path=app,pg_catalog; SELECT enum_test.observe(" + sql_literal(sql) + "); " + ("COMMIT;" if commit else "ROLLBACK;")
    state=run([*psql,"-XqAt","-v","ON_ERROR_STOP=1"],input=text).stdout.strip()
    require(state==expected, (sql,state,expected))


def exercise(psql, schema, canonical):
    state=initial()
    run([*psql,"-Xqc","DROP SCHEMA IF EXISTS app CASCADE; CREATE SCHEMA app;"])
    for row in CASES:
        sql=row.sql
        if canonical:
            pretty=invoke(["--postgres"],stdin=sql)
            require(pretty.returncode==0,(sql,pretty.stderr))
            sql=pretty.stdout.strip()
        schema.write_text(json.dumps(state))
        result=report(sql,schema,row.status)
        native(psql,sql,row.state,row.status=="valid")
        if row.status=="valid":
            after=result["outputCatalog"]
            require(result["catalogUnchanged"]==(state==after) and after["unrelated"]==state["unrelated"] and
                    after["tables"]==state["tables"] and result["externalConditions"], (sql,result))
            if state["typeCatalog"]["enums"]:
                require(after["typeCatalog"]["enums"][0]["comment"]=="audit label" and
                        after["typeCatalog"]["otherTypes"][0]["owner"]=="ddl_role", (sql, after))
            else:
                # Metadata carried by the caller must survive later edits and no-ops.
                after["typeCatalog"]["enums"][0]["comment"]="audit label"
                after["typeCatalog"]["otherTypes"][0]["owner"]="ddl_role"
            state=after
        actual=snapshot(psql)
        types=state["typeCatalog"]
        expected={e["name"]:("_"+e["name"],e["labels"]) for e in types["enums"]}
        require(actual==expected and sorted((i["schema"],i["name"]) for i in types["otherTypes"])==
                sorted(("app",arr) for arr,_ in actual.values()), (sql,actual,state))
    no_creation=deepcopy(state)
    del no_creation["typeCatalog"]["creationSchema"]
    schema.write_text(json.dumps(no_creation))
    report("CREATE TYPE extra AS ENUM ('x')",schema,"unsupported")
    no_closure=deepcopy(state)
    no_closure["typeCatalog"]["closedNamespaces"]=[]
    schema.write_text(json.dumps(no_closure))
    report("CREATE TYPE app.extra AS ENUM ('x')",schema,"unsupported")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin",required=True)
    args=parser.parse_args()
    with connection(args) as psql, TemporaryDirectory() as work:
        version=int(run([*psql,"-XAtc","SHOW server_version_num"]).stdout.strip())
        require(160000<=version<170000, version)
        run([*psql,"-Xqc","CREATE SCHEMA enum_test; CREATE FUNCTION enum_test.observe(q text) RETURNS text LANGUAGE plpgsql AS $$ "
             "BEGIN EXECUTE q; RETURN '00000'; EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END$$;"])
        for canonical in [False, True]:
            exercise(psql,Path(work)/"schema.json",canonical)
    print(f"PASS: {len(CASES)} enum DDL forms, {2*len(CASES)} original/canonical SQLSTATE and committed catalog comparisons on PostgreSQL {version}")


if __name__=="__main__":
    main()
