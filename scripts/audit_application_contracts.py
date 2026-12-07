#!/usr/bin/env python3
"""Check every application input against a PostgreSQL 16 schema built from pinned DDL.

The private cluster executes the schema migrations. Application statements are
prepared and described, never executed. The declared input types for SQLean come
from the server's own parameter inference, with all parameters nullable.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
from urllib.request import urlopen


from check_assurance_cli import EXIT_CODES

from audit_postgresql_corpus import load_cases
from table_creation_catalog import NAMESPACE_SQL
from application_index_catalog import read as read_index_inference
from application_system_catalog import pg_system_metadata, system_view_metadata
from check_postgresql_cli import ROOT, connection

INPUTS = ROOT / "fixtures/external_postgresql"
SEPARATOR = chr(31)
CATALOG_SQL = """
WITH keys AS (
 SELECT conrelid, conname, contype,
   ARRAY(SELECT attname FROM unnest(conkey) WITH ORDINALITY k(att,num)
         JOIN pg_attribute a ON a.attrelid=conrelid AND a.attnum=k.att ORDER BY num) AS cols
 FROM pg_constraint WHERE contype IN ('p','u') AND NOT condeferrable)
SELECT json_build_object('tables', coalesce(json_agg(json_build_object(
 'name', r.relname, 'schema', current_schema(), 'exposeUnqualified', pg_table_is_visible(r.oid),
 'columns', (SELECT coalesce(json_agg(json_build_object('name', a.attname,
       'type', format_type(a.atttypid,a.atttypmod), 'nullable', NOT a.attnotnull) ORDER BY a.attnum), '[]')
    FROM pg_attribute a WHERE a.attrelid=r.oid AND a.attnum>0 AND NOT a.attisdropped),
 'primaryKey', COALESCE((SELECT to_json(cols) FROM keys WHERE conrelid=r.oid AND contype='p'),'[]'),
 'namedKeys', COALESCE((SELECT json_object_agg(conname,cols) FROM keys WHERE conrelid=r.oid),'{}'))
 ORDER BY r.relname),'[]'))
 FROM pg_class r WHERE r.relnamespace=current_schema()::regnamespace AND r.relkind='r';
"""


def digest(data):
    return hashlib.sha256(data).hexdigest()


def schema_source(entry, directory):
    path = directory / entry["file"]
    if path.is_file():
        data = path.read_bytes()
    else:
        with urlopen(entry["url"], timeout=30) as response:
            data = response.read()
    if digest(data) != entry["sha256"]:
        raise ValueError(f"Unexpected DDL digest for {entry['file']}")
    if not path.exists():
        path.write_bytes(data)
    return data.decode()


def pg(psql, sql, require=True):
    proc = subprocess.run([*psql, "-XqAt", "-F", SEPARATOR, "-v", "ON_ERROR_STOP=1",
                           "-v", "VERBOSITY=sqlstate"], input=sql, text=True, capture_output=True, timeout=60)
    if require and proc.returncode:
        raise ValueError(proc.stderr.strip() + " in " + sql[:120])
    return proc


def install(psql, group, entries, directory):
    name = "app_" + group
    pg(psql, f"CREATE SCHEMA {name};")
    setup = f"SET search_path TO {name}, pg_catalog;\n"
    for entry in entries:
        ddl = schema_source(entry, directory)
        if group == "river":
            # Migrations require River's qualified-schema interpolation even in quoted regclass strings.
            ddl = ddl.replace("/* TEMPLATE: schema */", name + ".")
        pg(psql, setup + ddl)
    catalog = json.loads(pg(psql, setup + CATALOG_SQL).stdout)
    enums = json.loads(pg(psql, setup + """
      SELECT coalesce(json_agg(json_build_object('schema',current_schema(),'name',typname,'labels',
        (SELECT json_agg(enumlabel ORDER BY enumsortorder) FROM pg_enum WHERE enumtypid=t.oid))
        ORDER BY typname),'[]') FROM pg_type t
        WHERE typnamespace=current_schema()::regnamespace AND typtype='e';""").stdout)
    if enums:
        objects = json.loads(pg(psql, setup + """
          SELECT json_build_object('relations', (SELECT coalesce(json_agg(json_build_object(
             'schema',current_schema(),'name',relname) ORDER BY relname),'[]') FROM pg_class
               WHERE relnamespace=current_schema()::regnamespace),
             'otherTypes', (SELECT coalesce(json_agg(json_build_object('schema',current_schema(),'name',typname)
               ORDER BY typname),'[]') FROM pg_type WHERE typnamespace=current_schema()::regnamespace AND typtype!='e'));""").stdout)
        catalog["typeCatalog"] = {"creationSchema": name, "searchPath": [name, "pg_catalog"],
                                  "enums": enums, **objects}
    catalog["indexInferenceState"] = read_index_inference(psql, setup, pg)
    catalog["tableNamespace"] = json.loads(pg(psql,setup + NAMESPACE_SQL).stdout)
    catalog["informationSchema"] = system_view_metadata(psql)
    catalog["postgresSystemCatalog"] = pg_system_metadata(psql, setup)
    return setup, catalog


def observe(conn, sql, type_names):
    from psycopg import pq
    # Parse and Describe work on utilities as well as optimizable statements.
    # The unnamed statement is replaced on each Parse. No Bind or Execute is sent for it.
    prepared = conn.pgconn.prepare(b"", sql.encode("utf8"))
    if prepared.status != pq.ExecStatus.COMMAND_OK:
        return {"status": "prepare_error", "sqlstate": prepared.error_field(pq.DiagnosticField.SQLSTATE).decode()}
    desc = conn.pgconn.describe_prepared(b"")
    if desc.status != pq.ExecStatus.COMMAND_OK:
        return {"status": "describe_error", "sqlstate": desc.error_field(pq.DiagnosticField.SQLSTATE).decode()}

    def type_info(oid, typmod):
        key = oid, typmod
        if key not in type_names:
            row = conn.execute("""
                SELECT format_type(t.oid,%s::integer), ns.nspname, coalesce(elem.typname,t.typname), elem.oid IS NOT NULL
                FROM pg_type t LEFT JOIN pg_type elem ON elem.oid=t.typelem AND elem.typarray=t.oid
                JOIN pg_namespace ns ON ns.oid=coalesce(elem.typnamespace,t.typnamespace) WHERE t.oid=%s::oid
                """, (typmod, oid)).fetchone()
            type_names[key] = (row[0], {"schema": row[1], "name": row[2], "array": row[3]})
        return type_names[key]

    info = [type_info(desc.ftype(i), desc.fmod(i)) for i in range(desc.nfields)]
    native = {"status": "described",
              "parameters": [type_info(desc.param_type(i), None)[0] for i in range(desc.nparams)],
              "columns": [[desc.fname(i).decode(), display] for i, (display, _) in enumerate(info)]}
    identities = {str(i): identity for i, (_, identity) in enumerate(info)
                  if identity["schema"] != "pg_catalog" or identity["name"] == "regclass"}
    if identities:
        native["catalog_types"] = identities
    return native


def same_type(actual, expected):
    aliases = {"int32": "integer", "int64": "bigint", "bool": "boolean", "timestamp": "timestamp without time zone",
               "time": "time without time zone"}
    normalized = actual.replace("varchar", "character varying").replace("char(", "character(")
    return aliases.get(normalized, normalized) == expected


def check_case(conn, type_names, binary, schema_file, case):
    native = observe(conn, case["sql"], type_names)
    row = {"id": case["id"], "sql_sha256": case["sql_sha256"], "native": native}
    if native["status"] != "described":
        return row
    argv = [str(binary), "--assurance", "contract", "--schema", str(schema_file)]
    if native["parameters"]:
        argv.extend(["--param-types", ",".join(t + "?" for t in native["parameters"])])
    proc = subprocess.run(argv, input=case["sql"], text=True, capture_output=True, timeout=30)
    report = json.loads(proc.stdout)
    if proc.stderr or proc.returncode != EXIT_CODES[report["status"]]:
        raise ValueError((case["id"], proc.returncode, proc.stderr, report))
    row["contract"] = {"status": report["status"], "profile": report["profile"]}
    if report["status"] == "valid":
        if proc.returncode or report.get("evidence") != "declarative-derivation":
            raise ValueError(report)
        cols = report["outputColumns"]
        row["contract"]["columns"] = cols
        if "sqlOutputTypes" in report:
            row["contract"]["sql_output_types"] = report["sqlOutputTypes"]
        row["descriptor_matches"] = (len(cols) == len(native["columns"]) and all(
            a["name"] == b[0] and (
              a["typeIdentity"] == native.get("catalog_types", {}).get(str(i))
              if "typeIdentity" in a else same_type(a["type"], b[1]))
            for i, (a, b) in enumerate(zip(cols, native["columns"]))))
    else:
        row["contract"]["diagnostic"] = report["diagnostic"]
    return row


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/sqlean")
    parser.add_argument("--schema-dir", type=Path, default=ROOT / ".lake/application-schemas")
    parser.add_argument("--report-json", type=Path, required=True)
    args = parser.parse_args()
    args.schema_dir.mkdir(parents=True, exist_ok=True)
    registry = json.loads((INPUTS / "contract_schemas.json").read_text())
    fixture_paths = [INPUTS / (name + ".jsonl") for name in ("benchbase", "river", "temporal")]
    cases = load_cases(fixture_paths)
    catalog_digests = {}
    rows = []
    with connection(args) as psql, TemporaryDirectory() as tmp:
        binary = Path(tmp) / "sqlean"
        shutil.copy2(args.binary, binary)
        binary_hash = digest(binary.read_bytes())
        version = pg(psql, "SHOW server_version_num;").stdout.strip()
        if version != "160015":
            raise ValueError(f"Expected PostgreSQL 16.15, got {version}")
        for group, entries in registry.items():
            setup, catalog = install(psql, group, entries, args.schema_dir)
            schema_file = Path(tmp) / (group+".json")
            schema_file.write_text(json.dumps(catalog))
            catalog_digests[group] = digest(schema_file.read_bytes())
            with psycopg.connect(host=psql[psql.index("-h")+1], user=psql[psql.index("-U")+1],
                                 dbname=psql[psql.index("-d")+1], autocommit=True) as conn:
                conn.execute(setup)
                type_names = {}
                for case in cases:
                    source = case["id"].split(":")
                    if (source[1] if source[0] == "benchbase" else source[0]) == group:
                        rows.append(check_case(conn, type_names, binary, schema_file, case))
    if Counter(row["id"] for row in rows) != Counter(case["id"] for case in cases):
        raise ValueError("Missing application statements")
    counts = Counter(row.get("contract",row["native"])["status"] for row in rows)
    comparison = Counter(row["descriptor_matches"] for row in rows if "descriptor_matches" in row)
    report = {"version": version, "binary_sha256": binary_hash, "schema_inputs": registry,
              "checker_sha256": digest(Path(__file__).read_bytes()),
              "table_namespace_reader_sha256": digest(Path(__file__).with_name("table_creation_catalog.py").read_bytes()),
              "index_inference_reader_sha256": digest(Path(__file__).with_name("application_index_catalog.py").read_bytes()),
              "system_catalog_reader_sha256": digest(Path(__file__).with_name("application_system_catalog.py").read_bytes()),
              "method": "libpq Parse and Describe, nullable server-inferred parameters, application schema and registered information_schema metadata",
              "fixture_sha256": {p.name: digest(p.read_bytes()) for p in fixture_paths},
              "catalog_sha256": catalog_digests, "counts": dict(counts), "matching_descriptors": comparison[True],
              "different_descriptors": comparison[False], "results": rows}
    args.report_json.parent.mkdir(parents=True, exist_ok=True)
    args.report_json.write_text(json.dumps(report, indent=2) + "\n")
    print(len(rows), dict(counts), "descriptors", dict(comparison))
    if comparison[False]:
        raise SystemExit("One or more certified output descriptors differ from PostgreSQL")


if __name__ == "__main__":
    main()
