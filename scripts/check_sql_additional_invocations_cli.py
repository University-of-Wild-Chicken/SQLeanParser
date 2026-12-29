#!/usr/bin/env python3
"""Compare wider and mixed polymorphic body instantiations with PostgreSQL 16.15."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from plpgsql_body_context import stock_obligation
from sql_family_context import invocation
from check_sql_polymorphic_projection_cli import check_body, family_body
from check_assurance_cli import EXIT_CODES, invoke
from check_initial_pl_bodies_cli import POLYMORPHIC, expected_receipt
from check_plpgsql_polymorphic_entry_cli import UNIVERSAL, check_return
from check_polymorphic_source_calls import (
    COHORT, COMMIT, EXE, RECORD, SOURCES, TYPES, canon, canonical, connection, contract,
    digest, encoded, invocation_context, population, require, sql_identifier,
)


ENUM = "public.wide_witness_enum"
VALUES = {
    "integer": "3", "integer[]": "ARRAY[4,5]", "boolean": "TRUE", "text": "'sep'",
    "smallint": "-7", "smallint[]": "ARRAY[-4,5]",
    "bigint": "5000000003", "bigint[]": "ARRAY[5000000004,5000000005]",
    "int8range": "int8range(5000000002,5000000007)",
    "int8multirange": "int8multirange(int8range(5000000002,5000000004),int8range(5000000005,5000000007))",
    "numeric": "3.25", "numeric[]": "ARRAY[4.125,5.75]",
    "numrange": "numrange(2.125,7.75,'(]')",
    "nummultirange": "nummultirange(numrange(2.125,4.25,'(]'),numrange(5.5,7.75,'[)'))",
    ENUM: "'purple'",
}
WIDE = {**TYPES, 3500: ENUM, 2283: "bigint", 2277: "bigint[]", 3831: "int8range", 4537: "int8multirange",
        5077: "bigint", 5079: "bigint", 5078: "bigint[]", 5080: "int8range", 4538: "int8multirange"}
DECIMAL = {**WIDE, 2283: "numeric", 2277: "numeric[]", 3831: "numrange", 4537: "nummultirange",
           5077: "numeric", 5079: "numeric", 5078: "numeric[]", 5080: "numrange", 4538: "nummultirange"}
# Bind the complete ordered observations, including source identity, actual
# argument types, declared OUT columns, native descriptors and raw field data.
EXPECTED = "d37bc7d5a09c0a6ba695fd02f77101725cabb0a8cf2cbdc6ba9434e6e2f9172d"


def contexts(oids):
    yield "wide", [WIDE[o] for o in oids], WIDE
    if 3500 in oids:
        return
    yield "decimal", [DECIMAL[o] for o in oids], DECIMAL
    # The first compatible element (or array) can widen to the other
    # compatible argument's type. Keep the independent anyelement family wide.
    flexible = [i for i, o in enumerate(oids) if o in (5077, 5078, 5079)]
    if flexible and len(flexible) + sum(o in (5080, 4538) for o in oids) > 1:
        types = [DECIMAL[o] if o in (5077, 5078, 5079, 5080, 4538) else WIDE[o] for o in oids]
        first = flexible[0]
        types[first] = "smallint[]" if oids[first] == 5078 else "smallint"
        yield "mixed", types, {**DECIMAL, 2283: "bigint", 2277: "bigint[]"}


def schema_for(proc, types):
    context = invocation_context(proc["name"], types)
    if proc["name"] == "array_to_set":
        context["plpgsqlExpectedRecord"] = [RECORD[0], dict(RECORD[1], type=types[0].removesuffix("[]"))]
    if ENUM in types:
        context["typeCatalog"] = {
            "searchPath": ["pg_catalog", "public"], "relations": [],
            "enums": [{"schema": "public", "name": ENUM.split(".")[1], "labels": ["amber", "purple"]}],
        }
    return context


def command(proc, types):
    target = ".".join(sql_identifier(proc[k]) for k in ("schema", "name"))
    actual = [f"({VALUES[t]})::{t}" for t in types]
    if proc["name"] == "unnest2":
        t, = types
        actual = [f"ARRAY[{VALUES[t]}, {VALUES[t]}]::{t}"]
    layout = proc.get("parameterLayout", {})
    if layout.get("variadic"):
        require(layout["modes"][-1] == "v" and types[-1].endswith("[]"), proc)
        actual[-1] = "VARIADIC " + actual[-1]
    if proc["kind"] == "p":
        inputs = iter(actual)
        args = ["NULL" if m == "o" else next(inputs) for m in layout.get("modes", ["i"] * len(actual))]
        require(next(inputs, None) is None, proc)
        return f"CALL {target}({', '.join(args)})"
    descriptor = ""
    if proc["name"] == "array_to_set":
        descriptor = f' AS a("index" integer, "value" {types[0].removesuffix("[]")})'
    return f"SELECT * FROM {target}({', '.join(actual)}){descriptor}"


def native_result(conn, sql, proc, types, outputs, mapping):
    with conn.transaction(force_rollback=True):
        conn.execute("SET LOCAL statement_timeout = '5s'")
        if ENUM in types:
            conn.execute(f"CREATE TYPE {ENUM} AS ENUM ('amber', 'purple')")
        conn.execute(sql, prepare=False)
        cursor = conn.execute(command(proc, types), prepare=False)
        # Read text-format values directly so decimal scale, range boundaries,
        # arrays, NULL and the complete CALL row remain observable.
        result = cursor.pgresult
        fields = [[col.name, conn.execute("SELECT format_type(%s::oid,NULL)", (col.type_code,)).fetchone()[0]]
                  for col in (cursor.description or [])]
        values = [[None if (v := result.get_value(i, j)) is None else v.decode()
                   for j in range(result.nfields)] for i in range(result.ntuples)]
        if outputs:
            names = {"int32": "integer", "bool": "boolean"}
            require(fields == [[c["name"], names.get(c["type"], c["type"])] for c in outputs],
                    (sql, types, fields, outputs))
        elif proc["kind"] == "p":
            require(not fields and not values, (proc, fields, values))
        else:
            require(len(fields) == 1 and fields[0][1] == mapping[proc["result"]], (sql, types, fields))
        return {"fields": fields, "rows": values}


def replay(conn, row, lang, schema):
    from check_plpgsql_creation_actions_cli import check_registration

    proc = row["creationContracts"]["source"]["matchedProcRow"]
    other = row["creationContracts"]["canonical"]["matchedProcRow"]
    require({**proc, "source": other["source"]} == other, "changed routine identity")
    sql = (SOURCES / row["source"]).read_text()[row["startChar"]:row["endChar"]]
    require(digest(sql.encode()) == row["sqlSha256"], "changed source")
    rendered = canonical(sql) if lang == "sql" else canon(EXE, sql)
    require(digest(rendered.encode()) == row.get("nativeDefinition", row)["canonicalSha256"], "changed rendering")
    # Check registration separately from the actual invocation types.
    # With no snapshot the initial catalog supplies specific PL/pgSQL calls.
    schema.write_text('{"tables":[]}')
    for spelling in (sql, rendered):
        for tier in ("contract", "checked"):
            result = invoke(["--assurance", tier], stdin=spelling)
            answer = json.loads(result.stdout)
            if lang == "plpgsql":
                key = row["sqlSha256"]
                status, evidence = (("valid", "declarative-derivation") if tier == "contract"
                                    else ("checked", "checker-acceptance"))
                require(key in POLYMORPHIC and row["initialBodyReplay"] == expected_receipt(key)
                        and result.returncode == EXIT_CODES[status] and answer["status"] == status
                        and answer["evidence"] == evidence and answer["stage"] == "plpgsql-body"
                        and answer["creationAssurance"]["status"] == status
                        and answer["externalConditions"] == row["initialBodyContract"]["source"]["externalConditions"]
                        and expected_receipt(key)["condition"] in answer["externalConditions"],
                        ("changed initial PL invocation", key, tier, answer))
            else:
                require("familyContext" in answer and result.returncode == EXIT_CODES[answer["status"]], answer)
                answer = invocation(answer)
                require(answer["status"] == "unsupported"
                        and answer["diagnostic"]["code"] == "routine_polymorphic_invocation",
                        ("changed initial SQL invocation", row["source"], row["line"], tier, answer))
            result = invoke(["--assurance", tier, "--schema", str(schema)], stdin=spelling)
            answer = json.loads(result.stdout)
            if lang == "sql" and (ops := family_body(row["initialPolymorphicFamily"]["source"])):
                check_body(answer, tier, ops)
                require(result.returncode == EXIT_CODES[answer["status"]], answer)
            elif lang == "plpgsql" and key in UNIVERSAL:
                proof = check_return(key, answer, tier)
                check_registration(EXE, schema, spelling, answer["creationAssurance"])
                require(result.returncode == EXIT_CODES[status] and
                        proof == row["emptyCatalogContract"]["polymorphicReturn"], (key, answer))
            elif lang == "plpgsql":
                pending = stock_obligation(spelling, answer, "call")
                require(result.returncode == EXIT_CODES[status] and answer["status"] == status and
                        answer["bodyContext"] == row["emptyCatalogContract"]["bodyContext"] and
                        pending["diagnostic"]["code"] == "routine_polymorphic_invocation",
                        ("changed compact PL first use", key, tier, answer))
            else:
                require(result.returncode == EXIT_CODES["unsupported"] and answer["status"] == "unsupported"
                        and answer["diagnostic"]["code"] == "routine_polymorphic_invocation",
                        ("changed empty invocation", row["source"], row["line"], tier, answer))
    seen = {tuple(TYPES[o] for o in proc["args"])}
    for family, types, mapping in contexts(proc["args"]):
        require(tuple(types) not in seen, "duplicate concrete argument vector")
        seen.add(tuple(types))
        schema.write_text(json.dumps(schema_for(proc, types)))
        verdict = contract(sql, schema)
        require(verdict == contract(rendered, schema), (sql, types, verdict))
        observed = [native_result(conn, form, proc, types, verdict["outputs"], mapping) for form in (sql, rendered)]
        require(observed[0] == observed[1], (sql, types, observed))
        yield {"language": lang, "source": row["source"], "line": row["line"], "sqlSha256": row["sqlSha256"],
               "family": family, "types": types, "outputs": verdict["outputs"], **observed[0]}


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--reports", type=Path, default=Path(".lake"))
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    binary = digest(EXE.read_bytes())
    server = digest((args.local_bin / "postgres").read_bytes())
    cases, hashes = [], {}
    with connection(args) as pg, TemporaryDirectory() as directory, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres", autocommit=True) as conn:
        require(conn.info.server_version == 160015, "PostgreSQL version changed")
        for lang in COHORT:
            path = args.reports / f"{lang}-source-bodies.json"
            data = path.read_bytes()
            hashes[path] = digest(data)
            report = json.loads(data)
            native = report["definitionReplay" if lang == "sql" else "nativeDefinitionReplay"]
            require(report["binarySha256"] == binary and native["postgresSha256"] == server
                    and report["postgresCommit"] == COMMIT, "mixed invocation inputs")
            for row in population(report, lang):
                cases.extend(replay(conn, row, lang, Path(directory)/"schema.json"))
    counts = Counter(c["language"] + "/" + c["family"] for c in cases)
    require(digest(EXE.read_bytes()) == binary and digest((args.local_bin / "postgres").read_bytes()) == server
            and all(digest(path.read_bytes()) == value for path, value in hashes.items()), "inputs changed")
    require(counts == {"sql/wide": 90, "sql/decimal": 90, "sql/mixed": 18,
                       "plpgsql/wide": 18, "plpgsql/decimal": 17, "plpgsql/mixed": 4}, counts)
    require(digest(encoded(cases)) == EXPECTED, ("changed invocation receipts", counts, digest(encoded(cases))))
    if args.report_json is not None:
        require(args.report_json.resolve() not in {p.resolve() for p in hashes}, "refusing to overwrite input")
        report = {"parserSha256": binary, "postgresSha256": server, "postgresCommit": COMMIT,
                  "serverVersion": 160015, "inputsSha256": {p.name: d for p, d in hashes.items()},
                  "counts": counts, "receiptsSha256": digest(encoded(cases)), "calls": cases}
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(f"PostgreSQL 16.15 matched {len(cases)} additional paired calls at both assurance tiers", dict(counts))
    print("Receipt SHA256", EXPECTED, "parser", binary, "postgres", server)


if __name__ == "__main__":
    main()
