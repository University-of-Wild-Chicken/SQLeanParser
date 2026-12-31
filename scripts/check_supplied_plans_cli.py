#!/usr/bin/env python3
"""Compare mixed information_schema reads, plan formats and call lookup with PostgreSQL Parse/Describe."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import describe
from check_sql_polymorphic_families_cli import assurance


TABLES = [dict(name="items", columns=[dict(name="n", type="bigint", nullable=True)])]
FORMATS = {"JSON": ("json", 114), "XML": ("xml", 142), "TEXT": ("text", 25), "YAML": ("text", 25)}
DOMAIN = "information_schema.sql_identifier"
PROFILE = "sqlean-pg16-initial-relations-v0.1"


def cases(closed):
    for kind in ("INNER", "LEFT", "RIGHT", "FULL"):
        for view in ("tables", "column_udt_usage"):
            q = (f"SELECT v.table_name, v.table_catalog AS db FROM items i {kind} JOIN "
                 f"information_schema.{view} v ON NULL")
            yield q, "domain", "00000"
            yield "EXPLAIN (VERBOSE, COSTS OFF) " + q, "TEXT", "00000"
        sql = f"EXPLAIN (COSTS OFF) SELECT i.n FROM items i {kind} JOIN missing(1) f ON true"
        yield sql, "missing" if closed else "open", "42883"
    for fmt in FORMATS:
        yield (f"EXPLAIN (FORMAT {fmt}) SELECT * FROM items i, LATERAL (VALUES (i.*::items)) s",
               fmt, "00000")
    yield "SELECT * FROM items LIMIT my_limit(2)", "missing" if closed else "open", "42883"


def verify(sql, expected, answer, contract, checked):
    detail = sql, answer, contract, checked
    if expected == "open":
        require(contract["status"] == "unsupported" and "outputColumns" not in contract
                and checked["status"] in ("unsupported", "rejected"), detail)
        return
    if expected == "missing":
        require(contract["status"] == "invalid" and checked["status"] == "rejected", detail)
        for result in (contract, checked):
            require(result["diagnostic"]["code"] == "postgresql.42883" and result["externalConditions"]
                    and result["evidence"] == "none" and "outputColumns" not in result, detail)
        return
    require(contract["status"] == "valid" and contract["evidence"] == "declarative-derivation"
            and contract["typePrecision"] == "exact" and checked["status"] == "checked"
            and checked["evidence"] == "checker-acceptance", detail)
    if expected == "domain":
        columns = [dict(name=n, type="name", nullable=True) for n in ("table_name", "db")]
        require(answer[1] == [[c["name"], 19, -1] for c in columns], detail)
        for result in (contract, checked):
            require(result["profile"] == PROFILE and result["sqlOutputTypes"] == [DOMAIN, DOMAIN], detail)
    else:
        typename, oid = FORMATS[expected]
        columns = [dict(name="QUERY PLAN", type=typename, nullable=False)]
        require(answer[1] == [["QUERY PLAN", oid, -1]], detail)
        for result in (contract, checked):
            child = PROFILE if "information_schema" in sql else "sqlean-pg16-supplied-composite-scopes-v0.1"
            require(result["explainedProfile"] == child and result["profile"] == "sqlean-pg16-explain-v0.1"
                    and result["outputCollations"] == ["default" if oid == 25 else None], detail)
    for result in (contract, checked):
        require(result["outputColumns"] == columns and result["catalogUnchanged"], detail)


def run(args, path):
    rows, counts = [], Counter()
    binary, server = digest(args.binary), digest(args.local_bin / "postgres")
    with local_cluster(args.local_bin) as db:
        db.execute("CREATE TABLE items(n bigint)")
        for closed in (False, True):
            schema = dict(tables=TABLES)
            if closed:
                schema["routineRegistry"] = dict(searchPath=["public"], definitions=[])
            path.write_text(json.dumps(schema))
            inputs = list(cases(closed))
            parsed = typed(args.binary, path, [sql for sql, _, _ in inputs])
            rendered = typed(args.binary, path, [r["canonical"] for r in parsed])
            for (sql, expected, state), item, back in zip(inputs, parsed, rendered, strict=True):
                forms = [sql, item["canonical"]]
                require(all(item[k] == back[k] for k in ("canonical", "ast", "static")), forms)
                native = [describe(db, form) for form in forms]
                replies = [[assurance(args.binary, form, tier, path) for tier in ("contract", "checked")]
                           for form in forms]
                require(native[0] == native[1] and native[0][0] == state and replies[0] == replies[1]
                        and replies[0][0] == item["static"], (forms, state, native, replies))
                verify(sql, expected, native[0], *replies[0])
                rows.append([schema, forms, item["ast"], native[0], replies[0]])
                counts[item["static"]["status"]] += 1
    require(counts == dict(valid=40, invalid=5, unsupported=5), counts)
    require(binary == digest(args.binary) and server == digest(args.local_bin / "postgres"), "changed executable")
    return dict(binarySha256=binary, postgresSha256=server, serverVersion=160015,
                driverSha256=digest(Path(__file__)), counts=counts, contexts=len(rows),
                nativeChecks=2 * len(rows), typedChecks=2 * len(rows), directAssuranceChecks=4 * len(rows),
                observationsSha256=fingerprint(rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(args, Path(tmp) / "inventory.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["counts"])


if __name__ == "__main__":
    main()
