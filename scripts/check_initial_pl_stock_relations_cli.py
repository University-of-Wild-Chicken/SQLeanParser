#!/usr/bin/env python3
"""Check stock PL/pgSQL bindings against Parse/Describe. Do not call a body or execute its SQL."""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
from check_initial_routine_options_cli import assurance, fingerprint, typed
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from extract_statement_corpus import statement_spans


# Source digest, canonical digest without final terminator, source locations,
# resolved relation, inferred rule and remaining missing relation if any.
SOURCES = ROOT / "fixtures/statement_families/sources/postgres"
BLOCK = "sqlean-pg16-plpgsql-block-v0.1"
ROUTINE = "sqlean-pg16-routine-body-v0.1"
REVIEWED = {
    "0d616077dae1482f4f2d03ec7bd9522e83b8f6a73bf5e27c716373b490c5accc": (
        "c6bec9964a41d31f394fb7275e388f56929511eb62a7f283cd09a4118a9dd7fe",
        "contrib/postgres_fdw/sql/postgres_fdw.sql", [3297, 3310], "pg_catalog.pg_stat_activity", "perform", None),
    "c6b4e7dfcbc90a883343f9582596f957bfb22921a4c04330856a854114184b81": (
        "014cfa3714605065829603f467e1f7768e116a4e4f854ec10129445d277f5ba0",
        "src/test/modules/worker_spi/sql/worker_spi.sql", [4], "information_schema.tables", "loop-assignment", None),
    "93647451c78b74d7bab3a1dd0870f899f62e125ac0433efceeb3c841dd51aa45": (
        "022e6faa1b62e778731745068ac63c22672d83a0a58cf3bda9bff71b1eb94bcd",
        "src/test/regress/sql/event_trigger.sql", [218], "pg_catalog.pg_tables", "guarded-join", "undroppable_objs"),
    "083efe0043e8dd39b53aa63b6fe3d242735c3aa5529518f0026ff0722a5743de": (
        "8307a0e59732c4017600da002e66ac8d5cf0945b2c6ab413758443fb34785ded",
        "src/test/regress/sql/fast_default.sql", [36], "pg_catalog.pg_class", "event-into", None),
    "a147ae61ca63ad27cde15739e0213c2b0a4c5615c67fe1dff45fd06c405cfd2c": (
        "ac9ae508fb4e38ec070c6386eed730d9f8050a6658146667a36120019675febc",
        "src/test/regress/sql/stats_ext.sql", [231], "pg_catalog.pg_class", "declaration-default", "tststats.t"),
}
NAMED = {k for k, v in REVIEWED.items() if v[4] in ("event-into", "guarded-join")}


def digest(s):
    return sha256(s.encode()).hexdigest()


def check_body(key, prior, current):
    _, _, _, rel, rule, missing = REVIEWED[key]
    previous = {"code": "relation_binding", "message": f"Relation '{rel.split('.')[1]}' must resolve to exactly one catalog entry"}
    require(prior["status"] == "invalid" and prior["diagnostic"] == previous and prior["evidence"] == "none"
            and prior["profile"] == current["profile"] == (ROUTINE if key in NAMED else BLOCK)
            and prior.get("stage") == current.get("stage") == ("plpgsql-body" if key in NAMED else None)
            and "stockRelation" not in prior, ("lost prior empty-catalog answer", key))
    require(current["status"] == ("invalid" if missing else "valid") and
            current["evidence"] == ("none" if missing else "declarative-derivation") and
            current.get("diagnostic") == ({"code": "postgresql.42P01",
                "message": f"Relation '{missing}' does not exist"} if missing else None) and
            len(current["externalConditions"]) == 2 and current["stockRelation"] == {
                "stage": "static-binding", "rule": rule, "relation": rel, "missingRelation": missing,
                "explicitEmptyDiagnostic": previous}, ("wrong resolved body", key, current))


def validate(rows):
    """Pin all occurrences, preserving the compiler results and excluding first use."""
    seen = Counter()
    counts = Counter()
    for row in rows:
        key, reports = row["sqlSha256"], row["initialBodyContract"]
        if key not in REVIEWED:
            require(all("stockRelation" not in r for r in reports.values()), ("extra stock result", key))
            continue
        canonical, path, lines, _, _, _ = REVIEWED[key]
        obs = row["nativeDefinition"]
        stage = "create" if key in NAMED else "compileInline"
        entries = row["creationContracts" if key in NAMED else "inlineCompilation"]
        require(row["source"] == path and row["line"] in lines and
                obs["canonicalSha256"] == canonical and obs["stage"] == stage and
                obs["sourceSqlstate"] == obs["canonicalSqlstate"] == "00000" and
                entries["source"]["status"] == entries["canonical"]["status"] == "valid" and
                "initialBodyReplay" not in row and "initialInlineRejection" not in row and
                reports["source"] == reports["canonical"], ("unmatched stock binding", key))
        for report in reports.values():
            check_body(key, row["emptyCatalogContract"], report)
            if key in NAMED:
                require(report["creationAssurance"] == {"stage": "plpgsql-creation", "status": "valid"},
                        ("lost prior registration", key))
        seen[key, row["line"]] += 1
        counts["invalid/" + reports["source"]["status"]] += 1
    require(seen == {(k, n): 1 for k, v in REVIEWED.items() for n in v[2]}, "changed stock PL source population")
    return {"distinctStatements": len(REVIEWED), "occurrences": len(seen), "transitions": dict(counts)}


def grammar_corrections(records):
    """Reclassifications of prior DO errors have separate static (non-execution) evidence."""
    selected = {k: r for k, r in records if k in REVIEWED and k not in NAMED}
    if not selected:
        return {}
    require(selected.keys() == REVIEWED.keys() - NAMED, "missing stock DO correction")
    for k, row in selected.items():
        canonical, path, lines, _, _, missing = REVIEWED[k]
        expected = {"status": "invalid", "profile": BLOCK, "code": "postgresql.42P01"} if missing else {
                    "status": "valid", "profile": BLOCK}
        require(row["nativeNodeOrState"] == "DoStmt" and row["status"] == "typed" and
                row["canonical"].endswith(";") and digest(row["canonical"][:-1]) == canonical and
                sorted((p, n) for p, n, *_ in row["locations"]) == [(path, n) for n in lines] and
                row["emptyCatalogContract"] == expected, ("changed stock DO correction", k))
    return {k: "invalid" for k in selected}


# These SQL projections are compared structurally with the corresponding PL
# children before using the extended protocol, even for the volatile routines.
QUERIES = (
    ("SELECT pg_terminate_backend(pid, 180000) FROM pg_stat_activity WHERE application_name = 'fdw_retry_check'",
     [["pg_terminate_backend", "boolean"]]),
    ("SELECT table_name IS NOT NULL FROM information_schema.tables WHERE table_schema='schema4' AND table_name='counted'",
     [["?column?", "boolean"]]),
    ("SELECT 1 FROM pg_tables WHERE tablename = 'undroppable_objs'", [["?column?", "integer"]]),
    ("SELECT relnamespace::regnamespace::text FROM pg_class WHERE oid = pg_event_trigger_table_rewrite_oid()",
     [["relnamespace", "text"]]),
    ("SELECT reltoastrelid::regclass FROM pg_class WHERE oid = 'tststats.t'::regclass", None),
    ("SELECT * FROM pg_event_trigger_dropped_objects() JOIN undroppable_objs USING (object_type,object_identity)", None),
    ("SELECT pg_sleep(0.1)", [["pg_sleep", "void"]]),
    ("SELECT pg_event_trigger_table_rewrite_oid()::regclass,pg_event_trigger_table_rewrite_reason()",
     [["pg_event_trigger_table_rewrite_oid", "regclass"], ["pg_event_trigger_table_rewrite_reason", "integer"]]),
)
PAIRS = "19a1b1fcd6f402bc2331560e952cc97cc11e0abd87b7b1593f95d452f3ce3858"


def controls(binary):
    queries, pairs = [], []
    for sql, _ in QUERIES:
        item = typed(binary, sql)
        printed = item["canonical"]
        require(typed(binary, printed)["ast"] == item["ast"], ("query rendering changed", sql))
        queries.append(item["ast"]["query"]["query"])
        pairs.append((sql, printed))
    require(fingerprint(pairs) == PAIRS, "changed embedded query control cohort")
    return queries, pairs


def compare_children(queries, ast):
    activity, poll, probe, rewrite, decl, join, delay, notice = queries
    f = ast["perform"]["doBlock"]["body"]
    w = ast["loop-assignment"]["doBlock"]["body"]["body"]["body"]
    g = ast["guarded-join"]["routine"]["definition"]["body"]["plpgsql"]["block"]["body"]
    t = ast["event-into"]["routine"]["definition"]["body"]["plpgsql"]["block"]["body"]
    d = ast["declaration-default"]["doBlock"]["body"]["declarations"][0]["specified"]["initial"]
    require([f["query"], w["query"], g["query"], t["query"], d["query"], g["next"]["next"]["query"]]
            == [activity, poll, probe, rewrite, decl, join], "changed embedded query")
    require(w["next"]["next"]["value"] == delay["body"]["select"]["items"][0]["expr"] and
            t["next"]["yes"]["args"] == [i["expr"] for i in notice["body"]["select"]["items"]],
            "changed expression child")


def native(args, pairs):
    import psycopg
    from audit_application_contracts import observe
    with connection(args) as pg, psycopg.connect(host=pg[pg.index("-h")+1], user="sqlean_test", dbname="postgres",
            options="-c default_transaction_read_only=on", autocommit=True) as conn:
        require(conn.info.server_version == 160015, "requires PostgreSQL 16.15")
        cache = {}
        for pair, (_, columns) in zip(pairs, QUERIES, strict=True):
            expected = ({"status": "described", "parameters": [], "columns": columns} if columns else
                        {"status": "prepare_error", "sqlstate": "42P01"})
            if columns and columns[0][1] == "regclass":
                expected["catalog_types"] = {"0": {"name": "regclass", "schema": "pg_catalog", "array": False}}
            for query in pair:
                result = observe(conn, query, cache)
                require(result == expected, (query, result))


def sources():
    for key, (_, path, lines, *_) in REVIEWED.items():
        contents = (SOURCES / path).read_text()
        forms = [(1 + contents.count("\n", 0, a), contents[a:b]) for a, b in statement_spans(contents)
                 if digest(contents[a:b]) == key]
        require([n for n, _ in forms] == lines, ("changed stock PL source positions", path))
        yield key, forms[0][1]


def cli(binary, key, source, empty):
    canonical, _, _, _, _, _ = REVIEWED[key]
    item = typed(binary, source)
    printed = item["canonical"]
    require(printed.endswith(";") and digest(printed[:-1]) == canonical, ("changed PL renderer", source))
    for sql in (source, printed):
        parsed = typed(binary, sql)
        require(parsed["ast"] == item["ast"] and parsed["canonical"] == printed, ("changed AST", key))
        script = parsed["static"].copy()
        initial = assurance(binary, sql, "contract")
        checked = assurance(binary, sql, "checked")
        prior = assurance(binary, sql, "contract", empty)
        check_body(key, prior, initial)
        require(checked["status"] == ("checked" if initial["status"] == "valid" else "rejected") and
                all(checked.get(k) == initial.get(k) for k in ("diagnostic", "externalConditions", "stockRelation")),
                ("assurance disagreement", sql))
        if key in NAMED:
            body = script.pop("bodyAssurance")
            require(script["status"] == "valid" and script == initial.pop("creationAssurance") and body == initial,
                    ("registration changed", key))
        else:
            require(script.pop("inlineCompilation")["status"] == "valid" and script == initial and
                    "catalogUnchanged" not in script, ("inline changed", key))
    return item["ast"]


def mutations(binary, inputs):
    for rule, pattern, replacement in (
            ("perform", "pid,", "datname,"),
            ("perform", "pg_stat_activity", "public.pg_stat_activity"),
            ("perform", "pg_terminate_backend", "other_func"),
            ("loop-assignment", "visible bool", "visible int"),
            ("loop-assignment", "loops + 1", "loops - 1"),
            ("loop-assignment", "information_schema.tables", "public.tables"),
            ("guarded-join", "IF NOT FOUND", "IF FOUND"),
            ("guarded-join", "JOIN\n\t\t\tundroppable_objs", "JOIN pg_class"),
            ("event-into", "this_schema text", "this_schema int"),
            ("event-into", "RETURNS event_trigger", "RETURNS trigger"),
            ("declaration-default", "tststats.t", "pg_class"),
            ("declaration-default", "relname text", "relname integer")):
        source = inputs[rule]
        require(source.count(pattern) == 1, (rule, pattern))
        changed = source.replace(pattern, replacement)
        for sql in (changed, typed(binary, changed)["canonical"]):
            for tier in ("contract", "checked"):
                require("stockRelation" not in assurance(binary, sql, tier), ("unsafe expansion", sql, tier))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True, type=Path)
    parser.add_argument("--binary", default=EXE, type=Path)
    args = parser.parse_args()
    queries, pairs = controls(args.binary)
    inputs, ast = {}, {}
    with TemporaryDirectory() as tmp:
        empty = Path(tmp) / "explicit.json"
        empty.write_text('{"tables":[]}')
        for key, source in sources():
            rule = REVIEWED[key][4]
            inputs[rule] = source
            ast[rule] = cli(args.binary, key, source, empty)
        compare_children(queries, ast)
        mutations(args.binary, inputs)
    native(args, pairs)
    print("Stock PL/pgSQL static bindings passed for six source locations and eight SQL children in both forms.")


if __name__ == "__main__":
    main()
