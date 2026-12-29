#!/usr/bin/env python3
"""Replay the 49 previously deferred statement pairs and verify their catalog effects.

The native inputs are frozen by digest. Both spellings run in a private,
fresh cluster with forced rollback and no prepared statements at entry.
"""
from collections import Counter
import csv
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_cli_literal_contexts import RANGE_LOOKUP
from check_domain_production_pairs_cli import typed
from check_initial_control_tables_cli import catalog
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

BASE = Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37/2026-12-27-catalog-rules"
NATIVE = "3c74e518269ff95d5a397c561b43d906c2e4b8861b299b521d3da1211af3578f"
RICH = {"tables": [dict(name="witness_1", columns=[dict(name="i", type="int")])]}
# Static reports already decided before these rules, including an application catalog.
RETAINED = {
    "fresh": {
        "sql": "f410d807d208e95e03a35241ec507ac7b47a71a80447df224f019da65a0f1f32",
        "canonical": "3a024e0cf5785cca7d1e866ebce1dae0c19ef2421a71f0457b156170099d7726"
    },
    "explicit": {
        "sql": "9daa96cdecb88a07f0f580dedb4bb689fa27e45d95447ce950050159834408f5",
        "canonical": "03ff2a10873962b1ca42d230b9efa1db6514debc8cb8b5c5b67d503780708650"
    },
    "application": {
        "sql": "0f37862d76a054275bff0b9079229bb5e02661cf884f1093e868696aa0522335",
        "canonical": "3a050fdc592cf9ee10ff0d4444b6547cba1e3a94f64dbf7de88e074c15560c5c"
    }
}

RULES = """
procedure-lookup procedure-lookup procedure-lookup subscription-lookup subscription-lookup
subscription-lookup copy-analysis installed-extension language-lookup language-lookup
input-type input-type internal-handler sql-utility publication-table serial serial view-source
io-handler guarded-function guarded-function target-order column-type execute-lookup
execute-lookup parameter-gap infer-parameter application-reset record-output record-output
overload search-object record-analysis record-analysis record-analysis record-analysis
record-analysis record-analysis catalog-descriptor record-output overload public-call
search-object record-output scalar-call trace-sort database-lookup catalog-descriptor derived-lock
""".split()
OIDS = dict(cstring=2275, name=19, oid=26, text=25, int32=23, **{"aclitem[]": 1034})


def reviewed():
    path = BASE / "remaining-native.json"
    require(digest(path) == NATIVE, "unreviewed SQL or native observations")
    witness = json.loads(path.read_bytes())
    index = BASE / "additional-comparison.tsv"
    require(digest(index) == witness["indexSha256"], "changed prior obligations")
    with index.open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    records = witness["records"]
    require(len(records) == len(rows) == len(RULES) == 49, "incomplete statement census")
    for row, record in zip(rows, records, strict=True):
        for key in ("sql", "canonical"):
            require(sha(record[key]) == row[key + "Sha256"] == record[key + "Sha256"], row)
    return rows, records


def native_routine(db):
    row, = db.execute("""SELECT jsonb_build_object(
        'schema', n.nspname, 'name', proname, 'owner', pg_get_userbyid(proowner),
        'args', proargtypes::oid[]::integer[], 'result', prorettype::int, 'language', prolang::int,
        'kind', prokind, 'source', prosrc, 'binary', probin, 'cost', procost, 'rows', prorows,
        'strict', proisstrict, 'parallelSafety', proparallel, 'volatility', provolatile,
        'securityDefiner', prosecdef, 'setResult', proretset, 'leakproof', proleakproof)
        FROM pg_proc JOIN pg_namespace n ON n.oid=pronamespace
        WHERE n.nspname='public'""").fetchall()
    return row[0]


def observe(db, sql, rule):
    import psycopg
    db.execute("DEALLOCATE ALL")
    try:
        with db.transaction(force_rollback=True):
            if rule == "copy-analysis":
                with db.cursor().copy(sql) as copy:
                    list(copy)
                raise AssertionError("SELECT * without a source unexpectedly copied")
            cursor = db.execute(sql)
            result = dict(state="00000", tag=cursor.statusmessage)
            effect = {}
            if cursor.description:
                rows = cursor.fetchall()
                result.update(output=[[col.name, col.type_code] for col in cursor.description], rows=len(rows))
                if rule == "trace-sort":
                    effect["values"] = [list(row) for row in rows]
            if rule == "serial":
                result["catalog"] = json.loads(json.dumps(catalog(db)))
            if rule == "infer-parameter":
                result["types"] = [list(row) for row in db.execute(
                    "SELECT parameter_types::text FROM pg_prepared_statements").fetchall()]
                test = db.execute("EXECUTE repeat_arg(17)")
                effect["columns"] = [[s.name, s.type_code] for s in test.description]
                require(test.fetchall() == [(17, "17")], "changed prepared statement outputs")
            if rule == "internal-handler":
                effect["registration"] = native_routine(db)
            if rule in ("io-handler", "application-reset"):
                name = "effective_io_concurrency" if rule == "io-handler" else "application_name"
                effect["value"] = db.execute("SELECT current_setting(%s)", (name,)).fetchone()[0]
            return result, effect
    except psycopg.Error as exc:
        require(exc.sqlstate is not None, exc)
        return dict(state=exc.sqlstate), {}


def native(bins, records):
    effects = []
    with local_cluster(bins) as db:
        require(db.info.server_version == 160015 and not any(catalog(db).values()), "wrong bootstrap")
        require(db.execute("""SELECT current_setting('application_name'),current_setting('trace_sort'),
            current_setting('effective_io_concurrency'),current_setting('check_function_bodies')""").fetchone()
                == ("", "off", "1", "on"), "unexpected session defaults")
        require(db.execute("SELECT min_val,max_val FROM pg_settings WHERE name='effective_io_concurrency'")
                .fetchone() == ("0", "1000"), "unexpected setting range")
        for record, rule in zip(records, RULES, strict=True):
            a, b = (observe(db, record[k], rule) for k in ("sql", "canonical"))
            require(a == b and a[0] == record["observation"], (rule, record["sql"], a, b, record["observation"]))
            effects.append(a[1])
        db.execute("DEALLOCATE ALL")
        require(not any(catalog(db).values()) and
                db.execute("SELECT count(*) FROM pg_proc WHERE pronamespace='public'::regnamespace")
                .fetchone() == (0,), "a registration escaped rollback")
    return effects


def columns(fields):
    return [[col["name"], OIDS[col["type"]]] for col in fields]


def decision(mode, rule, sql, row, result, seen, effect):
    state = seen["state"]
    valid = state == "00000"
    require(result["status"] == ("valid" if valid else "invalid") and result["externalConditions"], (sql, result))
    if valid:
        require(columns(result["outputColumns"]) == seen.get("output", []), (sql, seen, result))
    else:
        require(result["diagnostic"]["code"] == "postgresql." + state, (sql, seen, result))
    if rule == "overload" and mode == "fresh":
        require(result["refutation"] == "initial-call-resolution", result)
        return
    if rule == "public-call":
        # The daterange argument now converts before routine lookup.
        # Both stock environments reject the missing range_add_bounds.
        require(state == "42883" and row[mode + "Reason"] == "literal_input"
                and fingerprint(result) == RANGE_LOOKUP[mode], (sql, result))
        return
    if rule == "derived-lock":
        require(result["derivedLock"] and result["catalogUnchanged"], result)
        proof = {}
    else:
        proof, = [result[k] for k in ("contextCommand", "contextQuery", "contextSession", "contextRoutine",
                                      "standaloneCalls") if k in result]
        require(proof["rule"] == rule and proof["sqlstate"] == (None if valid else state), (sql, proof))
    prior = proof.get("priorDiagnostic", result.get("priorDiagnostic"))
    require(prior["code"] == row[mode + "Reason"], (sql, prior))
    if rule == "serial":
        data = seen["catalog"]
        table, = result["outputCatalog"]["tables"]
        col, = table["columns"]
        require(not result["catalogUnchanged"] and table["schema"] == proof["namespace"] == "public" and
                table["name"] == proof["table"] == data["columns"][0][0] and
                proof["columns"] == [col["name"]] == [data["columns"][0][2]] and
                col["type"] == "INTEGER" and data["columns"][0][3] == 23 and not col["nullable"] and
                proof["sequences"] == data["sequences"] and proof["sequences"][0] in col["default"], proof)
    elif rule == "infer-parameter":
        entry, = result["outputPreparedState"]["statements"]
        require(entry["sql"] == sql and entry["parameterTypes"] == [proof["parameterType"]] == ["INTEGER"] and
                seen["types"] == [["{integer}"]] and columns(entry["outputColumns"]) == effect["columns"] and
                result["inferredPosition"] == proof["position"] == 1, (entry, seen, effect))
    elif rule == "internal-handler":
        require(result["outputRoutine"] == effect["registration"] and proof["validator"] == 2246 and
                proof["argumentOids"] == [2281] and proof["resultOid"] == 269 and proof["handlerOid"] == 3,
                (result, effect))
    elif rule == "input-type":
        require(result["stage"] == "sql-creation" and proof["bodyChecked"] and proof["inputPosition"] == 1 and
                proof["inputType"] == "users" and proof["returnOid"] == 23 and "outputRoutine" not in result,
                (sql, result))
    elif rule == "sql-utility":
        require(proof["validator"] == 2248 and result["stage"] == "sql-creation", (sql, result))
    elif rule == "guarded-function":
        require(result["skipped"] and result["catalogUnchanged"], result)
    elif rule == "target-order":
        require(proof["firstOid"] == 3060 and proof["failedTarget"] == 2, proof)
    elif rule == "installed-extension":
        require(result["catalogUnchanged"] and result["initialAdministration"]["extension"]["installed"] == [],
                result)
    elif rule == "io-handler":
        require(proof["caught"] and proof["handledSqlstate"] == "22023" and
                proof["before"] == proof["current"] == proof["onCommit"] == proof["onRollback"] ==
                effect["value"] == "1" and result["stage"] == "plpgsql-first-use" and
                result["inlineCompilation"]["status"] == "valid", result)
    elif rule == "application-reset":
        require(result["commandTag"] == "RESET" and proof["current"] == effect["value"] == "", result)
    elif rule == "trace-sort":
        require(result["commandTag"] == "SHOW" and result["resultRows"] == effect["values"] == [["off"]], result)


def run(args, path):
    binary = args.binary
    before = digest(binary)
    rows, records = reviewed()
    effects = native(args.local_bin, records)
    changed, counts, checks = set(), {}, 0
    for mode, schema in (("fresh", None), ("explicit", {"tables": []}), ("application", RICH)):
        for kind in ("sql", "canonical"):
            inputs = [r[kind].removesuffix(";") for r in records]
            docs = typed(binary, path, inputs, schema)
            earlier, current = [], Counter()
            for i, (sql, row, record, item, rule, effect) in enumerate(
                    zip(inputs, rows, records, docs, RULES, effects, strict=True)):
                require(item["source"] == sql and fingerprint(item["ast"]) == row["astSha256"] and
                        item["canonical"] == record["canonical"], (kind, i, sql))
                result = item["static"]
                if mode == "application" or row[mode] != "unsupported":
                    if mode == "application" and rule == "public-call":
                        # This catalog may define the routine. Only the original
                        # argument obligation disappears from the frozen report.
                        require(result["status"] == "unsupported" and
                                result["diagnostic"] == dict(code="function_signature",
                                    message="User-defined functions and other built-ins require a separate signature profile"),
                                (sql, result))
                        result = dict(result, diagnostic=dict(code="literal_input",
                                      message="This spelling requires additional PostgreSQL type input rules"))
                    earlier.append(result)
                    continue
                decision(mode, rule, sql, row, result, record["observation"], effect)
                current[result["status"]] += 1
                changed.add(i)
                for tier in ("contract", "checked"):
                    direct = assurance(binary, record[kind], tier, path if schema else None)
                    expected = dict(result)
                    # The typed script interface attaches the inline compilation
                    # observation and strips the statement separator.
                    if rule == "io-handler":
                        expected.pop("inlineCompilation")
                    if rule == "infer-parameter" and kind == "canonical":
                        saved, = direct["outputPreparedState"]["statements"]
                        require(saved["sql"] == record[kind], saved)
                        saved["sql"] = sql
                    if tier == "checked":
                        expected.update(assurance="executable", status="checked" if result["status"] == "valid"
                                        else "rejected")
                        if expected["status"] == "checked":
                            expected.update(evidence="checker-acceptance", typePrecision="family")
                    require(direct == expected, (kind, mode, i, tier, direct, expected))
                    checks += 1
            require(fingerprint(earlier) == RETAINED[mode][kind], ("changed earlier decisions", mode, kind))
            require(counts.setdefault(mode, current) == current, (kind, counts, current))
    require(len(changed) == 49 and checks == 232 and counts["fresh"] == {"valid": 5, "invalid": 9} and
            counts["explicit"] == {"valid": 14, "invalid": 30} and before == digest(binary), counts)
    return dict(binarySha256=before, driverSha256=digest(Path(__file__)),
                postgresSha256=digest(args.local_bin / "postgres"), serverVersion=160015,
                nativeSha256=NATIVE, effectsSha256=fingerprint(effects), pairs=len(changed),
                resolved=counts, assuranceChecks=checks, retained=RETAINED)


if __name__ == "__main__":
    options = arguments()
    with TemporaryDirectory(prefix="sqlean-statement-contexts-") as folder:
        report = run(options, Path(folder) / "schema.json")
    if options.report_json:
        options.report_json.parent.mkdir(parents=True, exist_ok=True)
        options.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("49 PostgreSQL statement pairs", report["resolved"], report["assuranceChecks"], "assurance checks")
