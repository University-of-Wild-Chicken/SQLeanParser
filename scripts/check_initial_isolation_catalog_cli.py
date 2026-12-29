#!/usr/bin/env python3
"""Compare independent catalog decisions with a private PostgreSQL 16.15 cluster.

Only reviewed source/rendering pairs are executed. Each comparison rolls
back, including nested EXPLAIN ANALYZE. No caller-supplied SQL is evaluated.
"""

import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_postgresql_isolation_statements import inventory
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import assurance
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest


CASES = [
    ("eval-plan-qual", 1, "generated"),
    ("intra-grant-inplace-db", 10, "subquery"),
    ("intra-grant-inplace", 15, "regclass"),
    ("intra-grant-inplace", 16, "regclass"),
    ("intra-grant-inplace", 18, "revoke"),
    ("intra-grant-inplace", 20, "regclass"),
    ("serializable-parallel-2", 1, "series"),
    ("serializable-parallel-3", 1, "series"),
    ("tablespace-dependency-locking", 22, "skip-rename"),
    ("tablespace-dependency-locking", 26, "execute-create-table"),
    ("vacuum-no-cleanup-lock", 1, "series"),
    ("eval-plan-qual-trigger", 2, "compare"),
    ("eval-plan-qual", 29, "compare"),
    ("horizons", 1, "strictJson"),
    ("temp-schema-cleanup", 2, "discard"),
]
REVIEWED = "ea9bf4f2341619e27a7677da27b54c6094a65c142e39c538a581dfb3e642c096"
DYNAMIC = ("compare", "strictJson", "discard")
BLOCKS = ("revoke", "skip-rename", "execute-create-table")
MISSING = {"regclass": "intra_grant_inplace", "subquery": "frozen_witness"}
OIDS = {"text": 25, "numeric": 1700, "int4": 23, "name": 19}
COLLATIONS = {None: 0, "default": 100, "C": 950}


def calls(db, rule):
    if rule == "compare":
        values = db.execute("""SELECT noisy_oper('a', 'x'::text, '=', 'x'),
            noisy_oper('b','k'::text,'<>','k'), noisy_oper('c', 200.10, '>', 200.0),
            noisy_oper('d',NULL::int, '<=', 12)""").fetchone()
        require(values == (True, False, True, None), values)
        return list(values)
    if rule == "strictJson":
        db.execute("CREATE TABLE horizons_tst(data int UNIQUE)")
        db.execute("INSERT INTO horizons_tst VALUES (1),(2)")
        result, = db.execute("""SELECT explain_json(
            'EXPLAIN (FORMAT json, BUFFERS, ANALYZE) SELECT * FROM horizons_tst ORDER BY data')""").fetchone()
        require(len(result) == 1 and result[0]["Plan"]["Actual Rows"] == 2, result)
        return ["json", len(result)]
    if rule == "discard":
        require(db.execute("SELECT exec('SELECT 1'),exec('SELECT 1,2 WHERE false')").statusmessage
                == "SELECT 1", rule)
        return ["void"]


def native(db, sql, rule, messages):
    import psycopg
    messages.clear()
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            require(rule not in MISSING, (sql, rule))
            observed = {"state": "00000"}
            if rule in DYNAMIC:
                observed["calls"] = calls(db, rule)
            elif rule in BLOCKS:
                expected = {"revoke": ["WARNING"], "skip-rename": [], "execute-create-table": ["NOTICE"]}
                require([m[0] for m in messages] == expected[rule], (rule, messages))
                if rule == "revoke":
                    require('relation "intra_grant_inplace" does not exist' in messages[0][1], messages)
                if rule == "execute-create-table":
                    require(db.execute("SELECT to_regclass('tbl_tablespace')").fetchone() == (None,), sql)
                observed["messages"] = list(messages)
            else:
                observed["columns"] = db.execute("""SELECT attname,atttypid,attcollation,attnotnull,attgenerated
                    FROM pg_attribute WHERE attrelid=coalesce(to_regclass('accounts'),to_regclass('foo'),
                    to_regclass('smalltbl')) AND attnum>0 AND NOT attisdropped ORDER BY attnum""").fetchall()
                if rule == "generated":
                    row = db.execute("INSERT INTO accounts VALUES ('k',12.5) RETURNING balance2").fetchone()
                    require(row == (25,), row)
                    require(db.execute("""SELECT conkey FROM pg_constraint WHERE conrelid='accounts'::regclass
                        AND contype='p'""").fetchone() == ([1],), sql)
            return observed
    except psycopg.Error as e:
        require(rule in MISSING and e.sqlstate == "42P01" and MISSING[rule] in e.diag.message_primary,
                (sql, e.sqlstate, e.diag.message_primary))
        return {"state": e.sqlstate, "missing": MISSING[rule]}


def check(doc, rule, observed, tier, explicit):
    success, failure = ("valid", "invalid") if tier == "contract" else ("checked", "rejected")
    if rule in MISSING:
        require(doc["status"] == failure, (rule, doc))
        if explicit and "catalogLookup" not in doc:
            # The supplied table-only contract already rejects at binding.
            require(doc["diagnostic"]["code"] in ("relation_binding", "select.missing_regclass",
                                                   "expanded.rejected"), doc)
        else:
            lookup = doc["catalogLookup"]
            require(lookup["missing"] == observed["missing"] and lookup["sqlstate"] == observed["state"]
                    and doc["diagnostic"]["code"] == "postgresql.42P01", doc)
        return
    require(doc["status"] == success and doc["externalConditions"], (rule, doc))
    if rule in DYNAMIC:
        body = doc.get("bodyAssurance", doc)
        info = body["isolationDynamic"]
        require(body["status"] == success and body["externalConditions"] and info["frame"] == rule
                and info["conditional"] and body["priorDiagnostic"]["code"], doc)
        if "bodyAssurance" not in doc:
            require(doc["creationAssurance"]["status"] == success, doc)
    elif rule in BLOCKS:
        proof = doc["isolationBlock"]
        require(doc["catalogUnchanged"] and proof["action"] == rule, doc)
        if "inlineCompilation" in doc:
            require(doc["inlineCompilation"]["status"] == "valid", doc)
        expected = {"revoke": "42P01", "execute-create-table": "42704"}
        require(proof.get("caught") == expected.get(rule), doc)
    else:
        if rule == "generated":
            proof = doc["generatedTable"]
            require((proof["operatorOid"], proof["castFunctionOid"], proof["storedProduct"]["factor"],
                     proof["primaryKey"]) == (1760, 1740, 2, "accountid"), proof)
            dest = proof["destination"]
        else:
            if "materializationAction" in doc:
                dest = doc["materializationAction"]["registration"]
                require(explicit and dest["populated"] and dest["kind"] == "r" and
                        all(c["modifier"] == -1 for c in dest["columns"]), dest)
            else:
                dest = doc["materializationRegistration"]
        expected = [(c["name"], OIDS[c["sqlType"]], COLLATIONS[c["collation"]], not c.get("nullable", True),
                     "s" if rule == "generated" and c["name"] == "balance2" else "") for c in dest["columns"]]
        require(expected and observed["columns"] == expected, (rule, observed, expected))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True, type=Path)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--report-json", type=Path, required=True)
    args = parser.parse_args()
    sources = {(r["source"], r["ordinal"]): r["sql"] for r in inventory()[1]}
    texts = [sources[(file + ".spec", i)] for file, i, _ in CASES]
    records = []
    binary = digest(args.binary)
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "schema.json"
        first = typed(args.binary, path, texts, None)
        canonical = [doc["canonical"] for doc in first]
        pairs = list(zip(texts, canonical, strict=True))
        require(fingerprint(pairs) == REVIEWED, ("review both spellings", fingerprint(pairs)))
        docs = [typed(args.binary, path, texts + canonical, schema) for schema in (None, {"tables": []})]
        with local_cluster(args.local_bin) as db:
            messages = []
            db.add_notice_handler(lambda d: messages.append((d.severity_nonlocalized, d.message_primary)))
            require(db.execute("""SELECT '*(numeric,numeric)'::regoperator::oid,
                'numeric(int4)'::regprocedure::oid, 'regexp_replace(text,text,text)'::regprocedure::oid,
                'age(xid)'::regprocedure::oid""").fetchone() == (1760, 1740, 2284, 1181), "stock operators")
            for i, ((file, ordinal, rule), pair) in enumerate(zip(CASES, pairs, strict=True)):
                evidence = [native(db, sql, rule, messages) for sql in pair]
                require(evidence[0] == evidence[1], (pair, evidence))
                for explicit, items in enumerate(docs):
                    for j, sql in enumerate(pair):
                        doc = items[i + j*len(pairs)]
                        require(doc["ast"] == first[i]["ast"] and doc["canonical"] == pair[1], sql)
                        check(doc["static"], rule, evidence[j], "contract", explicit)
                        for tier in ("contract", "checked"):
                            report = assurance(args.binary, sql, tier, path if explicit else None)
                            check(report, rule, evidence[j], tier, explicit)
                records.append(dict(source=file + ".spec", ordinal=ordinal, rule=rule,
                                    sqlSha256=sha(pair[0]), canonicalSha256=sha(pair[1]), native=evidence[0]))
        # The initial-namespace fallbacks must not overrule a supplied snapshot.
        bound = {"tables": [{"name": "accounts", "columns": [{"name": "i", "type": "int"}]}]}
        for doc in typed(args.binary, path, texts, bound):
            result = doc["static"]
            require(not {"generatedTable", "catalogLookup", "isolationBlock"}.intersection(result) and
                    "isolationDynamic" not in result.get("bodyAssurance", {}), result)
    require(binary == digest(args.binary), "parser changed during replay")
    report = dict(binarySha256=binary, postgresVersion=160015, pairsSha256=REVIEWED, records=records)
    args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"Verified {len(records)} catalog and PL/pgSQL pairs in PostgreSQL 16.15 and both parser profiles.")


if __name__ == "__main__":
    main()
