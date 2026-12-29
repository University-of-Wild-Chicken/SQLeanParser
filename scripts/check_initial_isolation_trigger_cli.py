#!/usr/bin/env python3
"""Check conditional trigger body entry with disposable PostgreSQL 16.15 firings.

The two functions and both renderings are pinned before any installation.
Use separate rollback transactions for each invocation setup. The harness
never runs the isolation scripts, their permutations or concurrent DDL.
"""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_postgresql_isolation_statements import inventory
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_initial_routine_options_cli import assurance
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

KEYS = [("eval-plan-qual-trigger.spec", 3), ("partition-key-update-4.spec", 10)]
PAIRS = "5ec667071e36a2fbe6ff3c5ec7de03986a5fb848dc23ee965cdd0562d2ef9b23"
PRIOR = ["plpgsql_expression", "plpgsql_field_assignment"]


def descriptor(db, name):
    cols = db.execute("""SELECT attname, typname FROM pg_attribute a JOIN pg_type t ON t.oid=a.atttypid
        WHERE attrelid=%s::regclass AND attnum>0 AND NOT attisdropped ORDER BY attnum""",
        ("public." + name,)).fetchall()
    return dict(schema="public", table=name, columns=[dict(name=n, type=t) for n, t in cols])


def reporter(db, sql, notices):
    db.execute(sql)
    db.execute("CREATE TABLE trigtest(key text PRIMARY KEY, data text)")
    db.execute("""CREATE TRIGGER watch_b BEFORE INSERT OR UPDATE OR DELETE ON trigtest
                  FOR EACH ROW EXECUTE FUNCTION trig_report()""")
    db.execute("""CREATE TRIGGER watch_a AFTER INSERT OR UPDATE OR DELETE ON trigtest
                  FOR EACH ROW EXECUTE FUNCTION trig_report()""")
    notices.clear()
    require(db.execute("INSERT INTO trigtest VALUES ('a','x') RETURNING *").fetchall() == [("a", "x")],
            "BEFORE INSERT did not return NEW")
    require(db.execute("UPDATE trigtest SET data='y' RETURNING *").fetchall() == [("a", "y")],
            "BEFORE UPDATE did not return NEW")
    require(db.execute("DELETE FROM trigtest RETURNING *").fetchall() == [("a", "y")],
            "BEFORE DELETE did not return OLD")
    expected, sites = [], []
    for op, old, new in [("insert", "<NULL>", "(a,x)"), ("update", "(a,x)", "(a,y)"),
                         ("delete", "(a,y)", "<NULL>")]:
        for timing in ("before", "after"):
            expected.append(f"trigger: name watch_{timing[0]}; when: {timing.upper()}; lev: ROWs; "
                            f"op: {op.upper()}; old: {old} new: {new}")
            image = "null" if timing == "after" else "old" if op == "delete" else "new"
            sites.append({"operation": op, "timing": timing, "rowLevel": True, "table": "trigtest",
                          "return": image})
    require(notices == expected, ("trigger notices", notices))
    return dict(resolution="conditional-trigger-entry", kind="row-notice",
                requiredTables=[descriptor(db, "trigtest")], sites=sites)


def logger(db, sql):
    db.execute(sql)
    db.execute("CREATE TABLE footrg(a integer,b text) PARTITION BY LIST(a)")
    db.execute("CREATE TABLE footrg1 PARTITION OF footrg FOR VALUES IN (1)")
    db.execute("""CREATE TRIGGER log_b BEFORE DELETE ON footrg1
                  FOR EACH ROW EXECUTE FUNCTION func_footrg()""")
    db.execute("INSERT INTO footrg VALUES (1,'abc'),(1,NULL)")
    db.execute("CREATE TABLE triglog(a integer,b text)")
    require(db.execute("DELETE FROM footrg").rowcount == 2, "BEFORE DELETE did not allow both deletions")
    rows = db.execute("SELECT * FROM triglog ORDER BY b").fetchall()
    require(rows == [(1, "abc trigger"), (1, None)], ("logged OLD rows", rows))
    return dict(resolution="conditional-trigger-entry", kind="old-row-insert",
                requiredTables=[descriptor(db, "footrg1"), descriptor(db, "triglog")],
                sites=[{"operation": "delete", "timing": "before", "rowLevel": True,
                        "table": "footrg1", "return": "old"}])


def native(bins, pairs):
    import psycopg
    require(fingerprint(pairs) == PAIRS, "unreviewed isolation trigger or rendering")
    reports = []
    with local_cluster(bins) as db:
        notices = []
        db.add_notice_handler(lambda d: notices.append(d.message_primary))
        for i, pair in enumerate(pairs):
            for j, sql in enumerate(pair):
                with db.transaction(force_rollback=True):
                    result = reporter(db, sql, notices) if i == 0 else logger(db, sql)
                    if j == 0:
                        reports.append(result)
                    require(result == reports[i], ("rendered trigger mismatch", i))
                if i == 1:
                    # The OLD.* insert has genuine destination prerequisites.
                    for state in ("42P01", "42804"):
                        with db.transaction(force_rollback=True):
                            db.execute(sql)
                            db.execute("CREATE TABLE footrg1(a integer,b text)")
                            db.execute("INSERT INTO footrg1 VALUES (1, 'abc')")
                            db.execute("""CREATE TRIGGER log_b BEFORE DELETE ON footrg1
                                          FOR EACH ROW EXECUTE FUNCTION func_footrg()""")
                            if state == "42804":
                                db.execute("CREATE TABLE triglog(a integer,b integer)")
                            try:
                                with db.transaction():
                                    db.execute("DELETE FROM footrg1")
                            except psycopg.Error as exc:
                                require(exc.sqlstate == state, (exc.sqlstate, state))
                            else:
                                raise AssertionError(("missing trigger prerequisite ignored", state))
        require(db.execute("SELECT count(*) FROM pg_proc WHERE pronamespace='public'::regnamespace"
                           ).fetchone() == (0,), "trigger functions leaked past rollback")
    return reports


def check(args, path):
    rows = [r for r in inventory()[1] if (r["source"], r["ordinal"]) in KEYS]
    require([(r["source"], r["ordinal"]) for r in rows] == KEYS, "isolation trigger positions changed")
    texts = [r["sql"] for r in rows]
    source = typed(args.binary, path, texts, None)
    printed = [doc["canonical"] for doc in source]
    pairs = list(zip(texts, printed, strict=True))
    reports = native(args.local_bin, pairs)
    records = []
    for mode, schema in (("default", None), ("explicit", {"tables": []})):
        original = source if schema is None else typed(args.binary, path, texts, schema)
        rendered = typed(args.binary, path, printed, schema)
        for i, (sql, out) in enumerate(pairs):
            a, b = original[i], rendered[i]
            creation = a["static"]
            body = creation["bodyAssurance"]
            require(a["ast"] == b["ast"] == source[i]["ast"] and a["canonical"] == b["canonical"] == out
                    and creation["status"] == b["static"]["status"] == "valid"
                    and body == b["static"]["bodyAssurance"], (i, mode, "rendered decision"))
            require(body["status"] == "valid" and body["stage"] == "plpgsql-body"
                    and body["externalConditions"] and body["isolationTrigger"] == reports[i]
                    and body["priorDiagnostic"]["code"] == PRIOR[i], (i, body))
            for text in (sql, out):
                for tier, status in (("contract", "valid"), ("checked", "checked")):
                    doc = assurance(args.binary, text, tier, path if schema is not None else None)
                    require(doc["status"] == doc["creationAssurance"]["status"] == status
                            and all(doc[k] == body[k] for k in
                                    ("stage", "isolationTrigger", "priorDiagnostic", "externalConditions")),
                            (i, mode, tier, doc))
            records.append(dict(source=KEYS[i][0], ordinal=KEYS[i][1], mode=mode, sqlSha256=sha(sql),
                                canonicalSha256=sha(out), body=body, creationSha256=fingerprint(creation)))
    edited = [texts[0].replace("r_old = NULL", "r_old = OLD"), texts[1].replace("OLD.*", "NEW.*")]
    require(all(q != m for q, m in zip(texts, edited, strict=True)), "control mutation missing")
    rich = {"tables": [{"schema": "public", "name": "triglog", "exposeUnqualified": True,
                        "columns": [{"name": "b", "type": "int", "nullable": True}]}]}
    for cases, schema in ((edited, None), (edited, {"tables": []}), (texts, rich)):
        for doc in typed(args.binary, path, cases, schema):
            require("isolationTrigger" not in doc["static"].get("bodyAssurance", {}), doc)
    return records


def main():
    args = arguments()
    with TemporaryDirectory() as tmp:
        records = check(args, Path(tmp) / "schema.json")
    report = dict(serverVersion=160015, pairsSha256=PAIRS, driverSha256=digest(Path(__file__)),
                  binarySha256=digest(args.binary), postgresSha256=digest(args.local_bin / "postgres"),
                  inputs=len(KEYS), records=records)
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("Verified two row trigger bodies at seven conditional sites under both SQL spellings.")


if __name__ == "__main__":
    main()
