#!/usr/bin/env python3
"""Check PG16.15 column-based PREPARE inference and saved plan replay."""
import argparse
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES, ROOT
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_maintenance_production_pairs_cli import observe
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_prepared_cli import PROFILE
from check_regression_tables_cli import INPUT, INPUT_SHA

FORMS = "f9907e33b69d9cb3daa5d621b838bab8182ea9938b2daa3d8bd5da3a383ebfa8"
NATIVE = "2b35c29f410cea5d685fbb711e6dc52989cfdbe78c544e4696cc2d14816ce835"
BEFORE = "09a0b331eba924a202c3735432b91a3c3897b7f682ff8370fe582286b1ec762e"
RETAINED = "30725292461a44587b497f5d690ab90af52f8d51cc255ad1289166bdc52d2958"
EMPTY = {"statements": []}
OID = {16: "BOOLEAN", 19: "NAME", 20: "BIGINT", 21: "SMALLINT", 23: "INTEGER", 25: "TEXT",
       700: "REAL", 701: "DOUBLE PRECISION", 1043: "VARCHAR", 1082: "DATE", 1700: "NUMERIC"}
AUX = dict(name="prep_types", columns=[dict(name=n, type=t, nullable=True) for n, t in (
    ("b", "boolean"), ("d", "date"), ("n", "numeric"), ("x", "real"), ("v", "varchar(5)"))])
FIXTURE = ROOT / "fixtures/statement_families/sources/postgres/src/test/regress/sql/prepare.sql"
LINES = FIXTURE.read_text().splitlines()
# q6 and q8 are indices 401 and 402 in the nine-table non-SELECT population.
CASES = {
    "q6": ("\n".join(LINES[68:70]), [23, 19], "11,'alpha'"),
    "q8": ("\n".join(LINES[74:76]), [23, 19], "11,'omega'"),
    "swap_select": ("SELECT * FROM tenk1 WHERE unique1=$2 AND stringu1=$1", [19, 23], "'alpha',11"),
    "swap_update": ("UPDATE tenk1 SET stringu1=$1 WHERE unique1=$2", [19, 23], "'omega',11"),
    "conjunction": ("SELECT unique2,stringu1 FROM tenk1 WHERE $3=unique1 AND stringu1=$2 AND two=$1",
                    [23, 19, 23], "1,'alpha',11"),
    "multiple": ("UPDATE tenk1 SET unique2=$2, stringu1=$3 WHERE unique1=$1", [23, 23, 19], "11,42,'omega'"),
    "unconditional": ("UPDATE tenk1 SET stringu1=$1", [19], "'omega'"),
    "remove_row": ("DELETE FROM tenk1 WHERE $2=stringu1 AND unique1=$1", [23, 19], "11,'alpha'"),
    "shared_select": ("SELECT * FROM tenk1 WHERE unique1=$1 AND $1=unique2", [23], "11"),
    "shared_update": ("UPDATE tenk1 SET unique2=$1 WHERE unique1=$1", [23], "11"),
    "small": ("SELECT f1 FROM int2_tbl WHERE f1=$1", [21], "3"),
    "big": ("SELECT q2 FROM int8_tbl WHERE $1=q1", [20], "4"),
    "words": ("SELECT f1 FROM text_tbl WHERE f1=$1", [25], "'alpha'"),
    "double_arg": ("SELECT f1 FROM float8_tbl WHERE f1=$1", [701], "5"),
    "declared": ("PREPARE declared(integer,text) AS SELECT * FROM tenk1 WHERE unique1=$1 AND stringu1=$2;",
                 [23, 25], "11,'alpha'"),
}
EXTRA = {
    "aux_types": ("SELECT * FROM prep_types WHERE b=$2 AND d=$1 AND n=$4 AND x=$3", [1082, 16, 700, 1700],
                  "'2024-01-01',true,2,3"),
    "varchar_compare": ("SELECT v FROM prep_types WHERE v=$1", [25], "'alpha'"),
    "varchar_update": ("UPDATE prep_types SET v=$1 WHERE v=$2", [1043, 25], "'omega','alpha'"),
}
CONTROLS = {
    "gap": ("SELECT * FROM tenk1 WHERE unique1=$2", "42P18"),
    "mixed_select": ("SELECT * FROM tenk1 WHERE unique1=$1 AND stringu1=$1", "42883"),
    "mixed_update": ("UPDATE tenk1 SET stringu1=$1 WHERE unique1=$1", "00000"),
    "predicate_or": ("SELECT * FROM tenk1 WHERE unique1=$1 OR stringu1=$2", "00000"),
    "expression": ("SELECT unique1+1 FROM tenk1 WHERE unique1=$1", "00000"),
    "alias_scope": ("SELECT * FROM tenk1 t WHERE t.unique1=$1", "00000"),
    "returning_row": ("UPDATE tenk1 SET stringu1=$2 WHERE unique1=$1 RETURNING unique1", "00000"),
    "unknown_col": ("SELECT * FROM tenk1 WHERE bad_column=$1", "42703"),
    "missing_table": ("SELECT * FROM no_such_table WHERE unique1=$1", "42P01"),
    "missing_schema": ("SELECT * FROM no_schema.tenk1 WHERE unique1=$1", "42P01"),
}
OUTPUT = {16: "bool", 19: "name", 20: "bigint", 21: "smallint", 23: "int32", 25: "text",
          700: "real", 701: "double precision", 1082: "date", 1700: "numeric"}


def commands(cases):
    for name, (query, *detail) in cases.items():
        sql = query if query.startswith("PREPARE") else f"PREPARE {name} AS {query};"
        yield (name, "register"), sql
        yield (name, "drop"), f"DEALLOCATE {name};"
        if name not in CONTROLS:
            yield (name, "call"), f"EXECUTE {name}({detail[-1]});"
        if name in ("q6", "q8"):
            yield (name, "arity"), f"EXECUTE {name}(11);"


def snapshot(binary, path, cases):
    sql = dict(commands(cases))
    items = typed(binary, path, list(sql.values()))
    printed = typed(binary, path, [item["canonical"] for item in items])
    pairs, docs = {}, {}
    for (key, source), a, b in zip(sql.items(), items, printed, strict=True):
        require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"], ("typed round trip", key))
        pairs[key] = (source, a["canonical"])
        if key[1] == "register":
            docs[key[0]] = [a["static"], b["static"]]
            for spelling, item in zip(pairs[key], (a, b), strict=True):
                require(item["source"] == spelling.removesuffix(";"), ("source", key, spelling, item["source"]))
    return pairs, docs, [[name, action, *pairs[name, action], item["ast"]]
                         for (name, action), item in zip(sql, items, strict=True)]


def fields(reply):
    return [[reply.fname(i).decode(), reply.ftype(i), reply.fmod(i)] for i in range(reply.nfields)]


def catalog(db, name):
    return db.execute("""SELECT statement, parameter_types::oid[], result_types::oid[], from_sql
        FROM pg_prepared_statements WHERE name=%s""", (name,)).fetchone()


def native(db, name, spec, pairs, i):
    from psycopg import pq
    sql = pairs[name, "register"][i]
    state = spec[1] if name in CONTROLS else "00000"
    require(observe(db, sql) == (state, []), ("registration", sql, state))
    row = catalog(db, name)
    if state != "00000":
        require(row is None, ("unexpected plan", name, row))
        return [state, None, None, None]
    desc = db.pgconn.describe_prepared(name.encode())
    require(desc.status == pq.ExecStatus.COMMAND_OK and row[0] == sql and row[3], (sql, row))
    cols = fields(desc)
    require((row[2] or []) == [c[1] for c in cols]
            and row[1] == [desc.param_type(j) for j in range(desc.nparams)], ("descriptor", name, row, cols))
    result = None
    if name not in CONTROLS:
        require(row[1] == spec[1], ("inferred OIDs", sql, row[1], spec[1]))
        call = pairs[name, "call"][i]
        if name in ("q6", "q8"):
            require(observe(db, sql) == ("42P05", []) and
                    observe(db, pairs[name, "arity"][i]) == ("42601", []) and catalog(db, name) == row, sql)
        with db.transaction(force_rollback=True):
            cur = db.execute(call, prepare=False)
            require(cur.rowcount == 1 and fields(cur.pgresult) == cols, ("EXECUTE", sql, call, cur.rowcount))
            values = [cur.pgresult.get_value(0, j) for j in range(len(cols))]
            result = [cur.statusmessage, [v.decode() if v is not None else None for v in values]]
            if name in ("q8", "swap_update", "multiple", "unconditional"):
                require(db.execute("SELECT stringu1 FROM tenk1").fetchall() == [("omega",)], call)
            if name == "varchar_update":
                require(db.execute("SELECT v FROM prep_types").fetchall() == [("omega",)], call)
        require(catalog(db, name) == row, ("lost prepared plan", sql))
    require(observe(db, pairs[name, "drop"][i]) == ("00000", []) and catalog(db, name) is None, name)
    if name in ("q6", "q8"):
        require(observe(db, pairs[name, "call"][i]) == ("26000", []), ("missing plan", name))
    return [state, row[1], cols, result]


def reference(bins, schema, pairs):
    # Every source and printed statement is pinned before the isolated cluster starts.
    answers = {}
    with local_cluster(bins) as db:
        for table in schema["tables"]:
            cols = ", ".join(c["name"] + " " + c["type"] for c in table["columns"])
            db.execute("CREATE TABLE " + table["name"] + "(" + cols + ")")
        db.execute("""INSERT INTO tenk1(unique1,unique2,two,stringu1) VALUES (11,11,1,'alpha');
            INSERT INTO int2_tbl VALUES (3); INSERT INTO int8_tbl VALUES (4,5);
            INSERT INTO text_tbl VALUES ('alpha'); INSERT INTO float8_tbl VALUES (5)""")
        for name, spec in (CASES | CONTROLS | EXTRA).items():
            if name == "aux_types":
                db.execute("CREATE TABLE prep_types(b boolean,d date,n numeric,x real,v varchar(5))")
                db.execute("INSERT INTO prep_types VALUES (true,'2024-01-01',3,2,'alpha')")
            a, b = [native(db, name, spec, pairs, i) for i in range(2)]
            require(a == b, ("native round trip", name, a, b))
            answers[name] = a
        require(db.execute("SELECT count(*) FROM pg_prepared_statements").fetchone() == (0,), "plan leak")
    require(fingerprint(answers) == NATIVE, ("changed PG16.15 results", fingerprint(answers), answers))
    return answers


def snapshots(binary, root, schema):
    profiles, pairs = {}, {}
    for closed in (False, True):
        shapes = []
        for extra in (False, True):
            tag = ("closed" if closed else "tables") + ("Aux" if extra else "")
            path = root / (tag + ".json")
            env = dict(schema, tables=[*schema["tables"], AUX]) if extra else dict(schema)
            if closed:
                env["routineRegistry"] = dict(searchPath=["public"], definitions=[])
            path.write_text(json.dumps(env))
            spellings, docs, batch = snapshot(binary, path, EXTRA if extra else CASES | CONTROLS)
            shapes.extend(batch)
            profiles[tag] = (path, docs)
            pairs.update(spellings)
        ordered = [row for group in (CASES, EXTRA, CONTROLS) for row in shapes if row[0] in group]
        require(fingerprint(ordered) == FORMS, "Changed PREPARE source, syntax or printer")
    return profiles, pairs


def pin(profiles, controls=False):
    return fingerprint([[mode, name, pair] for mode, (_, docs) in profiles.items()
                        for name, pair in docs.items() if not controls or name in CONTROLS or name == "declared"])


def direct(binary, path, sql, counts, state=None):
    args = [binary, "--schema", path]
    if state:
        args += ["--prepared-state", state]
    results = []
    for tier in ("contract", "checked"):
        p = subprocess.run([*args, "--assurance", tier], input=sql, text=True, capture_output=True, timeout=30)
        doc = json.loads(p.stdout)
        require(p.returncode == EXIT_CODES[doc["status"]] and not p.stderr and doc["profile"] == PROFILE,
                (sql, tier, doc, p.stderr))
        counts[tier] += 1
        results.append(doc)
    contract, checked = results
    expected = dict(contract, assurance="executable")
    if contract["status"] == "valid":
        require(contract["evidence"] == "declarative-derivation" and contract["catalogUnchanged"]
                and contract["typePrecision"] == "exact" and contract["externalConditions"], (sql, contract))
        expected.update(status="checked", evidence="checker-acceptance", typePrecision="family")
    else:
        require(contract["evidence"] == "none" and "outputPreparedState" not in contract, contract)
        if contract["status"] == "invalid":
            expected.update(status="rejected")
    require(contract["assurance"] == "declarative" and checked == expected, ("tier disagreement", sql, results))
    return contract


def descriptor(fields):
    columns, collations = [], []
    for name, oid, mod in fields:
        typ = f"varchar({mod - 4})" if oid == 1043 else OUTPUT[oid]
        columns.append(dict(name=name, type=typ, nullable=True))
        collations.append("C" if oid == 19 else "default" if oid in (25, 1043) else None)
    return columns, collations


def error(doc, code):
    require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == code, (code, doc))


def lifecycle(binary, path, counts, saved, sql, call, drop, plan, arity):
    def step(text):
        return direct(binary, path, text, counts, saved)

    saved.write_text(json.dumps(plan))
    if arity:
        error(step(sql), "prepared_duplicate")
        error(step(arity), "postgresql.42601")
    invoked = step(call)
    entry, = plan["statements"]
    require(invoked["status"] == "valid" and invoked["outputPreparedState"] == plan
            and invoked["outputColumns"] == entry["outputColumns"]
            and invoked["outputCollations"] == entry["outputCollations"], ("invoke", call, invoked))
    released = step(drop)
    require(released["status"] == "valid" and released["outputPreparedState"] == EMPTY
            and released["outputColumns"] == released["outputCollations"] == [], (drop, released))
    if arity:
        saved.write_text(json.dumps(EMPTY))
        error(step(call), "prepared_missing")
        # TEXT would be a legal written declaration, but cannot be trusted as
        # the inferred OID for this column. Recompute it from the saved source.
        for field, value in (("parameterTypes", ["INTEGER", "TEXT"]),
                             ("outputColumns", [dict(name="wrong", nullable=True, type="int32")]),
                             ("outputCollations", ["C"])):
            changed = deepcopy(plan)
            changed["statements"][0][field] = value
            saved.write_text(json.dumps(changed))
            error(step(drop), "prepared_registry")


def replay(binary, root, profiles, pairs, answers, prior=False):
    counts = Counter()
    state = root / "saved.json"
    for mode, (path, docs) in profiles.items():
        for name, pair in docs.items():
            for i, static in enumerate(pair):
                sql = pairs[name, "register"][i]
                expected = deepcopy(static)
                # Typed scripts omit the trailing delimiter. Standalone reports
                # preserve exactly the text supplied to the session.
                if static["status"] == "valid":
                    entry, = expected["outputPreparedState"]["statements"]
                    require(entry["sql"] == sql.removesuffix(";"), (name, entry["sql"]))
                    entry["sql"] = sql
                state.write_text(json.dumps(EMPTY))
                for registry in (None, state):
                    actual = direct(binary, path, sql, counts, registry)
                    require(actual == expected, ("prepared state", mode, sql, expected, actual))
                if name in CONTROLS:
                    continue
                if prior and name != "declared":
                    require(static["status"] == "unsupported" and static["diagnostic"]["code"] == "prepare_inference",
                            (name, static))
                    continue
                _, types, fields, _ = answers[name]
                columns, collations = descriptor(fields)
                plan = dict(statements=[dict(sql=sql, parameterTypes=[OID[oid] for oid in types],
                                             outputColumns=columns, outputCollations=collations)])
                require(actual["status"] == "valid" and actual["outputPreparedState"] == plan
                        and actual["outputColumns"] == actual["outputCollations"] == [], (name, sql, plan, actual))
                # Replay both forms of emitted state, including the delimiter-free typed script entry.
                emitted = static if mode.startswith("closed") else actual
                lifecycle(binary, path, counts, state, sql, pairs[name, "call"][i], pairs[name, "drop"][i],
                          emitted["outputPreparedState"],
                          pairs[name, "arity"][i] if name in ("q6", "q8") else None)
    return counts


def run(args, root):
    binary, postgres = digest(args.binary), digest(args.local_bin / "postgres")
    require(digest(INPUT) == INPUT_SHA, "Changed table inventory")
    schema = json.loads(INPUT.read_bytes())["schema"]
    if args.prior_binary:
        old, _ = snapshots(args.prior_binary, root, schema)
        require(pin(old) == BEFORE, "Changed previous checkpoint")
    profiles, pairs = snapshots(args.binary, root, schema)
    require(pin(profiles, controls=True) == RETAINED, "Changed controls")
    answers = reference(args.local_bin, schema, pairs)
    counts = replay(args.binary, root, profiles, pairs, answers)
    require(binary == digest(args.binary) and postgres == digest(args.local_bin / "postgres"), "Changed executable")
    return dict(serverVersion=160015, postgresCommit=COMMIT, postgresSha256=postgres, binarySha256=binary,
                driverSha256=digest(Path(__file__)), inventorySha256=INPUT_SHA, formsSha256=FORMS,
                priorBinarySha256=digest(args.prior_binary) if args.prior_binary else None, priorStaticSha256=BEFORE,
                retainedSha256=RETAINED, staticSha256=pin(profiles), nativeSha256=NATIVE, observations=answers,
                regressionIndices=[401, 402], inferred=[name for name in CASES if name != "declared"],
                auxiliary=list(EXTRA), controls=[*CONTROLS, "declared"], directAssuranceChecks=counts,
                typedChecks=4*len(pairs), nativeRegistrations=2*len(answers), nativeCalls=2*(len(CASES)+len(EXTRA)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(args, Path(tmp))
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("PREPARE inference", len(report["inferred"]), "nine-table cases,", len(report["auxiliary"]),
          "additional type cases,", len(report["controls"]), "controls")


if __name__ == "__main__":
    main()
