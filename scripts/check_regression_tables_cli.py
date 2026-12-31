#!/usr/bin/env python3
"""Replay supplied-table SELECT judgments against PostgreSQL 16.15 Parse and Describe."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from audit_supplied_statements import population, sha
from check_assurance_cli import EXE, ROOT
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

CORPUS = ROOT / "docs/corpus/typed-coverage-v0.37"
INPUT = CORPUS / "2026-12-29-installed-targets/pending-tables.json"
BASE = CORPUS / "2026-12-29-regression-tables/regression-tables.json"
INPUT_SHA = "dd70207ef6bd6ea9619d3526370d9a0cd0d310871deefb38d7d3f397958bf79c"
BASE_SHA = "ad331c63e768021074c9d7c00c189d3dd6a7feb34ab9ddf4d86143924463c88c"
FORMS = "717b4dffe186f49d3ace78ee910cb29318b608e0bd4ef6c77e1a0de6b665fa2a"
NATIVE = "bdeaddcbb3659ae5d94478b77f9e83028112071a9ea1fc043dcb2c60ac5f1295"
RETAINED = {"tables": "652ce9ea628b7647ac186ffb4cb5a5a7c43bf8c5e9236a0f500d8d6f9e38be8c",
            "closed": "79c34cbf58031fcbbb77c4d92b6b1ae8077d80cd9a8ac16b49d743c9eb67929e"}
EXPECTED = {"tables": (462, 44, 51), "closed": (462, 92, 3)}
RESOLVED = {"tables": "58aa724fc5e9f5d23ec5258d6683fc066928ef3f7cebcd9ecb7f733e3a1e1c91",
            "closed": "3c81983a935d9f8ab6423d5376e7228fddfc4e1bb64fa8f5c4868ccb63e73e67"}
OIDS = {"int32": 23, "bigint": 20, "double precision": 701, "name": 19, "text": 25,
        "numeric": 1700, "json": 114, "integer[]": 1007, "bigint[]": 1016, "bool": 16, "record[]": 2287,
        "smallint": 21, "varchar": 1043, "record": 2249, "double precision[]": 1022}
STATES = {"select.missing_routine_input": {"42P01"}, "relation_binding": {"42P01"}, "select.missing_relation": {"42P01"},
          "relation_reference": {"42P01"}, "column_binding": {"42703", "42702"},
          "set_order_name": {"42703"}, "locking_set_operation": {"0A000"}}


def select(report, schema):
    # This is a text filter. It also retains references in strings and comments.
    pattern = re.compile(r"\b(?:" + "|".join(re.escape(t["name"]) for t in schema["tables"]) + r")\b", re.I)
    rows = [r for r in population(report).values()
            if r["nativeNodeOrState"] == "SelectStmt" and pattern.search(r["sql"])]
    require(len(rows) == 557 and fingerprint([[r["locations"][0][:2], r["sql"], r["canonical"]]
                                              for r in rows]) == FORMS, "Changed SELECT cohort")
    return rows


def describe(conn, sql):
    from psycopg import pq
    result = conn.pgconn.prepare(b"", sql.encode())
    if result.status != pq.ExecStatus.COMMAND_OK:
        require(result.status == pq.ExecStatus.FATAL_ERROR, (sql, result.status))
        return [result.error_field(pq.DiagnosticField.SQLSTATE).decode(), None]
    desc = conn.pgconn.describe_prepared(b"")
    require(desc.status == pq.ExecStatus.COMMAND_OK, (sql, desc.status))
    return ["00000", [[desc.fname(i).decode(), desc.ftype(i), desc.fmod(i)] for i in range(desc.nfields)]]


def reference(bins, schema, rows):
    with local_cluster(bins) as db:
        require(db.info.server_version == 160015, "Expected PostgreSQL 16.15")
        for table in schema["tables"]:
            # Identifiers and types are pinned by INPUT_SHA. All fields are nullable.
            cols = ", ".join(c["name"] + " " + c["type"] for c in table["columns"])
            db.execute("CREATE TABLE " + table["name"] + "(" + cols + ")")
        # PostgreSQL allocates a new composite OID at CREATE TABLE time.
        # Resolve it through the relation, independently of creation order.
        nominal = {oid: "public." + name for name, oid in db.execute(
            "SELECT relname, reltype FROM pg_class WHERE relnamespace = 'public'::regnamespace "
            "AND relkind = 'r'")}
        require(set(nominal.values()) == {"public." + t["name"] for t in schema["tables"]}, nominal)
        answers = []
        for row in rows:
            a, b = [describe(db, row[key]) for key in ("sql", "canonical")]
            require(a == b, ("native round trip", row["sql"], a, b))
            for col in a[1] or ():
                col[1] = nominal.get(col[1], col[1])
            answers.append(a)
    require(fingerprint(answers) == NATIVE, "PostgreSQL descriptions or SQLSTATEs changed")
    return answers


def field(col):
    n, t = col["name"], col["type"]
    if ident := col.get("typeIdentity"):
        require(ident["schema"] == "public" and not ident["array"] and
                t == f'"public"."{ident["name"]}"', col)
        return [n, "public." + ident["name"], -1]
    if match := re.fullmatch(r"char\(([0-9]+)\)", t):
        return [n, 1042, int(match.group(1)) + 4]
    return [n, OIDS[t], -1]


def verify(result, native, sql):
    state, fields = native
    if state == "00000":
        require(result["status"] == "valid" and result["evidence"] == "declarative-derivation"
                and result["typePrecision"] == "exact"
                and [field(c) for c in result["outputColumns"]] == fields,
                ("result columns", sql, fields, result))
    else:
        code = result.get("diagnostic", {}).get("code")
        require(result["status"] == "invalid" and result["evidence"] == "none"
                and "outputColumns" not in result
                and (code == "postgresql." + state or state in STATES.get(code, ())),
                ("error class", sql, state, result))


def direct(binary, path, row, expected):
    pair = []
    for sql in (row["sql"], row["canonical"]):
        result = assurance(binary, sql, "contract", path)
        checked = assurance(binary, sql, "checked", path)
        require(result == expected and checked.get("diagnostic") == result.get("diagnostic"),
                ("direct reports", sql, expected, result, checked))
        if result["status"] == "valid":
            require(checked["status"] == "checked" and checked["evidence"] == "checker-acceptance",
                    ("checked success", sql, checked))
            if checked["profile"] == "sqlean-expanded-v0":
                # The existing expanded checker reports integer families on join projections.
                require(checked["typePrecision"] == "family"
                        and all(c["type"] in ("int32", "bigint") for c in result["outputColumns"])
                        and checked["outputColumns"] == [dict(c, type="int") for c in result["outputColumns"]],
                        ("family projection", sql, checked, result))
            else:
                require(checked["outputColumns"] == result["outputColumns"]
                        and checked.get("outputCollations") == result.get("outputCollations"),
                        ("checked columns", sql, checked, result))
        else:
            require(checked["status"] == "rejected" and checked["evidence"] == "none"
                    and "outputColumns" not in checked, ("checked rejection", sql, checked))
        pair.append(checked)
    require(pair[0] == pair[1], ("checked round trip", row["sql"]))
    return pair[0]


def batch(binary, path, rows, roundtrip):
    source = typed(binary, path, [r["sql"].strip() for r in rows])
    if roundtrip:
        printer = typed(binary, path, [r["canonical"] for r in rows])
        for orig, printed, row in zip(source, printer, rows, strict=True):
            require(orig["ast"] == printed["ast"] and orig["canonical"] == printed["canonical"] == row["canonical"]
                    and orig["static"] == printed["static"], ("typed round trip", row["sql"]))
    return [r["static"] for r in source]


def replay(args, key, path, rows, native, base):
    deferred = set(base["pendingIndices"])
    batches = [rows[i:i+20] for i in range(0, len(rows), 20)]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        def run(binary, roundtrip):
            pieces = pool.map(lambda chunk: batch(binary, path, chunk, roundtrip), batches)
            return [x for piece in pieces for x in piece]

        if args.prior_binary:
            before = run(args.prior_binary, False)
            require(fingerprint(before) == base["staticSha256"] and
                    deferred == {i for i, r in enumerate(before) if r["status"] == "unsupported"},
                    (key, "predecessor mismatch"))
        after = run(args.binary, True)
        fixed = [[i, x] for i, x in enumerate(after) if i not in deferred]
        require(fingerprint(fixed) == RETAINED[key], (key, "earlier decision changed"))
        counts = Counter(x["status"] for x in after)
        require(tuple(counts[k] for k in ("valid", "invalid", "unsupported")) == EXPECTED[key],
                (key, counts))
        for row, result, desc in zip(rows, after, native, strict=True):
            if result["status"] != "unsupported":
                verify(result, desc, row["sql"])
        new = [i for i in sorted(deferred) if after[i]["status"] != "unsupported"]
        require(fingerprint(new) == RESOLVED[key], (key, "changed set of resolved queries"))
        reviewed = base["resolvedIndices"] + new
        checked = list(pool.map(lambda i: direct(args.binary, path, rows[i], after[i]), reviewed))
        require(fingerprint(checked[:len(base["resolvedIndices"])]) == base["checkedSha256"],
                (key, "earlier checked reports changed"))
    pending = [i for i in sorted(deferred) if after[i]["status"] == "unsupported"]
    return dict(counts=counts, staticSha256=fingerprint(after), schemaSha256=fingerprint(json.loads(path.read_bytes())),
                retained=len(fixed), retainedSha256=RETAINED[key], priorDeferred=len(deferred),
                resolved=Counter(after[i]["status"] for i in new), resolvedIndices=new,
                resolvedByProfile=Counter(after[i]["profile"] for i in new),
                directAssuranceChecks=4*len(reviewed), checkedSha256=fingerprint(checked),
                reviewedIndices=reviewed,
                expandedIntegerIndices=[i for i, r in zip(reviewed, checked) if r["status"] == "checked"
                                        and r["profile"] == "sqlean-expanded-v0"],
                pendingIndices=pending, pendingReasons=[after[i]["diagnostic"]["code"] for i in pending],
                pendingStates=Counter(native[i][0] for i in pending),
                pendingDiagnostics=Counter(after[i]["diagnostic"]["code"] for i in pending))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--prior-binary", type=Path)
    cli.add_argument("--vendored-report", type=Path, required=True)
    cli.add_argument("--jobs", type=int, default=4)
    cli.add_argument("--report-json", type=Path)
    args = cli.parse_args()
    require(digest(INPUT) == INPUT_SHA and digest(BASE) == BASE_SHA, "Changed inventory or predecessor")
    source, base = [json.loads(p.read_bytes()) for p in (INPUT, BASE)]
    if args.prior_binary:
        require(digest(args.prior_binary) == base["binarySha256"], "Wrong predecessor executable")
    schema = source["schema"]
    rows = select(args.vendored_report, schema)
    require(base["formsSha256"] == FORMS and base["inventorySha256"] == INPUT_SHA and
            all(rows[i]["locations"][0][:2] == [path, line] and sha(rows[i]["sql"]) == digest_sql
                for i, path, line, digest_sql, _ in base["index"]), "Changed deferred source order")
    native = reference(args.local_bin, schema, rows)
    report = dict(driverSha256=digest(Path(__file__)), binarySha256=digest(args.binary),
                  priorBinarySha256=base["binarySha256"], serverVersion=160015,
                  postgresSha256=digest(args.local_bin / "postgres"), postgresCommit=COMMIT,
                  inventorySha256=INPUT_SHA, baselineSha256=BASE_SHA, formsSha256=FORMS,
                  nativeSha256=NATIVE, statements=len(rows), distinctCanonical=len({r["canonical"] for r in rows}),
                  nativeStates=Counter(r[0] for r in native), nativeChecks=2*len(rows), typedForms=4*len(rows))
    registry = dict(searchPath=["public"], definitions=[])
    with TemporaryDirectory() as folder:
        path = Path(folder) / "schema.json"
        for key, data in [("tables", schema), ("closed", dict(schema, routineRegistry=registry))]:
            path.write_text(json.dumps(data))
            report[key] = replay(args, key, path, rows, native, base[key])
            print(key, report[key]["counts"], report[key]["resolved"], flush=True)
    # Share one source index between the two overlapping profiles.
    indices = [r[0] for r in base["index"]]
    report["index"] = [[i, *rows[i]["locations"][0][:2], sha(rows[i]["sql"]), native[i][0]] for i in indices]
    require(digest(args.binary) == report["binarySha256"] and
            digest(args.local_bin / "postgres") == report["postgresSha256"], "Changed executables")
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
