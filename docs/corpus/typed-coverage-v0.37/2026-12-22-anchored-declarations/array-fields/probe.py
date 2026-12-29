#!/usr/bin/env python3
"""Compare PL/pgSQL assignments to array elements and row fields in two parsers and PostgreSQL 16.15.

Run with Python 3 and psycopg in a checkout containing the scripts directory.
python3 -B probe.py --prior OLD --first NEW --local-bin PG16_BIN --output results.json
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = next(p for p in (HERE, *HERE.parents) if (p / "scripts/check_initial_database_transitions_cli.py").is_file())
sys.path.insert(0, str(ROOT / "scripts"))
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import COMMIT, require


CASES = HERE / "cases.sql"
REVIEWED = "0e71ad40be6e5c9cc70059c1c805e847914e36e4428f9599691f3b84f4d8f772"
SETUP = ["SET search_path = pg_catalog, public", "SET plpgsql.check_asserts = on",
         "CREATE TABLE public.probe_source(id integer, tag text)"]
SCHEMA = {"tables": [{"name": "probe_source", "schema": "public", "exposeUnqualified": True,
                      "columns": [{"name": "id", "type": "int"}, {"name": "tag", "type": "text"}]}]}
CONTROLS = {line[3:] for line in CASES.read_text().splitlines()[::2] if not line.startswith("-- field-")}


def checksum(path):
    h = sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def cli(binary, sql, *options):
    p = subprocess.run([binary, *options], input=sql, text=True, capture_output=True, timeout=30)
    require(not p.stderr and p.returncode in (0, 3), (p.returncode, p.stderr, sql))
    return p.returncode, json.loads(p.stdout)


def evaluate(binary, sql, schema):
    status, raw = cli(binary, sql, "--postgres-grammar")
    require(status == 0 and raw["status"] == "grammar-accepted" and raw["statementFamilies"] == ["DoStmt"]
            and raw["sql"] == sql and raw["postgresqlCommit"] == COMMIT, raw)
    flags = ("--postgres-typed", "--schema", schema)
    rc, typed = cli(binary, sql, *flags)
    result = {"outerGrammar": raw["status"], "typedStatus": typed["status"], "exitCode": rc}
    if rc == 3:
        require(typed["status"] == "typed-unavailable" and "in PL/pgSQL body:" in typed["diagnostic"], typed)
        return dict(result, diagnostic=typed["diagnostic"])
    require(typed["status"] == "typed" and len(typed["statements"]) == 1, typed)
    row = typed["statements"][0]
    require("doBlock" in row["ast"], row)
    canonical = row["canonical"]
    second_rc, second = cli(binary, canonical, *flags)
    require(second_rc == 0 and len(second["statements"]) == 1 and
            all(second["statements"][0][k] == row[k] for k in ("ast", "canonical")) and
            second["statements"][0]["static"]["status"] == row["static"]["status"],
            ("canonical round trip", sql, second))
    return dict(result, constructor="doBlock", canonical=canonical, roundTrip=True,
                staticStatus=row["static"]["status"], staticCode=row["static"].get("diagnostic", {}).get("code"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--prior", "--first", "--local-bin", "--output"):
        parser.add_argument(option, type=Path, required=True)
    args = parser.parse_args()
    binaries = {"prior": args.prior.resolve(), "first": args.first.resolve()}
    identities = {label: checksum(binary) for label, binary in binaries.items()}
    require(checksum(CASES) == REVIEWED, "unreviewed SQL")
    lines = CASES.read_text(encoding="utf-8").splitlines()
    require(len(lines) == 40, "changed case count")
    rows = []
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin.resolve()) as db:
        version = db.info.server_version
        require(version == 160015, version)
        path = Path(tmp) / "schema.json"
        path.write_text(json.dumps(SCHEMA), encoding="utf-8")
        for command in SETUP:
            db.execute(command)
        require(db.execute("SHOW plpgsql.check_asserts").fetchone() == ("on",), "assertions disabled")
        for header, sql in zip(lines[::2], lines[1::2], strict=True):
            case = header.removeprefix("-- ")
            with db.transaction(force_rollback=True):
                reply = db.execute(sql, prepare=True)
                require(reply.statusmessage == "DO", (case, reply.statusmessage))
            row = {"id": case, "group": "rowField" if case.startswith("field-") else "controls",
                   "control": case in CONTROLS, "sql": sql, "sqlSha256": sha256(sql.encode()).hexdigest(),
                   "native": {"status": "DO", "sqlstate": "00000"}}
            for label, binary in binaries.items():
                row[label] = evaluate(binary, sql, path)
            rows.append(row)
    require(identities == {label: checksum(binary) for label, binary in binaries.items()}, "parser changed")
    counts = {label: dict(Counter(r[label]["typedStatus"] for r in rows)) for label in binaries}
    groups = {}
    for group in ("rowField", "controls"):
        members = [r for r in rows if r["group"] == group]
        groups[group] = {"nativeAccepted": len(members), "controls": sum(r["control"] for r in members),
                         **{key: dict(Counter(r[key]["typedStatus"] for r in members)) for key in binaries}}
    report = {
        "scope": "Twenty hand-written anonymous PL/pgSQL blocks. Counts apply only to these examples.",
        "serverVersionNum": version, "postgresqlCommit": COMMIT, "nativeSetup": SETUP,
        "nativeMode": "Each DO block executes in its own rolled-back transaction with assertions enabled.",
        "parserMode": "Outer PostgreSQL grammar, then --postgres-typed with the supplied table projection.",
        "schema": SCHEMA, "casesSha256": REVIEWED, "probeSha256": checksum(Path(__file__)),
        "binarySha256": identities, "nativeAccepted": len(rows), "typedCounts": counts,
        "groups": groups, "changed": [r["id"] for r in rows if r["prior"] != r["first"]], "cases": rows,
    }
    args.output.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(counts, "changed", report["changed"])


if __name__ == "__main__":
    main()
