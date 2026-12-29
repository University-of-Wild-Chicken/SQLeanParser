#!/usr/bin/env python3
"""Replay the preceding 32 positive probes and the PL/pgSQL name-shadowing control."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / "2026-12-23-object-removal"
sys.path.insert(0, str(HERE.parents[3] / "scripts"))
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import COMMIT, require

ARCHIVES = {
    "sql": "8b82549b6bce9d21509ea766f310a0a74eccaf37565a0c3f7028279abfa5b12c",
    "pl": "13738e6336045f7e486b544d2ca0413b18e27b25db0b52b7b0a0e9896802d92b",
}
# This binds the ordered original and canonical pairs. Refuse to execute
# new renderings until the additional SQL has been reviewed.
PAIRS = "eb66623973fcfbf16a002f5aa9a52266247d36fdeadd08667e09ec889899e30c"


def digest(obj):
    return sha256(json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def archived(name):
    path = OLD / f"new-{name}-probe"
    data = path.with_suffix(".json").read_bytes()
    require(sha256(data).hexdigest() == ARCHIVES[name], ("archive changed", path))
    spec = spec_from_file_location(name, path.with_suffix(".py"))
    probe = module_from_spec(spec)
    spec.loader.exec_module(probe)
    return probe, json.loads(data)


def compare(args, empty):
    before = sha256(args.binary.read_bytes()).hexdigest()
    sql, old_sql = archived("sql")
    pl, old_pl = archived("pl")
    require(old_pl["parserSha256"] == old_sql["parserSha256"], "inconsistent baseline")
    records = []
    for original in old_sql["records"] + old_pl["cases"]:
        text = original["sql"]
        family = original.get("family", "CreateFunctionStmt")
        raw = sql.call(args.binary, "--postgres-grammar", text)
        require(raw["status"] == "grammar-accepted" and raw["statementFamilies"] == [family]
                and raw["postgresqlCommit"] == COMMIT and raw["sql"] == text, text)
        response = sql.call(args.binary, "--postgres-typed", text)
        row = dict(sql=text, family=family, previous=original.get("status", original.get("typed")),
                   grammar=raw["status"], current=response["status"], native=original["native"])
        records.append(row)
        if original.get("name") == "shadow":
            require(row["native"]["create"] == "42804" and row["current"] == "typed-unavailable", row)
            continue
        require(response["status"] == "typed", row)
        item, = response["statements"]
        form = item["canonical"]
        again, = sql.call(args.binary, "--postgres-typed", form)["statements"]
        require(item["ast"] == again["ast"] and again["canonical"] == form, row)
        if row["previous"] == "typed":
            require(original["canonical"] == form, row)
        row.update(canonical=form, astSha256=digest(item["ast"]), exactRoundTrip=True,
                   initial=item["static"]["status"])
        p = subprocess.run([args.binary, "--postgres-typed", "--schema", empty], input=text,
                           text=True, capture_output=True, check=True, timeout=60)
        supplied, = json.loads(p.stdout)["statements"]
        require(not p.stderr and supplied["ast"] == item["ast"] and supplied["canonical"] == form, row)
        row["tablesOnly"] = supplied["static"]["status"]
    positive, control = records[:-1], records[-1]
    pairs = [(r["sql"], r["canonical"]) for r in positive]
    require(len(pairs) == 32 and digest(pairs) == PAIRS, "unreviewed statements")
    require(Counter(r["previous"] for r in positive) == {"typed": 13, "typed-unavailable": 19}, "prior")
    with local_cluster(args.local_bin) as db:
        db.execute("CREATE ROLE syntax_probe NOLOGIN")
        db.execute("GRANT USAGE, CREATE ON SCHEMA public TO syntax_probe")
        db.execute("SET ROLE syntax_probe")
        config = db.execute("""SELECT current_setting('server_version_num')::integer,
            current_setting('standard_conforming_strings'),current_setting('server_encoding'),
            current_setting('check_function_bodies'),rolsuper FROM pg_roles WHERE rolname=current_user""").fetchone()
        require(config == (160015, "on", "UTF8", "on", False), config)
        for r in positive[:26]:
            alter = r["family"] == "AlterTableStmt"
            require(r["native"]["sqlstate"] == "00000", r)
            for key in ("sql", "canonical"):
                require(sql.observe(db, r[key], alter) == r["native"], r)
        db.execute("RESET ROLE")
        db.execute("CREATE ROLE regular NOLOGIN")
        db.execute("CREATE SCHEMA ptest AUTHORIZATION regular")
        db.execute("SET ROLE regular")
        db.execute("SET search_path = ptest, pg_catalog")
        for r in positive[26:]:
            require(r["native"] == dict(create="00000", invoke="00000", value=20), r)
            for key in ("sql", "canonical"):
                require(pl.observe(db, r[key]) == r["native"], r)
        require(pl.observe(db, control["sql"]) == control["native"], control)
    require(before == sha256(args.binary.read_bytes()).hexdigest(), "parser changed")
    counts = {key: Counter(r[key] for r in positive) for key in ("previous", "current", "initial", "tablesOnly")}
    print(counts)
    return dict(parserSha256=before, priorParserSha256=old_sql["parserSha256"], postgres=config[0],
                archivedSha256=ARCHIVES, pairsSha256=PAIRS, alterSetup=sql.SETUP,
                counts=counts, records=positive, negativeControl=control)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, required=True)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--report-json", type=Path, required=True)
    args = p.parse_args()
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "tables.json"
        path.write_text('{"tables":[]}')
        report = compare(args, path)
    args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
