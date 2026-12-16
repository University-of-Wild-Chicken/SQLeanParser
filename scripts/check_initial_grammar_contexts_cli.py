#!/usr/bin/env python3
"""Replay stock utility and CYCLE witnesses on a disposable PostgreSQL 16.15 cluster."""
import argparse
from collections import Counter
from contextlib import nullcontext
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_definitions_cli import typed
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes

# Pinned before executing either form. Whole-database maintenance and
# subscription option checks need top-level admission outside a transaction.
CYCLE = {5427, *range(5435, 5464)} - {5443, 5455}
MISSING_TYPE = {5442, 5454}
SUPPLIED_OPTIONS = {
    137, 270, 330, 332, 616, 617, 621, 645, 646, 652, 2058, 2265, 2791, 2792,
    4227, 4231, 4233, 4236, 4817, 4819, 18202, 18221, 18222, 18223, 18224, 18229, 18231,
}
MOVES = {230, 234, 242, 697, 698, 705, 706, 720, 721}
INDEX = {120, 270, 4227, 4231, 4233, 4234, 4236, 4814, 4817, 4819, 4820, 4821,
         18202, 18221, 18222, 18223, 18224, 18229, 18231}
SCHEMA = {568, 570, 571, 572, 575, 576, 577, 578, 579, 581, 583, 584}
UTILITIES = {114, 135, 137, 328, 330, 332, 597, 604, 615, 616, 617, 621, 645, 646, 652,
             2058, 2159, 2239, 2265, 2269, 2274, 2281, 2669, 2670, 2675, 2791, 2792,
             2793, 2794, 2961, 2962, 2963, 4444, 4575, 4576, 6463}
REVIEWED = 'c4d5f66d77769f0f0d0654fabff6b9cd183ecf20b2d331788d935958357c2ac8'
EXPECTED = {'42601': 30, '42704': 14, '42P01': 11, '22007': 9, '42804': 8, '00000': 7,
            '3F000': 6, '22P02': 4, '0A000': 4, '42P10': 2, '42P13': 2, '23505': 2,
            '42P07': 1, '58P01': 1, '42P17': 1, '22023': 1, '42701': 1}


def reviewed(binary):
    inputs = probes() + probes(True)
    pairs = []
    for i in sorted(CYCLE | MOVES | INDEX | SCHEMA | UTILITIES):
        r = inputs[i]
        require(r["mode"] == "default", i)
        pairs.append((i, r["sql"], typed(binary, r["sql"])[1]))
    digest = hashlib.sha256(json.dumps(pairs, separators=(",", ":")).encode()).hexdigest()
    require(len(pairs) == 104 and digest == REVIEWED, ("unreviewed grammar probes", digest))
    return pairs


def observe(db, i, sql, model):
    import psycopg
    if i in (4575, 4576):
        # Neither a URI nor a libpq keyword/value string.
        require("CONNECTION 'value_1'" in sql, i)
    top = i in INDEX or i in (604, 4575, 4576)
    try:
        with nullcontext() if top else db.transaction(force_rollback=True):
            cycle = i in CYCLE or (i == 0 and sql.startswith("WITH "))
            command = "PREPARE check_cycle AS " + sql if cycle else sql
            cursor = db.execute(command)
            if i == 137:
                columns = [(f.name, f.type_code) for f in cursor.description]
                require(columns == [(c["name"], 25) for c in model["outputColumns"]]
                        and all(c["type"] == "text" for c in model["outputColumns"])
                        and model["commandTag"] == "SHOW" and cursor.fetchall(), (sql, model))
            elif i == 135:
                require(model["commandTag"] == "RESET" and model["catalogUnchanged"], model)
            elif i in (597, 615):
                entries = model["outputSessionSettings"]["entries"]
                zone, = [e["current"]["display"] for e in entries if e["name"].lower() == "timezone"]
                require(db.execute("SHOW timezone").fetchone() == (zone,), (sql, zone))
            elif i in (120, 4234, 4820):
                action, target = {120: ("reindex system", "postgres"), 4234: ("reindex database", "postgres"),
                                  4820: ("cluster", "")}[i]
                require(model["initialAdministration"]["maintenance"] == {"action": action, "target": target}, model)
            else:
                raise AssertionError(("unexpected success", sql))
    except psycopg.Error as error:
        return error.sqlstate
    return "00000"


def check(db, binary, i, sql, canonical, empty):
    model, actual = typed(binary, sql)
    require(actual == canonical and model["status"] in ("valid", "invalid"), (i, sql, model))
    explicit, rendered = typed(binary, sql, empty)
    require(rendered == canonical, (i, sql, rendered))
    cycle = i in CYCLE or (i == 0 and sql.startswith("WITH "))
    utility = i in SUPPLIED_OPTIONS or (
        i == 0 and sql.startswith(("SET TIME ZONE INTERVAL ", "SET NAMES ", "CLUSTER ")))
    if cycle and i not in MISSING_TYPE:
        require(explicit["profile"] == "sqlean-basic-select-v0.37" and
                explicit["status"] == "invalid" and
                explicit["diagnostic"]["code"] == model["diagnostic"]["code"], (i, sql, explicit, model))
    elif i == 2669:
        require(explicit["status"] == "invalid" and explicit["diagnostic"]["code"] == "base_type.io"
                and explicit["staticContract"]["resolution"] == "catalog-independent-refutation"
                and model["diagnostic"]["code"] == "postgresql.3F000", (i, sql, explicit, model))
    elif i == 4444:
        # Every detailed ALTER TYPE transition excludes the first unknown
        # attribute. The schema lookup still determines the first SQLSTATE.
        require(explicit["status"] == "invalid" and explicit["diagnostic"]["code"] == "base_type.attribute"
                and explicit["staticContract"]["resolution"] == "catalog-independent-refutation"
                and model["diagnostic"]["code"] == "postgresql.3F000", (i, sql, explicit, model))
    elif utility:
        require(explicit["profile"] == "sqlean-pg16-utility-options-v0.1" and
                explicit["status"] == model["status"], (i, sql, explicit, model))
        if i == 137:
            require(explicit["commandTag"] == model["commandTag"] == "SHOW" and
                    explicit["outputColumns"] == model["outputColumns"], (i, sql, explicit, model))
        else:
            require(explicit["status"] == "invalid" and
                    explicit["diagnostic"]["code"] == model["diagnostic"]["code"], (i, sql, explicit, model))
    else:
        require(explicit["status"] == "unsupported", (i, sql, explicit))
        if i in MISSING_TYPE:
            require(explicit["diagnostic"]["code"] == "cycle_mark", (i, sql, explicit))
    state = observe(db, i, sql, model)
    expected = "00000" if model["status"] == "valid" else model["diagnostic"]["code"].removeprefix("postgresql.")
    require(state == expected, (i, sql, state, model))
    return state


def run(binary, bins):
    import psycopg
    pairs = reviewed(binary)
    with TemporaryDirectory() as tmp, connection(argparse.Namespace(local_bin=bins)) as pg, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres", autocommit=True) as db:
        require(db.info.server_version == 160015, "requires a disposable PostgreSQL 16.15 installation")
        db.execute("SET statement_timeout = '30s'")
        db.execute("LOAD 'plpgsql'")
        libdir = bins.parent / "lib"
        require(libdir.is_dir() and not any((libdir / f).exists() for f in ("value_1", "value_1.so")), libdir)
        require(db.execute("SHOW dynamic_library_path").fetchone() == ("$libdir",), "unexpected library path")
        empty = Path(tmp) / "empty.json"
        empty.write_text('{"tables":[]}')
        counts = Counter()
        for i, source, canonical in pairs:
            state = check(db, binary, i, source, canonical, empty)
            require(check(db, binary, i, canonical, canonical, empty) == state, (i, source))
            counts[state] += 1
        require(counts == EXPECTED, counts)
        for i, source, expected in [
                (597, "SET TIME ZONE 'east_4'", "00000"),
                (0, "SET TIME ZONE INTERVAL 'mystery_7' MINUTE", "22007"),
                (0, "SET NAMES 'bogus_8'", "22023"),
                (0, "CREATE TYPE some_missing.t", "3F000"),
                (0, "CREATE SCHEMA s CREATE SEQUENCE a CREATE SEQUENCE a", "42P07"),
                (0, "CREATE SCHEMA s CREATE INDEX ON tab(i)", "42P01"),
                (0, "CREATE TYPE abc AS ENUM ('blue', 'red', 'blue')", "23505"),
                (0, "CLUSTER (FORMAT csv) unknown_relation", "42601"),
                (0, "ALTER TABLE ALL IN TABLESPACE absent OWNED BY CURRENT_USER SET TABLESPACE pg_default", "42704"),
                (0, "WITH q AS (SELECT) CYCLE k SET m TO TRUE DEFAULT 2.5 USING p SELECT 1", "42804")]:
            canonical = typed(binary, source)[1]
            for sql in (source, canonical):
                require(check(db, binary, i, sql, canonical, empty) == expected, sql)
        for sql in ["SET TIME ZONE INTERVAL 'year_5'", "SET NAMES 'latin_1'", "SET NAMES 'win_1252'",
                    "CREATE TYPE ordinary", "CREATE TYPE abc AS ENUM ('x','y')", "CREATE TYPE s AS RANGE (subtype=int4)",
                    "CREATE SCHEMA s CREATE TABLE t OF pg_class", "CREATE EXTENSION plpgsql"]:
            require(typed(binary, sql)[0].get("refutation") != "initial-utility", sql)
    print("PASS: 104 reviewed utility and CYCLE pairs, ten controls, eight exclusions", dict(counts))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    run(args.binary.resolve(), args.local_bin.resolve())
