#!/usr/bin/env python3
"""Verify missing COPY relations against PostgreSQL 16.15 over client streams."""
import argparse
from collections import Counter
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import COMMIT, require
from check_vendored_postgresql_cli import collect


STREAMS = "ccd052b04cac342377071dc9165587df0e32dd12129585e8949d5091099ef511"
SOURCE = "5140779035c628d8a45943ec870777261dd2c42c3d8cab7af02e81cc50aa3072"
FORMS = "2a2aaa0ccf5ef4638d16c1b4a7bf1475a8671428a91fb191eab4795d557ac203"
BEFORE = "e108ef0b0e97dccd4805aea2f7a40c66d4930f6e05aee587594785a4d327724f"
SAME = "4eadc0d2d50a2c5fd949a83585a878df4682dd4252ec15f471a1f1c8878922b9"
MISSING = "975f28d484ea0e7567e1c1b6441a81443302640c70ed38ce600e3cbf72d7f0c7"
# Positions in the sorted, digest-pinned COPY slices, before filtering.
REJECTED = {16, 19, 20, 21, 24, 25, 26, 38, 39, 40, 41, 46, 63, 64, 65, 66, 75, 76,
            77, 79, 80, 84, 85, 86, 87, 95, 96, 97, 98, 125, 127, 146, 192, 194, 195,
            228, 229, 230, 231, 253, 254, 262}
RETAINED = {0, *range(4, 10), 13, 14, 15, 140, *range(148, 166), 177, 178, 188, 190,
            196, 197, 198, 199, 204, 205, 207, 217, 218, 219, 220, 221, 224, 247, 248}
EMPTY = {"tables": []}


def corpus():
    commit, _, sources, _ = collect()
    rows = sorted(q for q in sources if re.match(r"^\s*copy\b", q, re.I))
    require(commit == COMMIT and len(rows) == 267 and digest(rows) == SOURCE, "changed COPY sources")
    require(len(REJECTED) == 42 and len(RETAINED) == 48 and not REJECTED & RETAINED, "COPY groups")
    return [(i, q) for i, q in enumerate(rows) if i not in REJECTED]


def changed():
    queries = [q for i, q in corpus() if i not in RETAINED]
    require(len(queries) == 177 and digest(queries) == MISSING, "changed COPY cohort")
    return {q: ("invalid", "copy.missing_relation") for q in queries}


def missing(row, path):
    proof = row["staticContract"]
    require(row["status"] == proof["status"] == "invalid" and
            row["refutation"] == "closed-copy-target" and row["evidence"] == "none" and
            code(row) == proof["obstruction"] == "copy.missing_relation" and
            proof["kind"] == "copy-prerequisites" and proof["resolution"] == "closed-tables" and
            proof["stage"] == "catalog-check" and proof["obligations"] == [] and
            proof["missingRelation"] == path and path and
            row["externalConditions"] == proof["conditions"] and proof["conditions"] and
            "copyColumns" not in row and "copyOptions" not in row and "outputColumns" not in row, row)


def pending(row):
    proof = row["staticContract"]
    require(row["status"] == proof["status"] == "unsupported" and code(row) == "copy.catalog" and
            proof["resolution"] == "lookup" and proof["obligations"] == [
                dict(field="copyState", type="CopyContract.State")] and "refutation" not in row, row)


def observe(db, sql):
    # Only pinned protocol text or explicitly constructed stream controls
    # reach this helper. Never supply a server path or a program to COPY.
    require(re.search(r"\b(?:FROM|TO)\s+STD(?:IN|OUT)\b", sql, re.I) and
            not re.search(r"\bPROGRAM\b|\b(?:FROM|TO)\s+(?:E?'|\$)", sql, re.I), sql)
    try:
        with db.transaction(force_rollback=True):
            with db.cursor().copy(sql) as stream:
                if not re.search(r"\bFROM\s+STD(?:IN|OUT)\b", sql, re.I):
                    for _ in stream:
                        pass
    except psycopg.Error as error:
        return error.sqlstate
    return "00000"


def protocol(sql, channel, input_mode):
    if channel == "file":
        require(sql.count("'/dev/null'") == 1, sql)
        return sql.replace("'/dev/null'", "STDIN" if input_mode else "STDOUT")
    require(channel == "protocol" and "/dev/null" not in sql, sql)
    return sql


def check_corpus(args, path, db):
    rows = corpus()
    queries = [q for _, q in rows]
    forms, reports = paired(args.binary, path, EMPTY, queries)
    require(digest(forms) == FORMS, "unreviewed COPY rendering")
    require(digest([r for (i, _), r in zip(rows, reports, strict=True) if i in RETAINED]) == SAME,
            "changed earlier COPY judgments")
    if args.baseline:
        require(digest(reports) == BEFORE, "changed COPY baseline")
    counts, pairs, observations = Counter(), [], []
    for (i, sql), rendered, report in zip(rows, forms, reports, strict=True):
        pairs.append((i, sql, rendered))
        if i in RETAINED:
            continue
        proof = report["staticContract"]
        if args.baseline:
            pending(report)
        else:
            if proof["subject"]["kind"] == "relation":
                target = proof["subject"]["path"]
                require(len(target) == 1 and target[0].lower() in sql.lower(), (sql, target))
            else:
                # First base source in the 17 pinned, unqualified query
                # and mutation forms, including the left arm of UNION.
                root = re.search(r'\b(?:FROM|INTO|UPDATE) [(]?"([a-z0-9_]+)"', rendered)
                require(root is not None, rendered)
                target = [root.group(1)]
            missing(report, target)
        channel, input_mode = proof["channel"], proof["input"]
        counts[channel if channel == "file" else "protocol_input" if input_mode else "protocol_output"] += 1
        for text in (sql, rendered):
            stream = protocol(text, channel, input_mode)
            observations.append((i, stream))
    # COPY FROM STDOUT is an input operation despite the endpoint spelling.
    require(counts == {"protocol_input": 101, "protocol_output": 51, "file": 25}, counts)
    require(digest(observations) == STREAMS, "changed COPY protocol controls")
    for i, stream in observations:
        require(observe(db, stream) == "42P01", (i, stream))
    direct(args.binary, path, pairs, reports)
    require((forms, reports) == paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), queries),
            "empty raw variables changed COPY")
    return counts


def generated(args, path, db):
    from check_postgresql_production_pairs_cli import probes
    inputs = probes()
    ids = [54, 1188, 1190, 1191, 1193, 1194, 1196, 1208, 1211, 1213, 1214, 1215, 1224, 1731, 1732]
    sql = [inputs[i]["sql"] for i in ids]
    forms, reports = paired(args.binary, path, EMPTY, sql)
    pairs = list(zip(ids, sql, forms, strict=True))
    require(digest(pairs) == "035c06a77b7f52afe4d0e3f952ddc4cc1dd0e180618aeff2e46b24695f760551",
            "changed generated COPY targets")
    for (i, source, form), report in zip(pairs, reports, strict=True):
        if args.baseline:
            pending(report)
        else:
            missing(report, ["witness_1"])
        for text in [source, form]:
            stream = text.replace("FROM 'value_1'", "FROM STDIN") if i == 1193 else text
            require(observe(db, stream) == "42P01", (i, stream))
    direct(args.binary, path, pairs, reports)


def controls(args, path, db):
    def tables(name):
        return dict(tables=[dict(name=name, schema="public", exposeUnqualified=True,
                                 columns=[dict(name="id", type="int")])])

    def case(schema, sql, state, target=None):
        (form,), (report,) = paired(args.binary, path, schema, [sql])
        direct(args.binary, path, [(0, sql, form)], [report])
        if args.baseline or target is None:
            pending(report)
        else:
            missing(report, target)
        require(observe(db, sql) == observe(db, form) == state, (sql, state))

    db.execute("CREATE TABLE t(id integer)")
    known = tables("t")
    for sql in ["COPY q FROM STDIN", "COPY (SELECT * FROM ONLY q) TO STDOUT",
                "COPY (SELECT * FROM t JOIN q USING (id)) TO STDOUT",
                "COPY (SELECT * FROM t CROSS JOIN q) TO STDOUT",
                "COPY (SELECT id FROM t UNION SELECT id FROM q) TO STDOUT",
                "COPY (SELECT * FROM (SELECT * FROM q) s) TO STDOUT",
                "COPY (SELECT unnest(array[1]) FROM q) TO STDOUT"]:
        case(known, sql, "42P01", ["q"])
    case(known, "COPY private.q TO STDOUT", "3F000", ["private", "q"])
    case(known, 'COPY "MiXeD" TO STDOUT', "42P01", ["MiXeD"])
    case(known, "COPY pg_class TO STDOUT", "00000")
    case(known, "COPY public.pg_class TO STDOUT", "42P01")
    case(known, "COPY pg_catalog.q TO STDOUT", "42P01")
    case(known, "COPY postgres.public.q TO STDOUT", "42P01")
    case(known, "COPY (WITH q AS (SELECT 1 AS id) SELECT id FROM q) TO STDOUT", "00000")
    case(known, "COPY t FROM STDIN", "00000")
    case(known, "COPY (SELECT * FROM t) TO STDOUT", "00000")
    db.execute("CREATE TEMP TABLE q(id int)")
    case(tables("q"), "COPY q FROM STDIN", "00000")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as temp, local_cluster(args.local_bin) as db:
        path = Path(temp) / "schema.json"
        counts = check_corpus(args, path, db)
        generated(args, path, db)
        controls(args, path, db)
    print("PostgreSQL 16.15 COPY", "baseline" if args.baseline else "current",
          "225 accepted slices, 48 retained,", dict(counts), "plus 15 generated cases and 17 controls, using protocol substitutes for paths")


if __name__ == "__main__":
    main()
