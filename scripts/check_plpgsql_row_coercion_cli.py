#!/usr/bin/env python3
"""Compare assignment, explicit cast and positional row returns on PG16.15."""
import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import typed as render
from check_plpgsql_row_entry_cli import MODES, PL, sources
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance


TYPES = ("integer", "smallint", "bigint", "text", "varchar", "varchar(3)", "char(3)", "char(6)",
         "boolean", "numeric", "double precision", "real")
WIDTHS = [("integer",), ("text",), ("integer", "varchar", "text"), ("integer", "varchar", "integer", "bigint")]
LAYOUTS = [*product(TYPES, repeat=2), *WIDTHS]
LABELS = (
    (("smallint", "integer"), 32768, "bad"),
    (("smallint", "integer", "text"), 32768, "bad"),
    (("smallint", "boolean"), 32767, "of"),
    (("boolean", "char(3)"), 2, "Y"),
    (("text", "boolean"), 0, "o"),
    (("char(3)", "integer"), 12, "-2147483648"),
    (("varchar", "smallint"), 2147483647, "32768"),
    (("integer", "bigint"), 1, "+9223372036854775807"),
    (("integer", "bigint"), 1, "-9223372036854775809"),
    (("char(2)", "char(3)"), 123, "æ𐌀好"),
    (("char(2)", "char(3)"), 1, "æ𐌀好 "),
    (("text", "char(3)"), 1, "æ𐌀好a"),
    (("varchar(1)", "varchar(1)"), 12, "æ𐌀"),
    (("text", "integer"), 99, " -7 "),
    (("integer",), 1, "bad"),
)
PIN = "3fd0bc0e58ac4f4cd9d9b4622d37cd2f48975a9f3d62f93bb6b6e587b84a40e0"


def declared(layout):
    columns = [dict(name=k, type=t) for k, t in zip("xyzw", layout)]
    return dict(tables=[], plpgsqlCompositeTypes=[
        dict(schema="public", name="compostype", exposeUnqualified=True, columns=columns)])


def install(db, env):
    # Only constant labels and types from the reviewed layouts reach this DDL.
    cols = env["plpgsqlCompositeTypes"][0]["columns"]
    db.execute("CREATE TYPE compostype AS (" + ", ".join(c["name"] + " " + c["type"] for c in cols) + ")")
    observed = db.execute("""SELECT attname FROM pg_attribute
        WHERE attrelid='compostype'::regclass AND attnum>0 AND NOT attisdropped ORDER BY attnum""").fetchall()
    require([x for x, in observed] == [c["name"] for c in cols], cols)


def native(db, q):
    with db.transaction(force_rollback=True):
        require(db.execute(q).statusmessage == "CREATE FUNCTION", q)
        try:
            data = db.execute("SELECT row_to_json(t)::text FROM compos() AS t").fetchall()
        except psycopg.Error as exc:
            require(exc.sqlstate in ("22001", "22003", "22P02", "42804", "42846"), (q, exc))
            return dict(sqlstate=exc.sqlstate)
        return dict(sqlstate="00000", rows=[list(json.loads(x).values()) for x, in data])


def check(binary, path, q, doc, expected):
    state = expected["sqlstate"]
    for tier, status in (("contract", "valid" if state == "00000" else "invalid"),
                         ("checked", "checked" if state == "00000" else "rejected")):
        body = assurance(binary, q, tier, path)
        creation = body.pop("creationAssurance")
        require(creation["status"] == "unsupported" and body["stage"] == "plpgsql-body"
                and body["status"] == status and body["externalConditions"], (q, body))
        require(json.dumps(body.get("rowInvocation"), sort_keys=True) == json.dumps(expected, sort_keys=True), (q, expected, body))
        if state != "00000":
            require(body["diagnostic"]["code"] == "postgresql." + state, body)
        if tier == "contract":
            require(doc == dict(creation, bodyAssurance=body), (q, body, doc))


def replay(args, path, db, layout, pairs, prior):
    env = declared(layout)
    expected = dict(operation="row-construction", type="compostype", columns=list("xyzw"[:len(layout)]))
    left, right = [typed(args.binary, path, list(sql), env) for sql in zip(*pairs, strict=True)]
    result = Counter()
    with db.transaction(force_rollback=True):
        install(db, env)
        for texts, x, y in zip(pairs, left, right, strict=True):
            require(x["ast"] == y["ast"] and x["static"] == y["static"], (layout, texts, x, y))
            obs = [native(db, q) for q in texts]
            require(obs[0] == obs[1], (texts, obs))
            doc = x["static"]
            state = obs[0]["sqlstate"]
            result[state] += 1
            if args.baseline:
                body = doc["bodyAssurance"]
                if body["status"] == "unsupported":
                    prior["unsupported"] += 1
                elif body["status"] == "valid" and state != "00000":
                    prior["incorrectAcceptance"] += 1
                elif body["status"] == "invalid" and body["diagnostic"]["code"] == "plpgsql_record_result":
                    prior["genericRejection"] += 1
                else:
                    require((body["status"] == "valid" and state == "00000") or
                            body.get("diagnostic", {}).get("code") == "postgresql." + state, (body, obs))
                    prior["preserved"] += 1
            else:
                for q in texts:
                    check(args.binary, path, q, doc, dict(expected, **obs[0]))
    return result


def variants(binary, pairs):
    rows = []
    for layout, n, label in LABELS:
        group = []
        for key, typed_label in product((3086, 3128), (False, True)):
            q = pairs[(PL, key)][0].replace("(1, 'hello')", f"({n}, '{label}'" +
                                           ("::varchar)" if typed_label else ")"))
            group.append((q, render(binary, q)["canonical"]))
        rows.append((layout, group))
    require(digest(rows) == PIN, ("changed controls", digest(rows)))
    return rows


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", required=True)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    pairs = sources(args.binary)
    declarations = [pairs[(PL, line)] for line in MODES]
    controls = variants(args.binary, pairs)
    counts, extra, prior = Counter(), Counter(), Counter()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, "expected PG16.15")
        path = Path(tmp) / "rows.json"
        for layout in LAYOUTS:
            counts.update(replay(args, path, db, layout, declarations, prior))
        require(counts == {"42804": 589, "22P02": 168, "00000": 103, "22001": 24, "42846": 4}, counts)
        print("Row constructor replay", counts, prior)
        if args.baseline:
            require(prior == {"unsupported": 226, "incorrectAcceptance": 12,
                              "genericRejection": 142, "preserved": 508}, prior)
            return
        for layout, group in controls:
            extra.update(replay(args, path, db, layout, group, prior))
        require(extra == {"00000": 30, "22003": 13, "22P02": 8, "22001": 6, "42846": 3}, extra)
        print("Row constructor controls", extra)


if __name__ == "__main__":
    main()
