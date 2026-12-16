#!/usr/bin/env python3
"""Check int4 input and evaluation order for PostgreSQL array subscripts."""
import argparse
from pathlib import Path

from check_assurance_cli import EXE
from check_initial_routine_options_cli import typed, assurance
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require

CASES = [
    ("'1'", None), ("NULL", None), ("'0xff'", None), ("' 1_0 '", None),
    ("'2147483647'", None), ("'-2147483648'", None), ("2.4", None),
    ("'1':", None), (":'2'", None), ("'1':'2'", None), ("'2']['0'", None),
    ("'not_integer'", "22P02"), ("'1.5'", "22P02"),
    ("'2147483648'", "22003"), ("'-2147483649'", "22003"),
    ("'a':'2147483648'", "22P02"), ("'2147483648':'a'", "22003"),
    ("'bad':missing", "22P02"), (":'bad'", "22P02"), ("'bad':", "22P02"),
    ("'1']['bad'", "22P02"), ("""'bad' COLLATE "C" """, "22P02"),
    ("'bad':true", "22P02"), ("'1':'bad'", "22P02"),
]
BLOCKS = [("'2'", None), ("'bad'", "22P02"), ("'2147483648'", "22003")]


def static(binary, text, code):
    item = typed(binary, text)
    printed = typed(binary, item["canonical"])
    require(item["ast"] == printed["ast"] and printed["canonical"] == item["canonical"], text)
    for sql, model in [(text, item), (item["canonical"], printed)]:
        for tier, ok, bad in [("contract", "valid", "invalid"), ("checked", "checked", "rejected")]:
            direct = assurance(binary, sql, tier)
            # The legacy expanded query checker deliberately refuses subscripts.
            # The independent contract and typed script check the conversion.
            if tier == "checked" and "query" in model["ast"]:
                require(direct["status"] == "rejected" and
                        direct["diagnostic"]["code"] == "expanded.rejected", (sql, direct))
                continue
            require(direct["status"] == (bad if code else ok), (sql, direct))
            if code:
                require(direct["diagnostic"]["code"] == "postgresql." + code, (sql, direct))
        outer = model["static"]
        result = outer.get("bodyAssurance", outer)
        require(result["status"] == ("invalid" if code else "valid"), (sql, result))
        if code:
            require(result["diagnostic"]["code"] == "postgresql." + code, (sql, result))
    return text, item["canonical"]


def native(db, text, block):
    import psycopg
    if not block:
        reply = db.pgconn.prepare(b"", text.encode())
        if reply.status == psycopg.pq.ExecStatus.COMMAND_OK:
            return None
        return reply.error_field(psycopg.pq.DiagnosticField.SQLSTATE).decode()
    try:
        with db.transaction(force_rollback=True):
            db.execute(text)
        return None
    except psycopg.Error as error:
        return error.sqlstate


def queries():
    for x, state in CASES:
        yield f"SELECT (ARRAY[1,2])[{x}]", state, False
    for x, state in BLOCKS:
        yield f"DO $$ DECLARE a integer[] := ARRAY[1,2]; BEGIN a[{x}] := 4; END $$", state, True


def main():
    import psycopg
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    args = p.parse_args()
    with connection(args) as pg, psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1],
                                                 dbname="postgres", autocommit=True) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        for sql, code, block in queries():
            for form in static(args.binary, sql, code):
                actual = native(db, form, block)
                require(actual == code, (form, actual, code))
    print(f"{len(CASES)} SELECT and {len(BLOCKS)} PL/pgSQL array assignment pairs matched PG16.15")


if __name__ == "__main__":
    main()
