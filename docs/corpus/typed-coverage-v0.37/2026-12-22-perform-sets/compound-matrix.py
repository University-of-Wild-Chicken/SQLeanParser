"""Exercise precedence, parentheses, ordering and limits in two PL/pgSQL statements."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_plpgsql_perform_sets_cli import local_cluster, native, typed


def statements():
    ops = [op + suffix for op in ("UNION", "INTERSECT", "EXCEPT") for suffix in ("", " ALL")]
    tails = ["", " LIMIT 1 OFFSET 1", " FETCH FIRST 1 ROW WITH TIES"]
    for op1, op2, nested, tail in product(ops, ops, (False, True), tails):
        right = f"SELECT 1 {op2} SELECT 1"
        if nested:
            right = f"({right})"
        yield f" {op1} {right} ORDER BY 1{tail}"


def replay(db, binary, path):
    rows = []
    db.execute("SET plpgsql.check_asserts = on")
    for suffix in statements():
        reference = "SELECT 2 AS v" + suffix
        result = [row[0] for row in db.execute(reference)]
        first = str(result[0]) if result else "NULL"
        for command, test in (
            ("PERFORM 2 AS v", f"GET DIAGNOSTICS n = ROW_COUNT; ASSERT n = {len(result)};"),
            ("SELECT 2 AS v INTO i", f"ASSERT i IS NOT DISTINCT FROM {first};"),
        ):
            sql = ("DO $$ DECLARE i int; n bigint; BEGIN " + command + suffix + "; "
                   + test + " ASSERT FOUND IS " + ("TRUE" if result else "FALSE") + "; END $$")
            native(db, sql)
            item = typed(binary, path, sql)
            canonical = item["canonical"]
            native(db, canonical)
            rendered = typed(binary, path, canonical)
            assert item["ast"] == rendered["ast"] and rendered["canonical"] == canonical, sql
            for parsed in (item, rendered):
                if "inlineCompilation" in parsed["static"]:
                    source = parsed["static"]["inlineCompilation"].pop("source")
                    assert source and source in parsed["source"]
            assert item["static"] == rendered["static"], sql
            rows.append([sql, canonical, result, item["static"]["status"]])
    return rows


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path(".lake/build/bin/sqlean"))
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        assert str(db.execute("SHOW server_version_num").fetchone()[0]) == "160015"
        path = Path(tmp) / "schema.json"
        path.write_text('{"tables":[]}')
        rows = replay(db, args.binary, path)
    assert len(rows) == len({r[0] for r in rows}) == 432
    digest = sha256(json.dumps(rows, separators=(",", ":")).encode()).hexdigest()
    print(json.dumps(dict(parserSha256=sha256(args.binary.read_bytes()).hexdigest(),
                          rowsSha256=digest, serverVersionNum=160015, typed=len(rows),
                          static={s: sum(r[-1] == s for r in rows) for s in sorted({r[-1] for r in rows})},
                          originalAndCanonicalExecuted=len(rows), roundTrip=len(rows)), indent=2))


if __name__ == "__main__":
    main()
