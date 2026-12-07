#!/usr/bin/env python3
"""Compare ALTER OPERATOR option value forms and grammar-action rejections to PostgreSQL 16."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_operator_objects_cli import ALTER, OWNER, PATH, PROFILE, READER, bootstrap, snapshot
from check_postgresql_cli import ROOT, connection


def cohorts(pg):
    rows = [json.loads(l) for l in (ROOT/"fixtures/statement_families/concrete.jsonl").read_text().splitlines()]
    generated = json.loads((ROOT/"fixtures/postgresql_grammar/synthetic.json").read_text())
    for source, expected_count, expected_errors in [(rows,13,0),(generated,50,44)]:
        cases = [r["sql"] for r in source if r["grammar_family"] == "AlterOperatorStmt"]
        assert len(cases) == expected_count
        errors = 0
        for sql in cases:
            # gram.y oper_argtypes explicitly rejects its one-operand production.
            signature = sql.split(" SET ",1)[0]
            if source is generated and "," not in signature:
                assert invoke(["--postgres"],stdin=sql).returncode != 0, sql
                native(pg,sql,"42601")
                errors += 1
            else:
                normalized = canonical(sql)
                assert canonical(normalized) == normalized, sql
        assert errors == expected_errors
    return [sql for sql in (r["sql"] for r in rows if r["grammar_family"] == "AlterOperatorStmt")
            if "NEGATOR = " in sql or "COMMUTATOR = " in sql]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin",required=True)
    with connection(parser.parse_args()) as pg, TemporaryDirectory() as tmp:
        assert int(native(pg,"SHOW server_version_num")) // 10000 == 16
        bootstrap(pg)
        native(pg,PATH+f"SET ROLE {OWNER};CREATE OPERATOR app.=== (LEFTARG=boolean,RIGHTARG=boolean,FUNCTION=booleq)")
        special = cohorts(pg)
        assert len(special) == 4
        path = Path(tmp) / "state.json"
        checks = [(s,"42601",OWNER) for s in special] + [
            (ALTER+"(RESTRICT = 'eqsel', JOIN = 'eqjoinsel')",None,OWNER),
            (ALTER+"(JOIN = NONE, RESTRICT = 'eqsel')",None,OWNER),
            (ALTER+"(RESTRICT = 'eqsel')","42501",READER),
            (ALTER+"(NEGATOR = OPERATOR(app.!==))","42601",READER),
            (ALTER+"(COMMUTATOR = +)","42601",OWNER),
            (ALTER+"(RESTRICT = 32.5)","42601",OWNER),
            ("ALTER OPERATOR app.=== (SETOF INT, INT) SET (RESTRICT = 'eqsel')",None,OWNER),
            ("ALTER OPERATOR app.=== (bigint, integer) SET (RESTRICT = 32.5)","42883",OWNER),
        ]
        for sql,code,actor in checks:
            for form in (sql,canonical(sql)):
                before = snapshot(pg,actor)
                path.write_text(json.dumps({"tables":[],"operatorObjectState":before}))
                result = invoke(["--assurance","contract","--schema",str(path)],stdin=form)
                doc = json.loads(result.stdout)
                status = "invalid" if code else "valid"
                assert (doc["status"],doc["profile"],result.returncode) == (status,PROFILE,EXIT_CODES[status]), (form,doc)
                native(pg,PATH+f"SET ROLE {actor};"+form,code)
                expected = doc["outputOperatorObjectState"] if code is None else before
                for k,v in snapshot(pg,actor).items():
                    assert expected[k] == v, (form,k,v)
        print(f"PostgreSQL 16 matched {2*len(checks)} ALTER OPERATOR estimator catalog and error comparisons, "
              "13 original and 50 generated cases including 44 grammar-action rejections")


if __name__ == "__main__":
    main()
