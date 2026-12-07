#!/usr/bin/env python3
"""Exercise PostgreSQL raw parse modes through both grammar CLI entry points."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from check_postgresql_grammar_cli import EXE, ROOT, inventory, require, strict_json, validate_report


# parse_toplevel alternatives in the pinned PostgreSQL 16.15 gram.y.
ROOTS = {
    "default": (1, "stmtmulti"),
    "type-name": (2, "Typename"),
    "plpgsql-expr": (3, "PLpgSQL_Expr"),
    "plpgsql-assign1": (4, "PLAssignStmt"),
    "plpgsql-assign2": (5, "PLAssignStmt"),
    "plpgsql-assign3": (6, "PLAssignStmt"),
}
MAIN = ROOT / ".lake/build/bin/sqlean"
ACCEPTED = "grammar-accepted"
REJECTED = "grammar-rejected"


def positives():
    # Exact spans from vendored PostgreSQL regression inputs. Omit PL/pgSQL
    # delimiters which the procedural parser consumes before calling raw_parser.
    path = ROOT / "fixtures/statement_families/sources/postgres/src/test/regress/sql/plpgsql.sql"
    source = path.read_bytes()
    require(hashlib.sha256(source).hexdigest() ==
            "6a581a1cd323dc61ed52799313e3723b9ed6a5eeed458436f5b4a97568d5f4f5",
            "pinned plpgsql.sql source differs")
    lines = source.decode("utf-8").splitlines()
    return {
        "default": [("SELECT 1", "SelectStmt"), ("UPDATE t SET i = 1", "UpdateStmt")],
        "type-name": [(lines[26 - 1].split("\t")[1].removesuffix(","), None),
                      ("timestamp(3) with time zone[]", None),
                      ('/* λ /* nested */ */ "schéma"."T"[] -- fin\n', None)],
        "plpgsql-expr": [(lines[1577 - 1].strip().removeprefix("return ").removesuffix(";"), None),
                         ("", None), ("DISTINCT a FROM t WHERE b ORDER BY a", None),
                         # WITH TIES without ORDER BY is rejected in a C action.
                         ("1 FETCH FIRST ROW WITH TIES", None)],
        "plpgsql-assign1": [(lines[258 - 1].strip().removesuffix(";"), None),
                            ("$1[1:2] = ARRAY[2, 3]", None)],
        "plpgsql-assign2": [(lines[264 - 1].strip().removesuffix(";"), None),
                            ('"récord"."value" := 4 -- λ\n', None)],
        "plpgsql-assign3": [("blk.rec.f := (SELECT 2)", None), ("a.b.c[1] = $2", None),
                            # PostgreSQL assigns nnames in the C entry action.
                            # All three assignment entries admit the same CFG body.
                            ("one_name := 1", None)],
    }


NEGATIVES = {
    "default": "MODE_TYPE_NAME integer",
    "type-name": "numeric(5,2);",
    "plpgsql-expr": "SELECT 1",
    "plpgsql-assign1": "a := 1 +",
    "plpgsql-assign2": "a.b := (",
    "plpgsql-assign3": "a.b.c := 1; SELECT 2",
}


def check_report(report, mode, sql, expected, family, domain):
    # Reuse the original strict protocol for source bytes, token offsets,
    # grammar boundaries and absence of evidence on unsuccessful parses.
    fields = report.copy()
    production, fragment = ROOTS[mode]
    if mode != "default":
        require(fields.pop("parseMode", None) == mode, f"wrong reported mode for {mode}")
        if expected == ACCEPTED:
            require(fields.pop("fragmentRoot", None) == fragment, f"wrong fragment for {mode}")
            require(fields.get("statementFamilies") == [], "fragment counted as a statement")
    validate_report(fields, sql, expected, family=family, domain=domain)
    if expected == ACCEPTED:
        require(fields["productionIds"][0] == production, f"wrong entry production for {mode}")
        require(all(not t["kind"].startswith("MODE_") for t in fields["tokens"]),
                "injected selector was exposed as a source token")


def invoke(args, source=""):
    return subprocess.run(args, input=source, text=True, capture_output=True, timeout=30)


def main():
    domain = inventory()
    count = 0
    for mode, cases in positives().items():
        # Put a rejection first to test continuation and stable JSONL record order.
        batch = [(NEGATIVES[mode], REJECTED, None)] + [(sql, ACCEPTED, family) for sql, family in cases]
        if mode == "type-name":
            batch.append((' /* λ */ "unterminated', REJECTED, None))
        request = "".join(json.dumps({"id": str(i), "sql": sql}, ensure_ascii=False) + "\n"
                          for i, (sql, _, _) in enumerate(batch))
        proc = invoke([EXE, "--mode", mode, "--jsonl"], request)
        require(proc.returncode == 1 and not proc.stderr, f"{mode} batch failed: {proc.stderr}")
        envelopes = [strict_json(line) for line in proc.stdout.splitlines()]
        require(len(envelopes) == len(batch), f"{mode} batch size mismatch")
        for i, ((sql, expected, family), envelope) in enumerate(zip(batch, envelopes)):
            require(set(envelope) == {"id", "result"} and envelope["id"] == str(i),
                    f"{mode} batch response mismatch")
            check_report(envelope["result"], mode, sql, expected, family, domain)
        count += len(batch)

        # Both executables must return the same complete single-source result.
        sql, family = cases[0]
        for command in ([EXE], [MAIN, "--postgres-grammar"]):
            proc = invoke([*command, "--mode", mode, sql])
            require(proc.returncode == 0 and not proc.stderr, f"{mode} single-source failure")
            require(strict_json(proc.stdout) == envelopes[1]["result"], f"{mode} protocol mismatch")
            proc = invoke([*command, "--mode", mode, "--max-transitions", "0", sql])
            require(proc.returncode == 4 and not proc.stderr, f"{mode} exhausted fuel exit code")
            check_report(strict_json(proc.stdout), mode, sql, "inconclusive", family, domain)
            count += 2

    sql = '/* α */\r\n"schéma"."Type"[] -- ω\r\n'
    with tempfile.TemporaryDirectory() as tempdir:
        path = Path(tempdir) / "type name.sql"
        path.write_bytes(sql.encode("utf-8"))
        for command in ([EXE], [MAIN, "--postgres-grammar"]):
            for options, stdin in [(["--file", path, "--mode", "type-name"], ""),
                                   (["--mode", "type-name"], sql)]:
                proc = invoke([*command, *options], stdin)
                require(proc.returncode == 0 and not proc.stderr, "fragment input failed")
                check_report(strict_json(proc.stdout), "type-name", sql, ACCEPTED, None, domain)
                count += 1

    for command in ([EXE], [MAIN, "--postgres-grammar"]):
        for options in (["--mode"], ["--mode", "expression"], ["--mode", "default", "--mode", "default"]):
            proc = invoke([*command, *options])
            require(proc.returncode == 2 and proc.stderr and not proc.stdout,
                    f"invalid option produced a grammar report: {options}")
            count += 1
    # A lone line comment is a valid positional source in the original CLI.
    proc = invoke([EXE, "--comment"])
    require(proc.returncode == 0 and not proc.stderr, "positional SQL comment rejected")
    check_report(strict_json(proc.stdout), "default", "--comment", ACCEPTED, None, domain)
    count += 1
    proc = invoke([MAIN, "--mode", "default", "SELECT 1"])
    require(proc.returncode == 2 and proc.stderr and not proc.stdout,
            "grammar mode accepted outside --postgres-grammar")
    print(f"PASS: {count + 1} checks across all six PostgreSQL raw parse modes")


if __name__ == "__main__":
    main()
