#!/usr/bin/env python3
"""Inventory PostgreSQL's procedural Bison rules, generated actions and typed entry witnesses."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile
import xml.etree.ElementTree as ET

from check_assurance_cli import EXE, ROOT
from check_create_schema_cli import native
from check_postgresql_cli import connection
from check_prepared_materialization_cli import canon
from inventory_postgresql_grammar import BISON_VERSION, c_tokens, grammar_records

SOURCE = ROOT / "fixtures/plpgsql_grammar/pl_gram.y"
SOURCE_HASH = "103c396a7f559b636e09a090d7819569c5f201a6e4334ec3b16d7604b6ae93f8"
# An accepted witness tests one exact instance of the corresponding entry.
ENTRIES = {
    "pl_block": "BEGIN BEGIN NULL; END; END",
    "stmt_assign": "DECLARE x int; BEGIN x:=1; END",
    "stmt_if": "BEGIN IF true THEN NULL; ELSIF false THEN NULL; ELSE NULL; END IF; END",
    "stmt_case": "BEGIN CASE 1 WHEN 1 THEN NULL; END CASE; END",
    "stmt_loop": "BEGIN LOOP EXIT; END LOOP; END",
    "stmt_while": "BEGIN WHILE false LOOP NULL; END LOOP; END",
    "stmt_for": "BEGIN FOR i IN 1..3 LOOP NULL; END LOOP; END",
    "stmt_foreach_a": "DECLARE x int; BEGIN FOREACH x IN ARRAY ARRAY[1,2] LOOP NULL; END LOOP; END",
    "stmt_exit": "BEGIN LOOP EXIT WHEN true; END LOOP; END",
    "stmt_return": "BEGIN RETURN; END",
    "stmt_raise": "BEGIN RAISE NOTICE SQLSTATE '00000' USING MESSAGE='m'; END",
    "stmt_assert": "BEGIN ASSERT true, 'ok'; END",
    "stmt_execsql": "DECLARE x int; BEGIN SELECT 1 INTO x; END",
    "stmt_dynexecute": "DECLARE x int; BEGIN EXECUTE 'SELECT 1' INTO x; END",
    "stmt_perform": "BEGIN PERFORM 1; END",
    "stmt_call": "BEGIN CALL p(); END",
    "stmt_getdiag": "DECLARE n bigint; BEGIN GET DIAGNOSTICS n=ROW_COUNT; END",
    "stmt_open": "DECLARE c CURSOR FOR SELECT 1; BEGIN OPEN c; END",
    "stmt_fetch": "DECLARE x int; c CURSOR FOR SELECT 1; BEGIN OPEN c; FETCH NEXT FROM c INTO x; END",
    "stmt_move": "DECLARE c CURSOR FOR SELECT 1; BEGIN OPEN c; MOVE NEXT FROM c; END",
    "stmt_close": "DECLARE c CURSOR FOR SELECT 1; BEGIN OPEN c; CLOSE c; END",
    "stmt_null": "BEGIN NULL; END",
    "stmt_commit": "BEGIN COMMIT AND CHAIN; END",
    "stmt_rollback": "BEGIN ROLLBACK; END",
}


def inventory():
    assert hashlib.sha256(SOURCE.read_bytes()).hexdigest() == SOURCE_HASH
    src = SOURCE.read_text()
    # The upstream epilogue defines these helpers outside the grammar. Match
    # actual generated action calls with C tokens, never split the RHS on '|'.
    epilogue = src.split("\n%%\n")[-1]
    helpers = dict((m.group(1), 1 + src.count("\n", 0, src.index(epilogue) + m.start(1)))
                   for m in re.finditer(r"(?m)^static [^\n]+\n(\w+)\(", epilogue))
    assert "make_execsql_stmt" in helpers and "check_sql_expr" in helpers
    with tempfile.TemporaryDirectory() as folder:
        command = ["bison", "-Wno-deprecated", "-Wno-other", "--xml=pl.xml", "-o", "pl.c", str(SOURCE)]
        subprocess.run(command, cwd=folder, check=True, capture_output=True, timeout=60)
        report = ET.parse(Path(folder, "pl.xml")).getroot()
        code = Path(folder, "pl.c").read_text()
    assert report.attrib["version"] == BISON_VERSION
    rules, terminals, nonterminals = grammar_records(report)
    # Bison 3.8.2's generated C switch uses XML rule number + 1 and prints
    # the LHS in its case comment. Its #line records locate each real action.
    pattern = (r'(?m)^  case (\d+): /\* ([^:]+): [^\n]*\*/\n#line (\d+) "[^"\n]*pl_gram\.y"\n'
               r'([\s\S]*?)^#line \d+ "pl\.c"')
    actions = {}
    for case, lhs, line, body in re.findall(pattern, code):
        ident = int(case) - 1
        assert rules[ident]["lhs"] == lhs and ident not in actions
        tokens = c_tokens(body)
        calls = sorted({name for name, op in zip(tokens,tokens[1:]) if name in helpers and op == "("})
        actions[ident] = {"sourceLine": int(line), "localHelperCalls": calls}
    assert len(actions) == len(re.findall(r"(?m)^  case \d+: /\*", code))
    assert set(ENTRIES) == {r["rhs"][0] for r in rules if r["lhs"] == "proc_stmt"}
    counts = Counter(r["lhs"] for r in rules)
    generated = {"$accept","$@1","@2"}
    assert {k for k in counts if k.startswith(("$","@"))} == generated
    for rule in rules:
        rule["action"] = actions.get(rule["id"])
    result = {"postgresCommit": "f0595c3d839debdb140903621c1b44a4f4d86256",
              "sourceSha256": SOURCE_HASH, "bisonVersion": BISON_VERSION,
              "counts": {"bisonRules": len(rules), "sourceAlternatives": len(rules)-len(generated),
                         "bisonNonterminals": len(nonterminals), "sourceNonterminals": len(nonterminals)-len(generated),
                         "terminals": len(terminals), "states": len(report.findall("automaton/state")),
                         "explicitActionCases": len(actions), "procStmtEntries": counts["proc_stmt"]},
              "generatedSymbols": sorted(generated), "localCHelperDefinitions": helpers,
              "nonterminalAlternatives": dict(counts), "productions": rules}
    assert result["counts"]["sourceAlternatives"] == 250 and result["counts"]["sourceNonterminals"] == 84
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--binary", type=Path, default=EXE)
    ap.add_argument("--report-json", type=Path)
    ap.add_argument("--local-bin", help="Run each statement entry and its canonical rendering on PostgreSQL 16.15")
    args = ap.parse_args()
    report = inventory()
    digest = hashlib.sha256(args.binary.read_bytes()).hexdigest()
    probes = {}
    for name, body in {"emptyBlock": "BEGIN END", **ENTRIES}.items():
        sql = "DO $$" + body + "$$"
        with tempfile.TemporaryDirectory() as folder:
            options = [str(args.binary), "--assurance", "contract"]
            metadata = {}
            if name == "stmt_call":
                metadata = {"tables": [], "routineRegistry": {"searchPath": ["public"], "definitions": [
                    "CREATE PROCEDURE public.p() LANGUAGE plpgsql AS $$BEGIN NULL; END$$"]}}
                path = Path(folder, "schema.json")
                path.write_text(json.dumps(metadata))
                options += ["--schema", str(path)]
            proc = subprocess.run(options, input=sql, capture_output=True, text=True, timeout=20)
        data = json.loads(proc.stdout) if proc.stdout.strip() else {}
        status = data.get("status","rejected")
        probes[name] = {"sql":sql, "status":status, "schema":metadata, "diagnostic":data.get("diagnostic") or proc.stderr.strip()}
        assert status == "valid" and proc.returncode == 0, (name,probes[name])
    keyword_probes = []
    for rule in report["productions"]:
        if rule["lhs"] != "unreserved_keyword":
            continue
        [token] = rule["rhs"]
        assert token.startswith("K_")
        keyword = token[2:].lower()
        sql = "DO $$DECLARE "+keyword+" integer := 1; BEGIN NULL; END$$"
        rendering = canon(args.binary,sql)
        for form in (sql,rendering):
            proc = subprocess.run([args.binary,"--assurance","contract"],input=form,text=True,capture_output=True,timeout=20)
            assert proc.returncode == 0 and json.loads(proc.stdout)["status"] == "valid", (keyword,form,proc.stderr,proc.stdout)
        keyword_probes.append({"productionId":rule["id"],"token":token,"identifier":keyword,"sql":sql,
                               "canonicalSql":rendering,"staticResult":"valid"})
    assert len(keyword_probes) == len({r["token"] for r in keyword_probes}) == 82
    if args.local_bin:
        with connection(args) as pg:
            assert native(pg,"SHOW server_version_num") == "160015"
            native(pg,"CREATE PROCEDURE public.p() LANGUAGE plpgsql AS $$BEGIN NULL; END$$")
            for name, body in {"emptyBlock":"BEGIN END", **ENTRIES}.items():
                sql = "DO $$"+body+"$$"
                for source in (sql,canon(args.binary,sql)):
                    native(pg,source)
                probes[name]["nativeResult"] = "source and canonical completed"
            for row in keyword_probes:
                native(pg,row["sql"])
                native(pg,row["canonicalSql"])
                row["nativeResult"] = "source and canonical completed"
        print(f"PostgreSQL 16.15 completed {2*len(probes)} native statement-entry executions "
              f"and {2*len(keyword_probes)} native keyword-declaration executions.")
    report["entryWitnesses"] = probes
    report["unreservedKeywordWitnesses"] = keyword_probes
    report["binarySha256"] = digest
    assert digest == hashlib.sha256(args.binary.read_bytes()).hexdigest()
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2)+"\n")
    print(report["counts"])
    print(f"Valid typed entry witnesses {sum(probes[n]['status']=='valid' for n in ENTRIES)}/{len(ENTRIES)}. "
          "Empty block checked separately. These are individual examples per statement entry.")


if __name__ == "__main__":
    main()
