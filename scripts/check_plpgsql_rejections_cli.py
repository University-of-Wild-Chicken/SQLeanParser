#!/usr/bin/env python3
"""Check two unchanged malformed regression functions and independent CFG exclusions of their embedded SQL."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

from check_assurance_cli import EXE
from check_plpgsql_body_corpus import SOURCE, SOURCE_SHA256, statements
from check_postgresql_cli import connection
from check_procedure_call_cli import native


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin",required=True)
    parser.add_argument("--binary",type=Path,default=EXE)
    parser.add_argument("--grammar-binary",type=Path, default=EXE.parent/"sqlean_pg_grammar")
    args = parser.parse_args()
    assert hashlib.sha256(SOURCE.read_bytes()).hexdigest() == SOURCE_SHA256
    corpus = {i:(line,s) for i,line,s in statements(SOURCE.read_text()) if i in (422,423)}
    with connection(args) as pg:
        assert int(native(pg,"SHOW server_version_num")) // 10000 == 16
        for idx,begin,end,bad,line in [(422,"    Johnny",";", "Johnny",5),(423,"select I"," LOOP","the",4)]:
            first,src = corpus[idx]
            offset = src.index(begin)
            sql = src[offset:src.index(end,offset)].strip()
            assert sql in src.splitlines()[line-1]
            out = subprocess.run([*pg,"-XAtq","-v","VERBOSITY=verbose","-c",src],capture_output=True,text=True,timeout=20)
            assert out.returncode and f'ERROR:  42601: syntax error at or near "{bad}"' in out.stderr
            assert f"LINE {line}: {src.splitlines()[line-1]}" in out.stderr
            parsed = subprocess.run([args.binary,"--postgres"],input=src,text=True,capture_output=True,timeout=30)
            assert parsed.returncode == 0,(src,parsed.stderr)
            for text in (src,parsed.stdout):
                contract = subprocess.run([args.binary,"--assurance","contract"],input=text,text=True,capture_output=True,timeout=30)
                data = json.loads(contract.stdout)
                assert contract.returncode == 1 and data["diagnostic"]["code"] == "postgresql.42601",data
                name = "bad_sql1" if idx == 422 else "bad_sql2"
                deferred = "BEGIN; SET LOCAL check_function_bodies=off; "+text.rstrip(";\n")+"; "
                assert native(pg,deferred+"SELECT to_regprocedure('"+name+"()') IS NOT NULL; ROLLBACK;") == "t"
                native(pg,deferred+"SELECT "+name+"(); ROLLBACK;","42601")
            proof = subprocess.run([args.grammar_binary,"--prove-rejection",sql],capture_output=True,text=True,timeout=60)
            doc = json.loads(proof.stdout)
            assert proof.returncode == 1 and doc["status"] == "grammar-rejected" and doc["evidence"] == "context-free-exclusion",doc
            assert doc["sourcePreservation"] == "exact" and doc["sql"] == sql and doc["chartEntries"] > 0
            print(f"{idx} at plpgsql.sql:{first+line-1}: PostgreSQL 42601 at {bad!r}, exclusion chart {doc['chartEntries']} entries")
        good = subprocess.run([args.grammar_binary,"--prove-rejection","select I fought"],capture_output=True,text=True,timeout=30)
        assert good.returncode == 0 and json.loads(good.stdout)["evidence"] == "context-free-derivation"


if __name__ == "__main__":
    main()
