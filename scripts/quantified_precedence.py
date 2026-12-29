"""Differential grouping checks for arithmetic operators with ANY, SOME and ALL."""
from argparse import Namespace
from collections import Counter
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from check_domain_production_pairs_cli import digest, typed
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import compile_oracle
from check_procedure_call_cli import native
from check_vendored_postgresql_cli import compare_trees
from check_typed_raw_modes_cli import typed as single


def _groupings(family, op, middle, suffix):
    return (family, f"SELECT 1 {op} {middle} {suffix}",
            f"SELECT (1 {op} {middle}) {suffix}", f"SELECT 1 {op} ({middle} {suffix})")


def cases():
    """The backend must identify exactly one of the two explicit groupings."""
    for word, rhs in product(("ANY", "SOME", "ALL"), ("SELECT 3", "ARRAY[3]")):
        q = f"{word} ({rhs})"
        for op, quant in product("+-*/%^", "*/%^+-"):
            yield _groupings("arithmetic", op, "2", f"{quant} {q}")
        for op, quant in (("+", "="), ("=", "+"), ("+", "OPERATOR(pg_catalog.*)"),
                          ("OPERATOR(pg_catalog.*)", "*")):
            yield _groupings("control", op, "2", f"{quant} {q}")
        for suffix in ("^ 4", "+ 4", "* ALL (ARRAY[4])"):
            yield _groupings("nested", "+", f"2 * {q}", suffix)


def check(binary, bin_dir, baseline=False):
    """Compare public AST identity and raw statement equality without executing the inputs."""
    rows = list(cases())
    texts = [text for _, *triple in rows for text in triple]
    require(len(texts) == len(set(texts)) == 774, "changed quantified precedence population")
    bins = Path(bin_dir).resolve()
    with TemporaryDirectory() as tmp, connection(Namespace(local_bin=bins)) as pg:
        require(native(pg, "SHOW server_version_num") == "160015", "expected PostgreSQL 16.15")
        lib = compile_oracle(bins, Path(tmp))
        left = compare_trees(pg, lib, [(q, a) for _, q, a, _ in rows])
        right = compare_trees(pg, lib, [(q, b) for _, q, _, b in rows])
        require(all(left[q] != right[q] for _, q, _, _ in rows), "ambiguous grouping controls")
        path = Path(tmp) / "tables.json"
        if baseline:
            # Isolate failures so one unsupported statement cannot hide
            # accepted neighbours in the batch.
            path.write_text('{"tables":[]}')
            by_sql = {}
            for text in texts:
                report = single(binary, "default", text, "--schema", path)
                if report["status"] == "typed-unavailable":
                    continue
                require(report["status"] == "typed", (text, report))
                by_sql[text], = report["statements"]
        else:
            parsed = typed(binary, path, texts, {"tables": []})
            by_sql = dict(zip(texts, parsed, strict=True))
        gaps = [q for q in texts if q not in by_sql]
        require(len(gaps) == (108 if baseline else 0), ("unexpected unavailable inputs", gaps[:4]))
        for _, q, a, b in rows:
            if baseline and any(x not in by_sql for x in (q, a, b)):
                continue
            ast = by_sql[q]["ast"]
            require((ast == by_sql[a]["ast"], ast == by_sql[b]["ast"]) == (left[q], right[q]),
                    ("typed AST groups quantified operator incorrectly", q, a if left[q] else b, by_sql[q]["canonical"]))
        canonical = [(q, item["canonical"]) for q, item in by_sql.items()]
        equal = compare_trees(pg, lib, canonical)
        require(all(equal[q] for q in by_sql), ("raw tree changed on rendering", [q for q in by_sql if not equal[q]][:3]))
    fingerprint = digest((rows, dict(sorted(left.items())), canonical))
    expected = ("fbad2ef776b9fd2cd514fa8b6b016f7f8d100c9531527c0156340aa214295ed3" if baseline else
                "e0b31b3485add2cd780d72aab2c4611a9ef59ceb4e09f62307aac9e01172e3de")
    require(fingerprint == expected,
            ("changed quantified inputs, native groupings or renderings", fingerprint))
    return dict(triples=len(rows), statements=len(texts), typed=len(by_sql), unavailable=len(gaps),
                families=dict(Counter(row[0] for row in rows)),
                left=sum(left.values()), right=sum(right.values()), sha256=fingerprint)
