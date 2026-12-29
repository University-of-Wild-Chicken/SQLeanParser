#!/usr/bin/env python3
"""Compare conditional external registration without invoking upstream routines."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest, typed
import check_initial_language_creation_cli as initial
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY, corpus

INDICES = [
    3336, 3337, 3345, 3349, 3350, 3365, 3366, 3367, 3368, 3493, 3497, 3498, 3505, 3528, 3530, 3531, 3537,
    3538, 3539, 3540, 3541, 3542, 3543, 3548, 3552, 3553, 3554, 3556, 3557, 3558, 3591, 3610, 3611, 3612,
    3627, 3628, 3629, 3630, 3631, 3632, 3633, 3634, 3635, 3636, 3637, 3638, 3639, 3640, 3641, 3642, 3643,
    3644, 3645, 3646, 3647, 3648, 3649, 3650, 3651, 3652, 3653, 3676, 3677, 4234, 4235, 26422, 26423, 26424,
    26425, 26426, 26427, 26428, 26429, 26430, 26431, 26460, 26461, 26463, 26520, 26636, 26637, 26638, 26639,
]
PAIRS = "20be3a7792aa3f10dd51a6dadae4bc06bb125eaa0c5177bbc78091cec0d07343"
TREES = "39c26511b3ce2a7162e6678afbccff31f79164ff4ffd3da2069acdf0fecf6d95"
PRIOR = "291abb8692e7bf83692a1bc6d83f05589227268317db67bf204bbf8400e9c696"


def changed():
    texts = corpus()
    outcomes = {}
    for i in INDICES:
        state = initial.REVIEWED[initial.digest(texts[i])][2]
        outcomes[texts[i]] = ("valid", None) if state == "00000" else ("invalid", "postgresql." + state)
    return outcomes


def inspect(row, original):
    plan = row["languageAction"]
    registration = original.get("outputRoutine")
    require(row["stage"] == "language-creation" and row["profile"] == original["profile"] and
            row["externalConditions"] and "outputRoutine" not in row and
            row["status"] == original["status"] and code(row) == code(original) and
            plan["kind"] == "external-registration" and plan["checkFunctionBodies"] is True and
            plan["registration"] == registration, row)
    if registration:
        require(plan["languageOid"] == registration["language"] and registration["name"] == plan["routine"]
                and registration["owner"] == "sqlean_test", row)
        if plan["language"] == "internal":
            require(registration["source"] in plan["internalSymbols"], plan)
    if plan["language"] not in ("internal", "c"):
        require(plan["languageOid"] is None and code(row) == "postgresql.42704", plan)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    binary = sha256(args.binary.read_bytes()).hexdigest()
    texts = corpus()
    source = [texts[i] for i in INDICES]
    require(set(source) == set(initial.sources().values()) and len(source) == 83, "language declaration inventory")
    with TemporaryDirectory() as tmp, connection(args) as pg:
        path = Path(tmp) / "context.json"
        first = typed(args.binary, path, source, EMPTY)
        pairs = [(i, q, d["canonical"]) for i, q, d in zip(INDICES, source, first, strict=True)]
        rows = [d["static"] for d in first]
        require(digest(pairs) == PAIRS and digest([d["ast"] for d in first]) == TREES, "language ASTs changed")
        if args.baseline:
            require(digest(rows) == PRIOR and all(r["status"] == "unsupported" for r in rows),
                    "earlier external obligations changed")
        require(paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), source)[1] == rows, "raw context")
        path.write_text(json.dumps(EMPTY))
        direct(args.binary, path, pairs, rows)
        original = typed(args.binary, path, source, None)
        records = []
        for (i, text, form), row, base in zip(pairs, rows, original, strict=True):
            key, render = initial.digest(text), initial.digest(form)
            expected = initial.REVIEWED[key][2]
            outcome = initial.probe(pg, text, key, render, expected, base["static"])
            require(outcome == initial.probe(pg, form, key, render, expected, base["static"]), i)
            if not args.baseline:
                inspect(row, base["static"])
                require(row["languageAction"]["language"] == outcome["language"], i)
            records.append(dict(index=i, sql=text, canonical=form, static=row, native=outcome))
        if not args.baseline:
            for env in [dict(EMPTY, rawModeVariables=["x"]), dict(EMPTY, extra=True),
                        dict(tables=[dict(name="sample", columns=[])])]:
                require(not any("languageAction" in r for r in paired(args.binary, path, env, source)[1]),
                        "external registration assumed in another catalog")
    counts = Counter(r["status"] for r in rows)
    require(binary == sha256(args.binary.read_bytes()).hexdigest(), "parser changed")
    print("PostgreSQL 16.15 external routine declarations", counts)
    if args.report_json:
        args.report_json.write_text(json.dumps(dict(parserSha256=binary, postgres=160015, baseline=args.baseline,
            counts=counts, pairSha256=PAIRS, treeSha256=TREES, records=records), indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
