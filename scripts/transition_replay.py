"""Replay pinned catalog transitions in disposable PostgreSQL transactions."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory


from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_select_dependencies_cli import EMPTY, corpus


def verdict(state):
    return ("valid", None) if state == "00000" else ("invalid", "postgresql." + state)


def changed_inputs(indices, errors):
    texts = corpus()
    refusals = {i: state for state, ids in errors.items() for i in ids}
    require(len(refusals) == sum(map(len, errors.values())) and refusals.keys() <= set(indices), errors)
    return {texts[i]: verdict(refusals.get(i, "00000")) for i in indices}


def execute(db, query):
    import psycopg
    try:
        with db.transaction():
            db.execute(query)
        return "00000"
    except psycopg.Error as exc:
        return exc.sqlstate


def replay(description, indices, generated, pins, prior, expected, observe, inspect, controls, *,
           cluster=local_cluster, direct_check=direct, spelling_check=None, list_syntax=None):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    # Historical parsers represented comma-separated FROM items as CROSS JOIN.
    # Only the spelling and AST pins differ for the new list syntax.
    pair_pin, tree_pin = pins[:2] if args.baseline or list_syntax is None else list_syntax
    binary = sha256(args.binary.read_bytes()).hexdigest()
    upstream = corpus()
    tests = probes() + probes(True)
    inputs = [upstream[i] for i in indices] + [tests[i]["sql"] for i in generated]
    records = []
    supplementary = []
    with TemporaryDirectory() as temp, cluster(args.local_bin) as db:
        path = Path(temp) / "schema.json"
        docs = typed(args.binary, path, inputs, EMPTY)
        pairs = [(i, q, d["canonical"]) for i, q, d in zip(indices + generated, inputs, docs, strict=True)]
        rows = [doc["static"] for doc in docs]
        # Check every SQL spelling before executing any of the DDL.
        require(digest(pairs) == pair_pin and digest([d["ast"] for d in docs]) == tree_pin, "unreviewed SQL")
        require(digest(rows if args.baseline else [prior(r) for r in rows]) == pins[2], "prior report changed")
        if spelling_check is None:
            require(paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), inputs)[1] == rows, "raw variables")
        else:
            spelling_check(args.binary, path, pairs, docs, args.baseline)
        path.write_text(json.dumps(EMPTY))
        direct_check(args.binary, path, pairs, rows)
        for j, ((i, q, form), doc, row) in enumerate(zip(pairs, docs, rows, strict=True)):
            native = observe(db, doc["ast"], q)
            require(native == observe(db, doc["ast"], form), (i, q, "canonical catalog drift"))
            status = verdict(native["state"])
            if not args.baseline:
                require(status == (row["status"], code(row)) and row["externalConditions"], (i, q, status, row))
                inspect(row, native)
            if j < len(indices):
                require(status == expected[q], (i, status, expected[q]))
                records.append(dict(index=i, sql=q, canonical=form, static=row, native=native))
            else:
                supplementary.append(dict(index=i, native=native))
        live = digest([r["native"] for r in records + supplementary])
        require(live == pins[3], ("native transition digest", live))
        controls(args, db, path)
    require(sha256(args.binary.read_bytes()).hexdigest() == binary, "executable changed")
    counts = dict(Counter(r["status"] for r in rows[:len(indices)]))
    result = dict(baseline=args.baseline, counts=counts, parserSha256=binary, postgres=160015,
                  pairSha256=pair_pin, treeSha256=tree_pin, nativeSha256=live,
                  records=records, generated=supplementary)
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(len(records), "upstream results", counts, "and", len(supplementary), "generated trials")
