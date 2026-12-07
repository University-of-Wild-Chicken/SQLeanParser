#!/usr/bin/env python3
"""Compare the public typed parser and renderer against PostgreSQL 16 raw_parser()."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES
from check_postgresql_cli import ROOT, connection
from check_postgresql_grammar_cli import load_cases

BRIDGE = ROOT / "fixtures/postgresql_grammar/oracle/raw_parse.c"
SOURCE = ROOT / "fixtures/postgresql_grammar/sources.json"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compile_oracle(binaries, directory):
    headers = binaries.parents[3] / "include/postgresql/16/server"
    if not (headers / "postgres.h").is_file():
        headers = Path(subprocess.check_output(
            [binaries / "pg_config", "--includedir-server"], text=True).strip())
    library = directory / "raw_parse.so"
    subprocess.run(["cc", "-shared", "-fPIC", "-I", headers, BRIDGE, "-o", library], check=True)
    return library


def oracle(psql, library, inputs):
    sql = ["""SET client_min_messages = error;
        SELECT current_setting('server_version_num'), current_setting('server_version');
        CREATE FUNCTION pg_temp.raw_accept(text) RETURNS void AS '%s', 'sqlean_raw_parse'
          LANGUAGE C STRICT;
        CREATE FUNCTION pg_temp.raw_state(statement text) RETURNS text LANGUAGE plpgsql AS $fn$
        BEGIN
          PERFORM pg_temp.raw_accept(statement);
          RETURN '00000';
        EXCEPTION WHEN OTHERS THEN
          RETURN SQLSTATE;
        END; $fn$;""" % str(library).replace("'", "''")]
    for start in range(0, len(inputs), 128):
        rows = [f"({i}, '{inputs[i].encode().hex()}')" for i in range(start, min(start + 128, len(inputs)))]
        sql.append("SELECT i, pg_temp.raw_state(convert_from(decode(h, 'hex'), 'UTF8')) "
                   "FROM (VALUES " + ",".join(rows) + ") AS input(i,h) ORDER BY i;")
    result = subprocess.run([*psql, "-XqAt", "-v", "ON_ERROR_STOP=1"], input="\n".join(sql),
                            text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stderr)
    version, *observations = result.stdout.splitlines()
    number, name = version.split("|", 1)
    assert int(number) // 10000 == 16, name
    assert len(inputs) == len(observations)
    states = {}
    for i, (source, line) in enumerate(zip(inputs, observations, strict=True)):
        index, state = line.split("|")
        assert int(index) == i and len(state) == 5 and state.isalnum(), line
        states[source] = state
    return name, states


def typed(binary, source):
    proc = subprocess.run([binary, "--postgres"], input=source, text=True, capture_output=True)
    if proc.returncode == 0:
        assert proc.stdout.strip() and not proc.stderr, (source, proc.stderr)
        return proc.stdout.strip()
    assert proc.returncode == 1 and "parse error:" in proc.stderr and not proc.stdout, (source, proc)
    return None


def contract(binary, source, tier="contract"):
    proc = subprocess.run([binary, "--assurance", tier], input=source, text=True, capture_output=True)
    result = json.loads(proc.stdout)
    assert proc.returncode == EXIT_CODES[result["status"]] and not proc.stderr, source
    return {"status": result["status"], "profile": result["profile"],
            "code": result.get("diagnostic", {}).get("code")}


def native_rejection(binary, source, state):
    proc = subprocess.run([binary, "--postgres-typed"], input=source, text=True, capture_output=True)
    report = json.loads(proc.stdout)
    assert (proc.returncode, report["status"]) == (1, "grammar-rejected"), (source, state, report)
    if report.get("evidence") == "postgresql-raw-action":
        assert report["diagnostic"]["code"] == "postgresql." + state, (source, state, report)
        return "raw-action"
    assert report.get("failureStage") in {"context-free", "lexer"}, (source, state, report)
    return report["failureStage"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    binaries = args.local_bin.resolve()
    binary = args.binary.resolve()
    cases = load_cases()
    inputs = list(dict.fromkeys(r["sql"] for r in cases))
    files = sorted({r["fixture"] for r in cases})
    def fingerprints():
        return {"sqlean": digest(binary), "postgres": digest(binaries / "postgres"),
                "bridge": digest(BRIDGE), "driver": digest(Path(__file__)), "pin": digest(SOURCE),
                "corpus_loader": digest(ROOT / "scripts/check_postgresql_grammar_cli.py"),
                "fixtures": {name: digest(ROOT / name) for name in files}}
    hashes = fingerprints()
    with ThreadPoolExecutor(max_workers=4) as pool:
        rendered = dict(zip(inputs, pool.map(lambda source: typed(binary, source), inputs), strict=True))
    all_sql = list(dict.fromkeys(inputs + [s for s in rendered.values() if s is not None]))
    with TemporaryDirectory() as temp:
        library = compile_oracle(binaries, Path(temp))
        with connection(args) as psql:
            version, states = oracle(psql, library, all_sql)
    disagreements = [source for source in inputs if rendered[source] is not None and
                     (states[source] != "00000" or states[rendered[source]] != states[source])]
    with ThreadPoolExecutor(max_workers=4) as pool:
        contracts = dict(zip(disagreements, pool.map(lambda source: contract(binary, source), disagreements),
                             strict=True))
    raw_rejected = [source for source in inputs if rendered[source] is None and states[source] != "00000"]
    with ThreadPoolExecutor(max_workers=4) as pool:
        native_rejections = dict(zip(raw_rejected,
            pool.map(lambda s: native_rejection(binary, s, states[s]), raw_rejected), strict=True))
    rejection_stages = Counter()
    counts, differences = Counter(), Counter()
    by_fixture, by_family = defaultdict(Counter), defaultdict(Counter)
    witnesses, invalid_certificates, wrong_rejections = [], [], []
    for row in cases:
        source = row["sql"]
        canonical = rendered[source]
        state = states[source]
        label = ("native-accepted" if state == "00000" else "native-rejected") + (
            "/typed-ast" if canonical is not None else "/typed-rejected")
        if source in native_rejections:
            rejection_stages[native_rejections[source]] += 1
        counts[label] += 1
        by_fixture[row["fixture"]][label] += 1
        if row.get("grammar_family"):
            by_family[row["grammar_family"]][label] += 1
        if label == "native-accepted/typed-rejected" or source in contracts:
            witness = {"id": row["id"], "source_sqlstate": state, "outcome": label}
            if source in contracts:
                rendered_state = states[canonical]
                witness.update(canonical_sqlstate=rendered_state, contract=contracts[source])
                if rendered_state != state:
                    differences[f"{state}/{rendered_state}"] += 1
                if contracts[source]["status"] == "valid":
                    invalid_certificates.append(witness)
                if state != "00000" and (contracts[source]["status"] != "invalid" or
                                         contracts[source]["code"] != "postgresql." + state):
                    wrong_rejections.append(witness)
            witnesses.append(witness)
    # Compare source identities so that a newly handled case cannot mask loss of an older match.
    baseline_path = ROOT / "docs/corpus/typed-coverage-v0.37/native-raw-actions.json"
    baseline = json.loads(baseline_path.read_text())
    assert baseline["sha256"]["fixtures"] == hashes["fixtures"], "fixture population changed"
    prior_gaps = {w["id"] for w in baseline["witnesses"] if w["outcome"] == "native-accepted/typed-rejected"}
    current_gaps = {w["id"] for w in witnesses if w["outcome"] == "native-accepted/typed-rejected"}
    regressions = sorted(current_gaps - prior_gaps)
    assert fingerprints() == hashes, "a replay input changed"
    report = {"source_commit": json.loads(SOURCE.read_text())["commit"], "server_version": version,
              "scope": "PostgreSQL default raw_parser with C reduction actions. Outer SQL only. "
                       "Each witness ID identifies its exact SQL in the input fixtures.",
              "statement_inputs": len(cases), "distinct_inputs": len(inputs), "outcomes": counts,
              "source_canonical_sqlstate_differences": differences, "per_fixture": by_fixture,
              "per_named_family": by_family, "witnesses": witnesses,
              "unrepresented_native_rejection_stages": rejection_stages,
              "positive_contract_disagreements": invalid_certificates,
              "unmatched_contract_rejections": wrong_rejections, "sha256": hashes}
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(f"{version}, {len(cases)} source cases, {dict(sorted(counts.items()))}, "
          f"canonical SQLSTATE changes {dict(differences)}, "
          f"positive contract disagreements {len(invalid_certificates)}, typed-script rejection stages {dict(rejection_stages)}")
    assert not invalid_certificates, invalid_certificates[:5]
    assert not wrong_rejections, wrong_rejections[:8]
    assert not regressions, regressions[:10]
    assert not differences, [w for w in witnesses if w.get("canonical_sqlstate", w["source_sqlstate"]) != w["source_sqlstate"]][:8]


if __name__ == "__main__":
    main()
