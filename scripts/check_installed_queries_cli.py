#!/usr/bin/env python3
"""Compare standalone function ranges, both spellings and assurance levels, to PostgreSQL 16.15."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import check_installed_query_matrix as matrix
import installed_query_native as reference
from check_assurance_cli import EXE, ROOT
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

BASELINE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-29-installed-queries/prior.json"
PRIOR = "16f913f7115c71ed312f94a000047ceb122721ea1528212e0bb62056396848b8"
NATIVE = "1574bbb270f1f604881c1302adc16ad105b48ebb3309cb367142efa851b52443"
CONTEXTS = "e8b28dbe64bd5c0b300a0ceea1123e227cd5a99156b4424b14194a99ff5ec53a"
TYPES = {"int32": "integer", "bool": "boolean", "varchar[]": "character varying[]"}
COLLATABLE = {"text", "text[]", "character varying[]"}
TIERS = {"assurance", "status", "typePrecision", "evidence"}


def schema(stored):
    return dict(tables=[], routineRegistry=dict(searchPath=["public"], definitions=[stored]))


def typed(binary, path, forms):
    # SELECTs in a batch have the same immutable registry. Compare every
    # static result with the single-command interface below.
    sql = ";\n".join(q.removesuffix(";") for q in forms) + ";"
    p = subprocess.run([binary, "--postgres-typed", "--schema", path],
                       input=sql, text=True, capture_output=True, timeout=180)
    require(p.returncode == 0 and not p.stderr, (forms[0], p.returncode, p.stderr[:500]))
    rows = json.loads(p.stdout)["statements"]
    require(len(rows) == len(forms), ("different script length", len(rows), len(forms)))
    return rows


def normalized(doc, caller, canonical):
    invocation = doc["concreteInvocation"]
    lookup = doc["routineLookup"]
    require(invocation == dict(caller=caller, suppliedPath=["public"], candidateCount=1)
            and lookup["qualifiedCall"] == canonical and lookup["schema"] == "public"
            and lookup["searchPath"] == ["pg_catalog", "public"], (caller, invocation, lookup))
    return dict(doc, concreteInvocation=dict(invocation, caller=canonical))


def summarize(left, right):
    return [left["status"], left.get("diagnostic", {}).get("code"),
            right["status"], right.get("diagnostic", {}).get("code"),
            fingerprint([left, right]), left.get("outputColumns"), left.get("outputCollations")]


def verify(doc, other, native, caller):
    state = native["sqlstate"]
    good = state == "00000"
    detail = (caller, state, doc.get("diagnostic"), other.get("diagnostic"))
    require([doc["status"], other["status"]] == (["valid", "checked"] if good else ["invalid", "rejected"])
            and doc["externalConditions"] and doc["namedCall"]
            and {k: v for k, v in doc.items() if k not in TIERS} ==
                {k: v for k, v in other.items() if k not in TIERS}, detail)
    if not good:
        require(doc["diagnostic"]["code"] == "postgresql." + state and
                all(x["evidence"] == "none" and "outputColumns" not in x for x in (doc, other)), detail)
        return
    require(doc["evidence"] == "declarative-derivation" and doc["typePrecision"] == "exact"
            and other["evidence"] == "checker-acceptance" and doc["catalogUnchanged"], detail)
    fields = [[c["name"], TYPES.get(c["type"], c["type"])] for c in doc["outputColumns"]]
    require(fields == native["typedFields"] == native["fields"] and
            doc["outputCollations"] == ["default" if t in COLLATABLE else None for _, t in fields],
            ("output descriptor", caller, fields, native["typedFields"], doc["outputCollations"]))


def batches(cases, root):
    groups = defaultdict(list)
    for i, case in enumerate(cases):
        groups[case["installed"]].append(i)
    for number, (stored, indices) in enumerate(groups.items()):
        path = root / f"registry-{number}.json"
        path.write_text(json.dumps(schema(stored)))
        for start in range(0, len(indices), 32):
            yield path, indices[start:start + 32]


def check_batch(args, cases, batch):
    path, indices = batch
    originals = [cases[i]["caller"] for i in indices]
    rows = typed(args.binary, path, originals)
    printed = [row["canonical"] for row in rows]
    again = typed(args.binary, path, printed)
    for i, q, sql, row, back in zip(indices, originals, printed, rows, again, strict=True):
        require(row["ast"] == back["ast"] and back["canonical"] == sql, ("changed typed query", i, q))
        results = []
        for form, statement in ((q, row), (sql, back)):
            direct, checked = [assurance(args.binary, form, tier, path) for tier in ("contract", "checked")]
            # The script interface stores spans without the statement terminator.
            require(normalized(statement["static"], form.removesuffix(";"), sql) == normalized(direct, form, sql),
                    ("different script contract", i, form))
            results.append([direct, checked])
        first, second = results
        for left, right in zip(first, second, strict=True):
            require(normalized(left, q, sql) == normalized(right, sql, sql), ("different canonical report", i, q))
        old = None
        if args.prior_binary:
            old = summarize(*(assurance(args.prior_binary, q, tier, path) for tier in ("contract", "checked")))
        yield i, sql, fingerprint(row["ast"]), first, fingerprint(results), old


def check_retention(prior, summary, before):
    # Intervals refer to the pinned, ordered input list. No prior verdict
    # contributes to the expected SQLSTATE or the result descriptor.
    retained = {i for start, end in prior["retainedIntervals"] for i in range(start, end)}
    require(len(retained) == 3046 and fingerprint([[i, summary[i][4]] for i in sorted(retained)])
            == prior["retainedSha256"], "changed previously decided reports")
    if before:
        require(fingerprint(before) == prior["reportsSha256"] and
                {i for i, row in enumerate(before) if row[0] != "unsupported"} == retained and
                Counter(row[0] for row in before) == prior["counts"] and
                Counter(row[1] for row in before if row[0] == "unsupported") == prior["deferredByReason"],
                "different predecessor decisions")
    return retained


def run(args, root):
    parser, server = digest(args.binary), digest(args.local_bin / "postgres")
    prior = json.loads(BASELINE.read_bytes())
    require(fingerprint(prior) == PRIOR and prior["inputsSha256"] == matrix.INPUTS, "changed prior inventory")
    require(not args.prior_binary or digest(args.prior_binary) == prior["binarySha256"], "wrong predecessor")
    cases = matrix.programs(args.binary)
    keys = {fingerprint([schema(c["installed"]), c["caller"]]) for c in cases}
    size = len(cases)
    require(len(keys) == size == 16940 and fingerprint(sorted(keys)) == CONTEXTS, "different caller contexts")
    native, syntax, reports, summary = [[None] * size for _ in range(4)]
    before = [None] * size if args.prior_binary else []
    with local_cluster(args.local_bin) as db, ThreadPoolExecutor(max_workers=args.jobs) as pool:
        def chunk(batch):
            return list(check_batch(args, cases, batch))

        for results in pool.map(chunk, batches(cases, root)):
            for i, sql, ast, pair, response, old in results:
                case = cases[i]
                native[i] = reference.native(db, case, sql)
                verify(*pair, native[i], case["caller"])
                summary[i] = summarize(*pair)
                syntax[i] = [sql, ast]
                reports[i] = response
                if before:
                    before[i] = old
        require(not db.execute("SELECT 1 FROM pg_proc WHERE pronamespace='public'::regnamespace").fetchall(),
                "unexpected persistent installation")
    require(fingerprint(native) == NATIVE, ("different native observations", fingerprint(native)))
    retained = check_retention(prior, summary, before)
    require(digest(args.binary) == parser and digest(args.local_bin / "postgres") == server and
            (not args.prior_binary or digest(args.prior_binary) == prior["binarySha256"]), "executables changed")
    counts, cohorts = Counter(), defaultdict(Counter)
    for i, (case, row) in enumerate(zip(cases, summary, strict=True)):
        category = ("retained" if i in retained else "resolved") + row[0].capitalize()
        counts[category] += 1
        for cohort in case["cohorts"]:
            cohorts[cohort][category] += 1
    require(counts == dict(resolvedValid=4771, resolvedInvalid=9123, retainedValid=1352, retainedInvalid=1694),
            counts)
    return dict(binarySha256=parser, postgresSha256=server, serverVersion=160015,
                driverSha256=digest(Path(__file__)), matrixSha256=digest(Path(matrix.__file__)),
                referenceSha256=digest(Path(reference.__file__)), priorSha256=PRIOR,
                priorBinarySha256=prior["binarySha256"], inputsSha256=matrix.INPUTS,
                contextsSha256=CONTEXTS, syntaxSha256=fingerprint(syntax), nativeSha256=NATIVE,
                reportsSha256=fingerprint(reports), retainedSha256=prior["retainedSha256"],
                contexts=size, distinctSources=len({c["caller"] for c in cases}),
                installations=len({c["installed"] for c in cases}), counts=counts, cohorts=cohorts,
                languages=Counter(c["language"] for c in cases),
                sqlstates=Counter(n["sqlstate"] for n in native),
                errorPhase=Counter(n["phase"] for n in native if n["phase"]),
                nativeStages=Counter(n["stage"] for n in native),
                nativeChecks=2*size, typedChecks=2*size, assuranceChecks=4*size)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--prior-binary", type=Path)
    cli.add_argument("--report-json", type=Path)
    cli.add_argument("--jobs", type=int, default=4)
    args = cli.parse_args()
    with TemporaryDirectory() as folder:
        result = run(args, Path(folder))
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print("Installed function queries", result["contexts"], result["counts"], result["errorPhase"])
