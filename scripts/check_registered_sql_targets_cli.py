#!/usr/bin/env python3
"""Replay the pinned SQL target corpora as standalone SELECT statements.

Only the schema-qualified installation is supplied. No CREATE statement,
routineNamedCall, argument types or result descriptor accompanies the SELECT.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_polymorphic_target_callers import reports
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_source_calls import digest, encoded
import check_polymorphic_target_list_cli as batches
import check_polymorphic_targets_cli as singles
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_cli import sql_identifier
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest as file_digest
from check_sql_polymorphic_families_cli import assurance, observe

# Ordered installed text, caller text, native result rows, labels and SQLSTATEs.
NATIVE = "5b850c2dcf91e9ec3952d4ccfd26acd827fa412d26fb5b6f7c1f39aedb2fe668"


def programs(binary):
    single = [(forms, proc, q) for forms, proc in singles.functions(binary)
              if not proc.get("parameterLayout", {}).get("variadic") for q in singles.calls(proc)]
    batch = list(batches.cases(binary))
    require(digest(encoded([(forms[1], q) for forms, _, q in single])) == singles.PAIRS and
            digest(encoded([(k, n, forms, sql) for k, n, forms, _, sql in batch])) == batches.INPUTS,
            "changed target source inventory")
    for forms, proc, q in single + [(forms, proc, q) for _, _, forms, proc, q in batch]:
        name = sql_identifier(proc["name"])
        stored = forms[1].replace(name, "public." + name, 1)
        require(stored != forms[1], forms)
        yield stored, q, proc


def metadata(label):
    if label in ("int32", "bool"):
        return {"int32": "integer", "bool": "boolean"}[label]
    return singles.format_name(label)


def replay(args, root, entry):
    i, (stored, query, proc) = entry
    path = root / f"caller-{i}.json"
    registry = dict(tables=[], routineRegistry=dict(searchPath=["public"], definitions=[stored]))
    if args.prior_binary:
        path.write_text(json.dumps(registry))
        old = assurance(args.prior_binary, query, "contract", path)
        require(old["status"] == "unsupported" and old["diagnostic"]["code"] == "function_signature"
                and old["evidence"] == "none", (i, stored, query, old))
    stmt, contract, checked = reports(args.binary, path, registry, query)
    printed = stmt["canonical"]
    again, canonical, executable = reports(args.binary, path, registry, printed)
    path.unlink()
    require(stmt["ast"] == again["ast"] and printed == again["canonical"] and
            contract == canonical and checked == executable, ("spelling changed caller", i, query, printed))
    return printed, contract, checked


def verify(i, proc, contract, checked, native):
    code = native["sqlstate"]
    good = code == "00000"
    expected = ("valid", "checked") if good else ("invalid", "rejected")
    detail = (i, proc["name"], native, contract, checked)
    require((contract["status"], checked["status"]) == expected and
            contract.get("targetList") and contract["targetList"] == checked["targetList"] and
            contract["externalConditions"] == checked["externalConditions"], detail)
    targets = contract["targetList"]["targets"]
    require((len(targets) == 1 if i < 1175 else len(targets) > 1) and all(
        t["routineLookup"]["name"] == proc["name"] and t["routineLookup"]["schema"] == "public" and
        t["routineLookup"]["searchPath"] == ["pg_catalog", "public"] for t in targets), detail)
    if not good:
        require(contract["diagnostic"] == checked["diagnostic"] and
                contract["diagnostic"]["code"] == "postgresql." + code and all(
                    doc["evidence"] == "none" and "outputColumns" not in doc for doc in [contract, checked]), detail)
        return
    require(contract["evidence"] == "declarative-derivation" and checked["evidence"] == "checker-acceptance"
            and contract["targetList"]["stage"] == "bodies" and contract["typePrecision"] == "exact", detail)
    cols = contract["outputColumns"]
    require(cols == checked["outputColumns"] and len(cols) == len(targets) and
            [[c["name"], metadata(c["type"])] for c in cols] == native["fields"] and
            contract["outputCollations"] == checked["outputCollations"] and
            contract["outputCollations"] == ["default" if t in ("text", "text[]") else None
                                              for _, t in native["fields"]], detail)
    for t, field in zip(targets, native["fields"], strict=True):
        call, selected = t["namedCall"], t["selectedCall"]
        require(call["stage"] == "bound" and [selected["name"], singles.format_name(selected["type"])] == field
                and selected["setReturning"] == proc["setResult"] and
                t["strictSkip"] == (proc["strict"] and any(call["nullInputs"])), detail)


def run(args, tmp):
    parser = file_digest(args.binary)
    prior = file_digest(args.prior_binary) if args.prior_binary else None
    pg = file_digest(args.local_bin / "postgres")
    entries = list(programs(args.binary))
    require(len(entries) == len({(s, q) for s, q, _ in entries}) == 1343 and
            len({s for s, _, _ in entries}) == 74, "duplicate caller or missing installation")
    observations, outputs = [], []
    with local_cluster(args.local_bin) as db, ThreadPoolExecutor(max_workers=args.jobs) as pool:
        db.execute("SET search_path TO public")
        require(db.info.server_version == 160015 and
                db.execute("SELECT current_schemas(true)").fetchone()[0] == ["pg_catalog", "public"],
                "expected PostgreSQL 16.15 with pg_catalog before public")
        for i, (printed, contract, checked) in enumerate(pool.map(
                lambda pair: replay(args, tmp, pair), enumerate(entries))):
            stored, query, proc = entries[i]
            native = observe(db, stored, query)
            require(native == observe(db, stored, printed), ("changed native result", stored, query, printed))
            verify(i, proc, contract, checked, native)
            observations.append([stored, query, native])
            outputs.append(fingerprint([printed, contract, checked]))
    counts = Counter(x["sqlstate"] for _, _, x in observations)
    require(fingerprint(observations) == NATIVE and
            Counter(x["sqlstate"] for _, _, x in observations[:1175]) == singles.EXPECTED and
            digest(encoded([[x["sqlstate"], x.get("fields"), x.get("rows")]
                            for _, _, x in observations[1175:]])) == batches.RESULTS, counts)
    require(parser == file_digest(args.binary) and pg == file_digest(args.local_bin / "postgres") and
            (not prior or file_digest(args.prior_binary) == prior), "changed executable")
    return dict(binarySha256=parser, postgresSha256=pg, serverVersion=160015, driverSha256=file_digest(Path(__file__)),
                installations=74, single=1175, multiple=168, contexts=len(entries),
                distinctSources=len({q for _, q, _ in entries}), sqlstates=counts, nativeSha256=NATIVE,
                inputsSha256=fingerprint([(s, q) for s, q, _ in entries]), reportsSha256=fingerprint(outputs),
                nativeChecks=2*len(entries), assuranceChecks=4*len(entries), typedChecks=2*len(entries))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        result = run(args, Path(folder))
    if args.report_json:
        args.report_json.parent.mkdir(exist_ok=True, parents=True)
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print("Registered SQL targets", result["contexts"], result["sqlstates"], result["reportsSha256"])
