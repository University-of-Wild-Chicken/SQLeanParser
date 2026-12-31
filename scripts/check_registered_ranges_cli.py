#!/usr/bin/env python3
"""Check standalone polymorphic SELECTs against PostgreSQL 16.15.

The registry supplies the sole installed function. In FROM, compare the
visible columns after aliasing and ordinality. A record returned directly
occupies one slot, with its fields determined by the specialized body.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_polymorphic_from_cli as declared
import check_polymorphic_records_cli as records
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_obligations_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_cli import sql_identifier
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_registered_invocations_cli import reports
from check_sql_polymorphic_families_cli import assurance, observe

# Ordered installation and caller texts, original native observations, and
# compact prior results (status, diagnostic, columns, collations at both tiers).
INPUTS = "fc28c29f549c1052e2a43ba6f5128ab44fee59c1e723fff4d1bbf23334ff702a"
NATIVE = "2b19cdc6e36c334a31d6dbbceef1450d2e44e70fa906472eec3681983d7360c3"
PRIOR = {
    "declared": "2df297d368d2a3fbb182d8a73a7c6471db99bca534bdf86cf1704ec35927f008",
    "anonymous": "c2d1692c97a754e833b9ea13555357a08019a5af7a682c82f4ee5cf9ab02876c",
    "inferred": "436b3e833f1f455665599d93d7c60603db6797348628dfc2403c25cf698d2bd3",
}
EXPECTED = {
    "declared": declared.EXPECTED,
    "anonymous": dict(records.EXPECTED, **{"00000": 125}),
    "inferred": {"00000": 28},
}


def installation(canonical, proc):
    name = sql_identifier(proc["name"])
    stored = canonical.replace(name, "public." + name, 1)
    require(stored != canonical, canonical)
    return stored


def programs(binary):
    ranges = [(installation(forms[1], proc), query, proc)
              for forms, proc in declared.functions(binary) for query in declared.cases(proc)]
    anonymous, inferred = [], []
    for key, _, canonical in records.functions(binary):
        proc = typed(binary, canonical)["static"]["outputRoutine"]
        stored = installation(canonical, proc)
        for query in records.cases(key):
            group = anonymous if query.startswith("SELECT * FROM ") else inferred
            group.append((stored, query, proc))
    return dict(declared=ranges, anonymous=anonymous, inferred=inferred)


def normalize(doc, caller, printed, name):
    """Only the caller retained verbatim differs across the two spellings."""
    expected = dict(name=name, schema="public", searchPath=["pg_catalog", "public"], qualifiedCall=printed)
    require(doc.get("routineLookup") == expected and
            doc.get("concreteInvocation") == dict(caller=caller, candidateCount=1, suppliedPath=["public"]),
            (caller, expected, doc))
    return dict(doc, concreteInvocation=dict(doc["concreteInvocation"], caller=printed))


def replay(args, root, entry):
    index, (stored, query, proc) = entry
    path = root / f"range-{index}.json"
    schema = dict(tables=[], routineRegistry=dict(searchPath=["public"], definitions=[stored]))
    before = []
    if args.prior_binary:
        path.write_text(json.dumps(schema))
        for tier, expected in (("contract", "unsupported"), ("checked", "rejected")):
            old = assurance(args.prior_binary, query, tier, path)
            require(old["status"] == expected and old["evidence"] == "none", (query, old))
            before.append([old["status"], old["diagnostic"]["code"], old.get("outputColumns"),
                           old.get("outputCollations")])
    first, left, right = reports(args.binary, path, schema, query)
    printed = first["canonical"]
    second, canonical, executable = reports(args.binary, path, schema, printed)
    path.unlink()
    require(first["ast"] == second["ast"] and printed == second["canonical"], (query, printed))
    for original, other in ((left, canonical), (right, executable)):
        require(normalize(original, query, printed, proc["name"]) ==
                normalize(other, printed, printed, proc["name"]), ("changed on round trip", query, original, other))
    return printed, left, right, before


def columns(cols):
    return [[c["name"], records.TYPES.get(c["type"], c["type"])] for c in cols]


def verify(group, proc, query, left, right, native, descriptor):
    code = native["sqlstate"]
    good = code == "00000"
    detail = (group, query, native, left, right)
    expected = ("valid", "checked") if good else ("invalid", "rejected")
    require((left["status"], right["status"]) == expected and left["externalConditions"]
            and left["externalConditions"] == right["externalConditions"], detail)
    for key in ("namedCall", "declaredRange", "recordCall", "strictSkip", "diagnostic",
                "outputColumns", "outputCollations"):
        require(left.get(key) == right.get(key), (key, detail))
    if not good:
        require(left["diagnostic"]["code"] == "postgresql." + code and
                all(d["evidence"] == "none" and "outputColumns" not in d and "strictSkip" not in d
                    for d in (left, right)), detail)
    call = left["namedCall"]
    if call["stage"] != "bound":
        require(not good and call["sqlstate"] == code and
                "declaredRange" not in left and "recordCall" not in left, detail)
        return call["stage"]
    info = left["declaredRange" if group == "declared" else "recordCall"]
    if group != "inferred":
        require(info["withOrdinality"] == ("WITH ORDINALITY" in query) and
                info["rowsFrom"] == ("ROWS FROM" in query), detail)
    if not good:
        if code == "42P13":
            require(group == "anonymous" and info["columns"] and info["visibleColumns"]
                    and "sqlstate" not in info, detail)
            return "body"
        require(info["sqlstate"] == code, detail)
        if group == "declared":
            stage = {"42704": "output-resolution", "42804": "row-transfer"}.get(code, "range-binding")
            require(info["stage"] == stage, detail)
            if code == "42704":
                require(descriptor == code, detail)
            if code == "42804":
                seen = columns(info["visibleColumns"])
                require(seen == descriptor and [t for _, t in seen[:len(info["columns"])]] !=
                        [c["type"] for c in info["columns"]], detail)
            return stage
        return "record-descriptor"
    require(left["evidence"] == "declarative-derivation" and right["evidence"] == "checker-acceptance"
            and left["typePrecision"] == "exact", detail)
    cols = left["outputColumns"]
    require(columns(cols) == (descriptor if group == "anonymous" else native["fields"])
            and left["outputCollations"] == ["default" if c["type"] in ("text", "varchar(5)") else None
                                             for c in cols], detail)
    if group == "inferred":
        require(columns(cols) == [[proc["name"], "record"]] and len(info["inferredTypes"]) == 2 and
                descriptor and all(types == info["inferredTypes"] for types in descriptor), detail)
        return "record-target"
    require(columns(info["visibleColumns"]) == columns(cols) and
            [c["nullable"] for c in info["visibleColumns"]] == [c["nullable"] for c in cols] and
            left["strictSkip"] == (proc["strict"] and any(call["nullInputs"])), detail)
    if info["withOrdinality"]:
        require(cols[-1]["nullable"] is False and cols[-1]["type"] == "bigint" and
                all(row[-1] == str(i) for i, row in enumerate(native["rows"], 1)), detail)
    return "strict-bypass" if left["strictSkip"] else "bound"


def descriptor(db, group, stored, sql, native):
    if group == "declared" and native["sqlstate"] in ("42704", "42804"):
        # Compare the planned namespace before the first row transfer.
        return declared.plan(db, stored, sql)
    if group == "anonymous" and native["sqlstate"] == "00000":
        # Retain precision and length modifiers discarded by format_type(oid,NULL).
        return records.descriptor(db, stored, sql)
    if group == "inferred":
        sql = sql.removesuffix(";")
        types = records.field_types(db, stored, sql)
        require(len(types) == len(native["rows"]), (sql, native, types))
        if not types:
            # A strict set result on an empty vector has no binary rows.
            # A nonempty vector of the same type exposes the two field OIDs.
            require("ARRAY[]" in sql, sql)
            return records.field_types(db, stored, sql.replace("ARRAY[]", "ARRAY[NULL]"))
        return types


def run(args, root):
    parser, server = digest(args.binary), digest(args.local_bin / "postgres")
    prior = digest(args.prior_binary) if args.prior_binary else None
    groups = programs(args.binary)
    inputs = [(s, q) for entries in groups.values() for s, q, _ in entries]
    require(len(inputs) == len(set(inputs)) == 935 and fingerprint(inputs) == INPUTS,
            "changed standalone range or record examples")
    observations, results, summaries = [], [], {}
    with local_cluster(args.local_bin) as db, ThreadPoolExecutor(max_workers=args.jobs) as pool:
        db.execute("SET search_path TO public")
        require(db.info.server_version == 160015 and
                db.execute("SELECT current_schemas(true)").fetchone()[0] == ["pg_catalog", "public"],
                "expected PostgreSQL 16.15 with pg_catalog before public")
        for group, entries in groups.items():
            states, stages, old, native_rows, reports_seen = Counter(), Counter(), [], [], []
            replays = pool.map(lambda entry: replay(args, root, entry), enumerate(entries))
            for (stored, query, proc), (printed, left, right, before) in zip(entries, replays, strict=True):
                native = observe(db, stored, query)
                require(native == observe(db, stored, printed), ("changed native result", stored, query, printed))
                shape = descriptor(db, group, stored, query, native)
                require(shape == descriptor(db, group, stored, printed, native), ("changed descriptor", query))
                stages[verify(group, proc, query, left, right, native, shape)] += 1
                states[native["sqlstate"]] += 1
                native_rows.append((stored, query, native))
                reports_seen.append(fingerprint([printed, left, right, shape]))
                old.append(before)
            require(states == EXPECTED[group], (group, states))
            require(not prior or fingerprint(old) == PRIOR[group], ("changed baseline", group, fingerprint(old)))
            observations.extend(native_rows)
            results.extend(reports_seen)
            summaries[group] = dict(contexts=len(entries), installations=len({s for s, _, _ in entries}),
                                    distinctSources=len({q for _, q, _ in entries}), stages=stages,
                                    sqlstates=states, nativeSha256=fingerprint(native_rows),
                                    reportsSha256=fingerprint(reports_seen))
    require(fingerprint(observations) == NATIVE, ("changed native observations", fingerprint(observations)))
    require(parser == digest(args.binary) and server == digest(args.local_bin / "postgres") and
            (not prior or prior == digest(args.prior_binary)), "changed executable")
    return dict(binarySha256=parser, postgresSha256=server, serverVersion=160015, driverSha256=digest(Path(__file__)),
                inputsSha256=INPUTS, nativeSha256=NATIVE, reportsSha256=fingerprint(results), contexts=len(inputs),
                installations=len({s for s, _ in inputs}), distinctSources=len({q for _, q in inputs}),
                sqlstates=Counter(n["sqlstate"] for _, _, n in observations),
                nativeChecks=2*len(inputs), assuranceChecks=4*len(inputs), typedChecks=2*len(inputs), **summaries)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--prior-binary", type=Path)
    cli.add_argument("--jobs", type=int, default=4)
    cli.add_argument("--report-json", type=Path)
    args = cli.parse_args()
    with TemporaryDirectory() as tmp:
        result = run(args, Path(tmp))
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Registered ranges and record targets", result["contexts"], result["sqlstates"], result["reportsSha256"])
