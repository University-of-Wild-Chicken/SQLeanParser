#!/usr/bin/env python3
"""Replay PostgreSQL 16.15 callers as standalone statements against installed routines.

The reviewed declarations supply the complete registry. No caller string,
invocation vector or record descriptor is provided separately to the CLI.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_concrete_invocation_cli as corpus
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_search_path_cli import assurance, typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

PRIOR = "209c1ff26b2021b6921767f36056276ab8496a666ac4f36f70c682c567d260c6"
BEFORE = "ece5fe213da9ef657b82510b03d7a6cc5a23a4f4f52513a6cb236259f207341b"
CONTEXTS = "4e44cfb9f03ea01b559e8cc1ba6db8a88cc6c5432189d1ecdc353a13fdb77cb9"
SYNTAX = "aeaa0d8c80f166c0c393376bb1f47bdfc159620fce75d330b886a39807bd341e"
CONTROLS = "8ecc25a609d9597632d3f02b019f33109f3cd6afce6811e8c492d689176df3e2"
OIDS = {"bool": 16, "boolean": 16, "int32": 23, "integer": 23, "text": 25, "integer[]": 1007,
        "record": 2249, "int4range": 3904, "int4multirange": 4451}


def reports(binary, path, schema, sql):
    path.write_text(json.dumps(schema))
    stmt = typed(binary, sql, path)
    left, right = [assurance(binary, sql, level, path) for level in ("contract", "checked")]
    expected = left
    if "concreteInvocation" in left:
        # A script's statement span excludes its terminator. The single
        # command interface retains the complete submitted caller.
        call = left["concreteInvocation"]
        require(call["caller"] == sql, (sql, call))
        expected = dict(left, concreteInvocation=dict(call, caller=sql.removesuffix(";")))
    require(stmt["static"] == expected, ("different typed report", sql, stmt["static"], expected))
    return stmt, left, right


def variants(pairs):
    for i in (0, 3, 8, 19):
        pair = pairs[i]
        registry, ns = pair["registry"], pair["schema"]
        definition, = registry["definitions"]
        prefix = f'"{ns}".' if f'"{ns}".' in definition else ns + "."
        require(prefix in definition, pair)
        for label, change in (
            ("duplicate", dict(definitions=[definition, definition])),
            ("wrong-path", dict(searchPath=["other", ns])),
            ("shadow-path", dict(searchPath=[ns, "pg_catalog"])),
            ("wrong-namespace", dict(definitions=[definition.replace(prefix, "hidden.", 1)])),
            ("unqualified", dict(definitions=[definition.replace(prefix, "", 1)])),
        ):
            yield i, label, dict(tables=[], routineRegistry=dict(registry, **change)), pair["query"]
    # Unqualified calls can collide with stock routines or a type name.
    pair = pairs[12]
    for name in ("pg_typeof", "abs", "concat", "int4"):
        stored, = pair["registry"]["definitions"]
        registry = dict(pair["registry"], definitions=[stored.replace('"f"(', f'"{name}"(', 1)])
        yield 12, name, dict(tables=[], routineRegistry=registry), pair["query"].replace(" f(", " " + name + "(")


def controls(binary, path, pairs):
    checks = []
    for index, label, schema, caller in variants(pairs):
        _, left, right = reports(binary, path, schema, caller)
        require(left["status"] == "unsupported" and right["status"] in ("unsupported", "rejected")
                and all(d["evidence"] == "none" and not any(k in d for k in
                        ("targetList", "recordCall", "resolvedProcedure", "procedureCall", "concreteInvocation"))
                        for d in (left, right)), (index, label, left, right))
        checks.append((index, label, schema, caller, left, right))
    require(len(checks) == 24 and fingerprint(checks) == CONTROLS, ("changed boundary reports", fingerprint(checks)))
    return len(checks)


def descriptor(columns):
    return [(c["name"], OIDS[c["type"]]) for c in columns]


def binding(index, pair, query, canonical, doc):
    if index in (8, 11, 19):
        slot = doc
    else:
        require(doc["targetList"]["stage"] == "bodies", (index, doc))
        slot, = doc["targetList"]["targets"]
        require(slot["selectedCall"]["setReturning"] == (index in (0, 6)) and not slot["strictSkip"], (index, slot))
    resolution, lookup, call = (slot[key] for key in ("concreteInvocation", "routineLookup", "namedCall"))
    require(resolution["candidateCount"] == 1 and resolution["suppliedPath"] == pair["registry"]["searchPath"]
            and resolution["caller"] in (query, canonical)
            and lookup["name"] == pair["name"] and lookup["schema"] == pair["schema"]
            and lookup["searchPath"] == pair["registry"]["searchPath"]
            and lookup["qualifiedCall"].rstrip(";") == pair["qualifiedCanonical"].rstrip(";")
            and call["stage"] == "bound" and call["inputTypes"] == pair["vector"]["routineInvocationTypes"]
            and not any(call["nullInputs"]), (index, query, slot))
    if "VARIADIC" in query:
        require(call["variadic"] == "explicit" and call["inputTypes"][-1] == "integer[]", (index, call))
    if index == 19:
        procedure, signature = doc["procedureCall"], doc["resolvedProcedure"]
        require(signature["schema"] == "public" and signature["name"] == "p"
                and [t.lower() for t in signature["inputTypes"]] == ["integer"]
                and procedure["bodyPositions"] == [0] and procedure["resultPositions"] == [0, 1]
                and procedure["slotTypes"] == ["integer", "integer"]
                and procedure["slotNulls"] == [False, True], (signature, procedure))
        return procedure["fields"]
    if index in (8, 11):
        record = doc["recordCall"]
        require(record["columns"] == record["visibleColumns"] and not record["withOrdinality"]
                and not record["rowsFrom"], record)
        return record["visibleColumns"]
    return [slot["selectedCall"]]


def verify(index, pair, query, canonical, result, left, right):
    missing = index == 1
    require(result["sqlstate"] == ("42P01" if missing else "00000"), (index, result))
    expected = ["invalid", "rejected"] if missing else ["valid", "checked"]
    require([left["status"], right["status"]] == expected and left["externalConditions"]
            and left["externalConditions"] == right["externalConditions"], (index, query, left, right))
    columns = binding(index, pair, query, canonical, left)
    require(columns == binding(index, pair, query, canonical, right), (index, query, right))
    for field in ("targetList", "procedureCall", "recordCall", "resolvedProcedure", "namedCall",
                  "routineLookup", "concreteInvocation"):
        require(left.get(field) == right.get(field), ("different assurance evidence", field, left, right))
    if missing:
        require(left["diagnostic"] == right["diagnostic"] and left["diagnostic"]["code"] == "relation_binding"
                and "sqlean_missing_relation" in left["diagnostic"]["message"]
                and left["evidence"] == right["evidence"] == "none"
                and "outputColumns" not in left and "outputColumns" not in right, (query, left, right))
        return
    fields = result["columns"]
    collations = ["default" if oid == 25 else None for _, oid in fields]
    # A procedure may change the catalog during execution.
    require(left["evidence"] == "declarative-derivation" and right["evidence"] == "checker-acceptance"
            and left["outputColumns"] == right["outputColumns"] and left["typePrecision"] == "exact"
            and all(d.get("catalogUnchanged", False) == (index != 19) for d in (left, right))
            and descriptor(left["outputColumns"]) == descriptor(columns) == fields
            and left["outputCollations"] == right["outputCollations"] == collations,
            (query, fields, left, right))


def run(binary, bins, path, prior):
    parser, server = digest(binary), digest(bins / "postgres")
    require(not prior or digest(prior) == PRIOR, "unexpected prior binary")
    pairs = corpus.reviewed(binary, path)
    require(fingerprint(pairs) == corpus.CALLS, "changed declarations or callers")
    before, checks, syntax, outcomes = [], [], [], []
    seen, duplicates, states, kinds, reasons = {}, [], Counter(), Counter(), Counter()
    with local_cluster(bins) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        for i, pair in enumerate(pairs):
            schema = dict(tables=[], routineRegistry=pair["registry"])
            observed = []
            for key in ("query", "qualified"):
                canonical = pair[key + "Canonical"]
                spellings = []
                for form, query in (("source", pair[key]), ("canonical", canonical)):
                    result = corpus.observe(db, pair, pair[form], query)
                    observed.append(result)
                    stmt, left, right = reports(binary, path, schema, query)
                    require(stmt["canonical"] == canonical, (i, query, stmt["canonical"], canonical))
                    verify(i, pair, query, canonical, result, left, right)
                    if prior:
                        row, a, b = reports(prior, path, schema, query)
                        require(row["ast"] == stmt["ast"] and row["canonical"] == canonical
                                and a["status"] == "unsupported" and a["evidence"] == b["evidence"] == "none",
                                (i, query, a, b))
                        before.append((a, b))
                    syntax.append((stmt["ast"], canonical))
                    checks.append((left, right))
                    spellings.append((stmt["ast"], left["status"], left.get("diagnostic"), left.get("outputColumns")))
                require(spellings[0] == spellings[1], ("changed round trip", pair[key]))
                # The same canonical registry and caller occur twice in the reviewed inventory.
                identity = fingerprint([schema, pair[key]])
                if identity in seen:
                    previous, verdicts = seen[identity]
                    require(verdicts == checks[-2:], ("different repeated decision", previous, i, key))
                    duplicates.append((previous, i, key))
                else:
                    seen[identity] = i, checks[-2:]
                    states[result["sqlstate"]] += 1
                    if prior:
                        reasons[a["diagnostic"]["code"]] += 1
                    kind = "procedure" if i == 19 else "record" if i in (8, 11) else "target"
                    kinds[kind] += 1
            require(all(item == observed[0] for item in observed), ("changed native result", i, observed))
            outcomes.append(observed[0])
    require(duplicates == [(12, 21, "query"), (12, 21, "qualified")] and fingerprint(sorted(seen)) == CONTEXTS
            and states == {"00000": 54, "42P01": 2} and kinds == {"procedure": 2, "record": 4, "target": 50},
            (duplicates, states, kinds, fingerprint(sorted(seen))))
    require(fingerprint(outcomes) == corpus.NATIVE and fingerprint(syntax) == SYNTAX
            and (not prior or fingerprint(before) == BEFORE),
            ("changed observations", fingerprint(outcomes), fingerprint(syntax), fingerprint(before)))
    boundary = controls(binary, path, pairs)
    pending = dict(function_signature=38, pg_scalar_operands=12, table_function_descriptor=4, call_registry=2)
    if prior:
        require(reasons == pending, ("changed previous deferrals", reasons))
        controls(prior, path, pairs)
    require(digest(binary) == parser and digest(bins / "postgres") == server and
            (not prior or digest(prior) == PRIOR), "changed executables")
    return dict(binarySha256=parser, postgresSha256=server, serverVersion=160015, driverSha256=digest(Path(__file__)),
                priorBinarySha256=PRIOR, priorReportsSha256=BEFORE, openStatementsSha256=corpus.INDEX,
                declarations=len(pairs), callsSha256=corpus.CALLS, syntaxSha256=SYNTAX,
                contexts=len(seen), contextsSha256=CONTEXTS, duplicateOccurrences=duplicates,
                distinctCallers=len({p[k] for p in pairs for k in ("query", "qualified")}),
                resolved=len(seen), resolvedStates=states, byForm=kinds, retained=0, deferred=0,
                priorReasons=pending,
                nativeChecks=len(checks), nativeSha256=corpus.NATIVE, reportsSha256=fingerprint(checks),
                typedChecks=len(checks), assuranceChecks=2 * len(checks), boundaryControls=boundary,
                boundarySha256=CONTROLS)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--prior-binary", type=Path)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--report-json", type=Path)
    args = cli.parse_args()
    with TemporaryDirectory() as folder:
        report = run(args.binary, args.local_bin, Path(folder) / "catalog.json", args.prior_binary)
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["declarations"], "declarations,", report["contexts"], "unique caller contexts,",
          report["resolvedStates"], "and", report["boundaryControls"], "boundary controls")
