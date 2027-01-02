#!/usr/bin/env python3
"""Compare control 58 under concrete NEW images with PostgreSQL 16.15 trigger firings."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_initial_pl_bodies_cli as pl
from check_domain_production_pairs_cli import typed
from check_plpgsql_trigger_bodies_cli import TRIGGER_BINDING, trigger_output
from check_plpgsql_trigger_transfer_cli import catalog_columns, catalog_row
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest

PRIOR_BINARY = "9b1a90b925701e9e714ffe1bda0d4f11b6e7753157c89e6d2d5077786eefa720"
FORMS = "09580f8e1f5ed95012c47957bae543dd33f93a36419dca0c3b85bb328393b471"
HISTORY = "2b1c8a53cdca06634f2a5e9935780b39f0629559202774c97ca8f0dcd6b6e7f1"
NATIVE = "439ad58915bce9a8686dfbd5f1394be180b111fc8c82047bb8fa0842776c4af2"
CONDITION = ("The reached array_append uses stock overloads. No additional overload or implicit cast "
             "makes a whole NEW row compatible with a text array.")
TRANSFER_GAP = {"code": "plpgsql_trigger_transfer",
                "message": "The supplied binding, images or reached commands do not establish this firing"}


def sources(binary):
    section, sql, *_ = list(pl.control_cases())[58]
    require(section == "triggers" and pl.sha(sql) == "640388b65a1216b616fcb05cb8c1d75071f024475f7910f1d6a11c8e06c151c5",
            "changed PL/pgSQL control 58")
    inputs = {"original": sql, "inverted": sql.replace("i=1", "i<>1"),
              "integer": sql.replace("a text[]", "a int[]"), "cast": sql.replace("a,new", "a,new::text"),
              "old": sql.replace("a,new", "a,old"),
              "separate": sql.replace("a text[];", "a text[]; b text[];").replace("a:=", "b:=")}
    forms = {k: (s, pl.canon(binary, s)) for k, s in inputs.items()}
    require(len(set(inputs.values())) == 6 and fingerprint(forms) == FORMS, ("changed forms", fingerprint(forms)))
    return forms


def observe(pg, sql, value, kind, state):
    literal = "NULL" if value is None else str(value)
    # Obtain the real pg_trigger binding and descriptor before INSERT.
    # The reached error is an incompatible stock overload, not an absent name.
    commands = f"""BEGIN; SET LOCAL search_path=public,pg_catalog; CREATE TABLE probe(i int);
    {sql.rstrip(';')}; CREATE TRIGGER tg BEFORE INSERT ON probe FOR EACH ROW EXECUTE FUNCTION tr();
    SET LOCAL search_path=pg_catalog,public;
    {TRIGGER_BINDING} {catalog_row("probe")}
    SELECT pg_trigger_depth()=0 AND NOT EXISTS (SELECT FROM pg_cast WHERE castsource='probe'::regtype
        AND castcontext='i');
    INSERT INTO probe VALUES({literal}) RETURNING row_to_json(probe); ROLLBACK;"""
    output, stderr = trigger_output(pg, commands, state)
    binding = dict(json.loads(output[0]), arguments=[])
    columns = catalog_columns(output[1], [("i", "int")])
    require(output[2] == "t" and binding["typeBits"] == 7 and binding["functionName"] == "tr"
            and binding["triggerName"] == "tg" and binding["enabled"] == "O", (sql, output))
    require(all(binding[k] > 0 for k in ("relationOid", "functionOid", "triggerOid")), binding)
    if state:
        base = "integer" if kind == "integer" else "text"
        require(len(output) == 3 and f"function array_append({base}[], probe) does not exist" in stderr,
                (kind, sql, stderr))
    else:
        require([json.loads(r) for r in output[3:]] == [{"i": value}], (kind, sql, output))
    table = dict(schema="public", name="probe", exposeUnqualified=True, columns=columns)
    site = dict(schema="public", table="probe", rowLevel=True, operation="insert", timing="before")
    return dict(tables=[table], triggerBinding=binding, triggerInvocation=site,
                triggerImages=dict(old=None, new=[value], absentTargets=[]), triggerDepth=1)


def guards(schema):
    for name in ("triggerImages", "triggerDepth"):
        yield name, {k: v for k, v in schema.items() if k != name}
    for key, patch in (("old", dict(old=[1])), ("width", dict(new=[1, 2])), ("type", dict(new=["1"]))):
        yield key, dict(schema, triggerImages=dict(schema["triggerImages"], **patch))
    yield "binding", dict(schema, triggerBinding=dict(schema["triggerBinding"], functionName="other"))
    yield "depth", dict(schema, triggerDepth=0)


def firing_body(body, schema, value, state, conditions):
    transfer = dict(stage="trigger-firing", descriptorStatus="unsupported", descriptorDiagnostic="plpgsql_expression",
                    depth=1, triggerOid=schema["triggerBinding"]["triggerOid"], notices=[], warnings=[],
                    sqlstate=state or "00000")
    if state:
        require(body["status"] == "invalid" and body["diagnostic"]["code"] == "postgresql.42883"
                and body["evidence"] == "none" and body["externalConditions"] == conditions + [CONDITION],
                (schema, body))
    else:
        require(body["status"] == "valid" and body["typePrecision"] == "exact"
                and body["evidence"] == "declarative-derivation" and body["externalConditions"] == conditions
                and body["outputColumns"] == body["outputCollations"] == [], (schema, body))
        transfer.update(returnedImage="new", returnedRow={"i": value}, effectiveRow={"i": value})
    require(body["triggerInvocationChecked"] and body["triggerTransfer"] == transfer, (schema, body))


def inspect(binary, path, sql, schema):
    row, = typed(binary, path, [sql], schema)
    body = pl.command(binary, sql, ["--assurance", "contract", "--schema", path])
    creation = body.pop("creationAssurance")
    require(creation["status"] == "unsupported" and creation["stage"] == "plpgsql-creation"
            and creation["diagnostic"]["code"] == "plpgsql.creation_catalog", creation)
    require(body["stage"] == "plpgsql-body" and row["static"] == dict(creation, bodyAssurance=body), row)
    checked = pl.command(binary, sql, ["--assurance", "checked", "--schema", path])
    require(checked == dict(pl.as_checked(body), creationAssurance=pl.as_checked(creation)), (sql, checked))
    # Only the server-chosen address varies between the two transactions.
    if "triggerTransfer" in body:
        require(body["triggerTransfer"]["triggerOid"] == schema["triggerBinding"]["triggerOid"], body)
    return row["ast"], row["canonical"], creation, body


def stable(report):
    result = deepcopy(report)
    if "triggerTransfer" in result[3]:
        result[3]["triggerTransfer"]["triggerOid"] = "observed"
    return result


def replay(args, pg, path, forms):
    history, changed, observations, reports = [], [], [], []
    conditions = None

    def check(label, pair, inputs, value, state, outcome):
        nonlocal conditions
        compared = []
        for sql, schema in zip(pair, inputs, strict=True):
            current = inspect(args.binary, path, sql, schema)
            ast, canonical, creation, body = current
            require(canonical == pair[1] + ";", (label, canonical))
            before = current
            if outcome == "open" or (outcome == "failure" and args.baseline_only):
                code = "plpgsql_expression" if label in ("triggerImages", "triggerDepth") else TRANSFER_GAP["code"]
                require(body["status"] == "unsupported" and body["diagnostic"]["code"] == code
                        and "triggerTransfer" not in body and "triggerInvocationChecked" not in body, (label, body))
            else:
                if conditions is None:
                    conditions = body["externalConditions"]
                    require(len(conditions) == 3, conditions)
                firing_body(body, schema, value, state, conditions)
                if outcome == "failure":
                    prior = dict(assurance="declarative", diagnostic=TRANSFER_GAP, evidence="none",
                                 profile="sqlean-pg16-routine-body-v0.1", stage="plpgsql-body", status="unsupported")
                    before = (ast, canonical, creation, prior)
            if args.prior_binary:
                require(inspect(args.prior_binary, path, sql, schema) == before, ("prior mismatch", label, value))
            compared.append((stable(before), stable(current)))
        require(compared[0] == compared[1], ("changed rendering", label, value))
        saved, now = compared[0]
        history.append([label, value, saved])
        reports.append([label, value, now])
        if saved != now:
            changed.append([label, value])

    for kind, pair in forms.items():
        for value in ([2, 1, None] if kind in ("original", "inverted") else [1]):
            if kind in ("original", "inverted"):
                reached = value is not None and (value == 1) == (kind == "original")
                outcome = "failure" if reached else "return"
                state = "42883" if reached else None
            else:
                state, outcome = (None if kind == "cast" else "42883"), "open"
            inputs = [observe(pg, sql, value, kind, state) for sql in pair]
            check(kind, pair, inputs, value, state, outcome)
            observations.append([kind, value, state or "00000"])
            if kind == "original" and value == 1:
                for (k, a), (other, b) in zip(*map(guards, inputs), strict=True):
                    require(k == other, k)
                    check(k, pair, [a, b], value, None, "open")
    require(fingerprint(history) == HISTORY and fingerprint(observations) == NATIVE,
            ("prior or native drift", fingerprint(history), fingerprint(observations)))
    require(changed == ([] if args.baseline_only else [["original", 1], ["inverted", 2]]), changed)
    return dict(native=observations, changed=changed, priorReportsSha256=HISTORY, reportsSha256=fingerprint(reports),
                nativeSha256=NATIVE, nativeChecks=2*len(observations), typedForms=2*len(reports),
                directAssuranceChecks=4*len(reports), guards=len(reports)-6)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=pl.EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--baseline-only", action="store_true")
    args = parser.parse_args()
    paths = [args.binary, args.local_bin / "postgres", Path(__file__)] + ([args.prior_binary] if args.prior_binary else [])
    hashes = [digest(p) for p in paths]
    forms = sources(args.binary)
    with pl.connection(args) as pg, TemporaryDirectory() as tmp:
        require(pl.native(pg, pl.CLEAN) == "t", "unexpected native environment")
        require(pl.native(pg, "SELECT count(*)=1 AND bool_and(pronamespace='pg_catalog'::regnamespace "
                              "AND proargtypes::text='5078 5077') FROM pg_proc WHERE proname='array_append'") == "t",
                "unexpected array_append overload")
        report = replay(args, pg, Path(tmp) / "schema.json", forms)
    require([digest(p) for p in paths] == hashes, "changed parser, driver or server")
    report.update(binarySha256=hashes[0], postgresSha256=hashes[1], driverSha256=hashes[2],
                  serverVersion=160015, postgresCommit=COMMIT, priorBinarySha256=PRIOR_BINARY,
                  formsSha256=FORMS, baselineOnly=args.baseline_only)
    if args.prior_binary:
        report["replayedPriorSha256"] = hashes[3]
    if args.report_json:
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("Whole NEW row append", report["changed"], report["nativeChecks"], "native firings")


if __name__ == "__main__":
    main()
