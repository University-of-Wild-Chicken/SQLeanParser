#!/usr/bin/env python3
"""Replay conditional data-trigger contexts in a private PostgreSQL 16.15 cluster."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_initial_pl_bodies_cli as initial
import check_plpgsql_trigger_transfer_cli as transfer
from check_assurance_cli import EXE
from check_create_schema_cli import native
from check_domain_production_pairs_cli import digest, typed
from check_plpgsql_creation_actions_cli import inspect_creation
from check_plpgsql_signature_actions_cli import inspect_action
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from plpgsql_body_context import symbolic_body
from plpgsql_installed_context import installed_caller

# Freezes both SQL forms, typed trees, conditional registration and the
# unresolved body (including the diagnostic and every obligation).
PAIRS = "1db0db3f09a9697a4bca527f0a9fa09e582a2a4dc5d793cb3128e8dae2f93d63"
TREES = "0988278cd075ccdbdd370be45d5fe69c9329131b610b969dc51ea1447c52ce6b"
PRIOR = "816c6ae17830191d8fa6a0ddea48d231d4c87bf6efe481ff8b10062692fcd90c"
MISSING = ("postgres_fdw", 1462)
EMPTY = dict(tables=[])
UNRELATED = dict(tables=[dict(schema="public", name="unrelated", exposeUnqualified=True,
                              columns=[dict(name="x", type="int", nullable=True)])])
SITE = dict(schema="public", table="probe", operation="insert", timing="before", rowLevel=True)


def descriptor(**fields):
    cols = [dict(name=n, type=t, nullable=True) for n, t in fields.items()]
    return dict(tables=[dict(schema="public", name="probe", exposeUnqualified=True, columns=cols)],
                triggerInvocation=SITE)


def checked(doc):
    """Both tiers must retain the same plan, caller, diagnostic and conditions."""
    status = {"valid": "checked", "invalid": "rejected", "unsupported": "unsupported"}[doc["status"]]
    result = dict(doc, status=status, assurance="executable",
                  evidence="checker-acceptance" if status == "checked" else "none")
    if "typePrecision" in result:
        result["typePrecision"] = "family"
    return result


def direct(binary, path, sql, static):
    creation = static.copy()
    body = creation.pop("bodyAssurance")
    for tier, answer, install in [("contract", body, creation), ("checked", checked(body), checked(creation))]:
        report = initial.command(binary, sql, ["--assurance", tier, "--schema", path])
        require(report == dict(answer, creationAssurance=install), (sql, tier, report, answer))


def reviewed(args, path):
    sources = transfer.sources()
    keys = sorted(k for k in sources if transfer.descriptor_outcome(k, {})[1] != "routine_plpgsql_fallthrough")
    require(len(keys) == 57 and digest([(k, transfer.PINS[k]) for k in keys]) == PAIRS, keys)
    texts = [sources[k] for k in keys]
    docs = typed(args.binary, path, texts, EMPTY)
    require(digest([r["ast"] for r in docs]) == TREES, "trigger tree drift")
    forms = [(source, item["canonical"]) for source, item in zip(texts, docs, strict=True)]
    for k, pair in zip(keys, forms, strict=True):
        source, rendered = pair
        require(rendered.endswith(";") and
                (initial.sha(source), initial.sha(rendered[:-1])) == transfer.PINS[k], k)
    inputs = [sql for pair in forms for sql in pair]
    # Adding an unrelated relation is outside the empty-profile rule.
    # It recovers the exact pending judgment independently of bodyContext.
    other = typed(args.binary, path, inputs, UNRELATED)
    fresh = typed(args.binary, path, inputs, None)
    variables = typed(args.binary, path, inputs, dict(EMPTY, rawModeVariables=[]))
    explicit = typed(args.binary, path, inputs, EMPTY)
    # Recover the earlier obligations from the independent relation
    # control. Empty variable lists now preserve the first-use decision.
    previous = [dict(v["static"], bodyAssurance=o["static"]["bodyAssurance"])
                for v, o in zip(variables[::2], other[::2], strict=True)]
    require(digest(previous) == PRIOR, "prior trigger plans changed")
    for i, (k, pair) in enumerate(zip(keys, forms, strict=True)):
        origin = docs[i]
        for j, sql in enumerate(pair, 2*i):
            for parsed in (explicit[j], fresh[j], other[j], variables[j]):
                require(parsed["ast"] == origin["ast"] and parsed["canonical"] == pair[1], k)
            entry = explicit[j]["static"]
            require(entry == origin["static"], ("rendered contract changed", k))
            direct(args.binary, path, sql, entry)
            supplied = other[j]["static"]
            pending = supplied["bodyAssurance"]
            require(supplied["status"] == pending["status"] == "unsupported" and
                    "bodyContext" not in pending, (k, supplied))
            require(variables[j]["static"] == entry, ("empty variable list changed trigger judgment", k))
            check_body(k, entry, pending, fresh[j]["static"], args.baseline)
    return dict(zip(keys, forms, strict=True))


def check_body(k, entry, pending, fresh, baseline):
    body = entry["bodyAssurance"]
    plan = pending["staticContract"]
    kind = "trigger-fields" if k in transfer.WRITES or k in {("generated", 626), ("triggers", 1750)} else "trigger-transfer"
    require(plan["kind"] == kind and plan["conditions"] and plan["obligations"] and
            body["staticContract"] == plan and body["stage"] == "plpgsql-body" and
            entry["stage"] == "plpgsql-creation" and entry["status"] == "valid", (k, entry))
    key, _ = transfer.PINS[k]
    first = fresh["bodyAssurance"]
    if k == MISSING:
        require(key not in initial.ALL and inspect_action(entry)["schema"] == "S 1" and
                fresh["status"] == "invalid" and fresh["diagnostic"]["code"] == "postgresql.3F000" and
                installed_caller(first)["status"] == "unsupported" and "bodyContext" not in first, fresh)
        if not baseline:
            require(first["status"] == "valid" and first["directContract"] == plan
                    and first["installedBody"]["environment"] == descriptor(c3="text"), fresh)
    else:
        reg = inspect_creation(entry)
        require(fresh["status"] == "valid" and initial.ALL[key][1] == "trigger:" + reg["name"], k)
        initial.check_body(dict(first, creationAssurance=fresh), initial.ALL[key])
    if baseline:
        require(body == pending, (k, body))
        return
    ctx = body["bodyContext"]
    require(symbolic_body(body) == pending and ctx["kind"] == kind and
            body["externalConditions"] and "triggerInvocationChecked" not in body, (k, body))
    if k == MISSING:
        require(ctx["site"] == "descriptor" and body["status"] == "valid" and
                body["evidence"] == "declarative-derivation" and "diagnostic" not in body and
                ctx["facts"] == dict(schema="S 1", routine="f_brtrig", environment=descriptor(c3="text")) and
                any("S 1" in s for s in body["externalConditions"]), body)
    else:
        require(ctx["site"] == "trigger" and ctx["facts"] ==
                dict(installation="stock", schema="public", routine=reg["name"]) and
                all(s in body["externalConditions"] for s in first["externalConditions"])
                and all(body.get(f) == first.get(f) for f in ("diagnostic", "status", "evidence")), (k, body, first))


def installed(pg, args, path, sql):
    """Keep the failed stock registration separate from the installed-body assumption."""
    native(pg, sql, "3F000")
    for field, error in (("c3", None), ("other", "42703")):
        item, = typed(args.binary, path, [sql], descriptor(**{field: "text"}))
        direct(args.binary, path, sql, item["static"])
        body = item["static"]["bodyAssurance"]
        require("bodyContext" not in body and body["status"] == ("invalid" if error else "valid"), body)
        setup = f'''BEGIN; CREATE SCHEMA "S 1"; {sql}
            CREATE TABLE public.probe({field} text);
            CREATE TRIGGER t BEFORE INSERT ON public.probe FOR EACH ROW
                EXECUTE FUNCTION "S 1".f_brtrig();'''
        native(pg, setup + "ROLLBACK")
        result = native(pg, setup + "INSERT INTO probe VALUES ('abc'), (NULL) RETURNING "
                        "coalesce(" + field + ", '<null>'); ROLLBACK", error)
        if error:
            require(body["diagnostic"]["code"] == "postgresql." + error, body)
        else:
            require(body["triggerInvocationChecked"] and body["checkedTriggerFields"]["kind"] == "trigger-fields"
                    and result == "abc_trig_update\n<null>", (result, body))


def projected(pg, args, path):
    """Repeated fields coalesce. Conflicting projections stay open."""
    header = 'CREATE FUNCTION "S 1".project_new() RETURNS trigger LANGUAGE plpgsql AS $$BEGIN '
    valid = header + "NEW.a:=NEW.x+NEW.a; NEW.note:=NEW.tag || '!'; NEW.a:=NEW.a-1; RETURN NEW; END$$;"
    conflict = header + "NEW.a:=NEW.x+1; NEW.note:=NEW.x||'!'; RETURN NEW; END$$;"
    env = descriptor(a="integer", x="integer", note="text", tag="text")
    original, excluded = typed(args.binary, path, [valid, conflict], EMPTY)
    require(initial.sha(original["canonical"]) ==
            "e39f32eec6f79cade858229cd3f2f8804068eacda4c5342ec2c5e3f8285b1e3b", original)
    for sql in (conflict, excluded["canonical"]):
        direct(args.binary, path, sql, excluded["static"])
        body = excluded["static"]["bodyAssurance"]
        require(body["status"] == "unsupported" and "bodyContext" not in body, body)
    for sql in (valid, original["canonical"]):
        path.write_text(json.dumps(EMPTY))
        direct(args.binary, path, sql, original["static"])
        body = original["static"]["bodyAssurance"]
        if args.baseline:
            require(body["status"] == "unsupported" and "bodyContext" not in body, body)
        else:
            ctx = body["bodyContext"]
            require(body["status"] == "valid" and ctx["site"] == "descriptor" and
                    ctx["facts"]["environment"] == env, body)
        explicit, = typed(args.binary, path, [sql], env)
        firing = explicit["static"]["bodyAssurance"]
        require(firing["status"] == "valid" and firing["checkedTriggerFields"] == body["staticContract"], firing)
        row = native(pg, f'''BEGIN; CREATE SCHEMA "S 1"; {sql}
            CREATE TABLE public.probe(a integer, x integer, note text, tag text);
            CREATE TRIGGER t BEFORE INSERT ON public.probe FOR EACH ROW EXECUTE FUNCTION "S 1".project_new();
            INSERT INTO probe VALUES(1,5,NULL,'tag') RETURNING *; ROLLBACK''')
        require(row == "5|5|tag!|tag", row)


def alternate(pg, args, path, k, sql):
    # A present DML target changes 42P01 to success. Arithmetic at the
    # integer limit changes a well-typed NEW assignment to 22003.
    case = list(transfer.cases(k))[-1 if k == ("postgres_fdw", 1588) else 0]
    env, observed = transfer.observe(pg, sql, case)
    item, = typed(args.binary, path, [sql], env)
    direct(args.binary, path, sql, item["static"])
    answer = item["static"]["bodyAssurance"]
    state = "22003" if k == ("postgres_fdw", 1588) else "00000"
    require("bodyContext" not in answer and answer["triggerInvocationChecked"] and
            answer["status"] == ("valid" if state == "00000" else "invalid") and
            observed["sqlstate"] == state, (k, answer, observed))
    actual = answer["triggerTransfer"].copy()
    for field in ("descriptorStatus", "descriptorDiagnostic"):
        actual.pop(field)
    if "outputRelation" in actual:
        rel = actual["outputRelation"]
        rel["rows"] = transfer.sorted_rows(rel["rows"])
    require(actual == observed, (k, actual, observed))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    binary = sha256(args.binary.read_bytes()).hexdigest()
    counts, receipts = Counter(), []
    with TemporaryDirectory() as folder:
        path = Path(folder) / "schema.json"
        forms = reviewed(args, path)
        with connection(args) as pg:
            require(native(pg, initial.CLEAN) == "t", "unexpected initial PostgreSQL profile")
            for k, pair in forms.items():
                if k == MISSING:
                    for sql in pair:
                        installed(pg, args, path, sql)
                    continue
                receipt = initial.compare_pair(pg, *pair)
                require(receipt["sourceSqlstate"] == receipt["canonicalSqlstate"], receipt)
                counts[receipt["sourceSqlstate"]] += 1
                receipts.append(dict(file=k[0], line=k[1], sqlSha256=transfer.PINS[k][0], **receipt))
                if k in {("postgres_fdw", 1588), ("plpgsql", 130)}:
                    for sql in pair:
                        alternate(pg, args, path, k, sql)
            projected(pg, args, path)
            require(native(pg, initial.CLEAN) == "t" and
                    native(pg, """SELECT to_regnamespace('"S 1"') IS NULL""") == "t", "fixture escaped rollback")
    require(counts == {"00000": 37, "42P01": 16, "42883": 3}, counts)
    require(binary == sha256(args.binary.read_bytes()).hexdigest(), "parser changed during replay")
    result = dict(baseline=args.baseline, parserSha256=binary, postgres=160015, pairSha256=PAIRS,
                  astSha256=TREES, priorSha256=PRIOR, freshFirings=counts, formsPerDefinition=2,
                  separateSchema=dict(file=MISSING[0], line=MISSING[1], freshCreation="3F000",
                                      installed="00000", missingField="42703"),
                  alternateFirings=dict(overflow="22003", presentTarget="00000"),
                  authored=dict(repeatedFields="00000", conflictingFields="unsupported"), receipts=receipts)
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(f"Checked 57 trigger pairs (baseline={args.baseline}), 56 initial firings {dict(counts)}, "
          "one missing schema, independent installation and alternate firing contexts.")


if __name__ == "__main__":
    main()
