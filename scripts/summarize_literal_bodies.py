"""Attach an independent check to each deferred body in the fixed CLI cohort."""
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from sql_family_context import invocation
from plpgsql_dynamic_context import command_caller
from plpgsql_signature_context import signature_caller
from check_initial_routine_options_cli import assurance
from check_invocation_supplements_cli import declarations, verify_fact
from check_plpgsql_session_commands_cli import inputs, spellings
from check_postgresql_grammar_cli import require


def bound(binary, path, stmt, contexts):
    evidence = []
    name = contexts.get(stmt["canonical"])
    if name:
        environments = inputs(name)
    else:
        stock = stmt["ast"]["routine"]["definition"]["name"] in ("test_tag", "inspect_foreign")
        env = {"tables": [], "plpgsqlCommandText": "SELECT 3 AS a"}
        if stock:
            env["plpgsqlInitialCatalog"] = True
        environments = [env]
    for env in environments:
        path.write_text(json.dumps(env))
        first, second = [assurance(binary, text, "contract", path)
                         for text in (stmt["source"], stmt["canonical"])]
        require(first == second and first["status"] == "valid" and first["externalConditions"] and
                first["evidence"] == "declarative-derivation", (env, first, second))
        evidence.append({"binding": first["dynamicCommandBinding"], "context": env})
    return evidence


def caller(body):
    if "signatureEntry" in body:
        return signature_caller(body)
    return command_caller(body) if "commandContext" in body else invocation(body)


def symbolic_contract(binary, item, row):
    """Demand a checked open contract for both spellings of each unresolved invocation."""
    expected = {"supplied-command": "dynamic", "missing-type": "signature", "polymorphic": "polymorphic"}[row["kind"]]
    first = caller(item["static"]["bodyAssurance"])
    contract = first["staticContract"]
    require(contract["kind"] == expected and contract["conditions"] and contract["obligations"]
            and isinstance(contract["stage"], str) and contract["stage"], row)
    for text in (item["source"], item["canonical"]):
        script = json.loads(subprocess.check_output([binary, "--postgres-typed"], input=text, text=True, timeout=30))
        only, = script["statements"]
        body = caller(only["static"]["bodyAssurance"])
        for context in ("familyContext", "commandContext", "polymorphicEntry", "signatureEntry"):
            require(only["static"]["bodyAssurance"].get(context) == row.get(context), row)
        require(body["status"] == "unsupported" and body["diagnostic"] == first["diagnostic"]
                and body["staticContract"] == contract and only["canonical"] == item["canonical"], row)
    return contract


def body_evidence(binary, accepted):
    helpers = {canonical: name for name, (_, canonical) in spellings(binary)}
    declarations_by_name, _ = declarations(binary)
    known = {canonical: name for name, (_, canonical) in declarations_by_name.items()}
    rows = []
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "arguments.json"
        for old in accepted:
            pending = [i for i, (_, _, body) in enumerate(old["previous"]) if body and body[0] == "unsupported"]
            if not pending:
                continue
            script = json.loads(subprocess.check_output([binary, "--postgres-typed"], input=old["sql"],
                                                        text=True, timeout=30))
            for i in pending:
                item = script["statements"][i]
                outer = item["static"]
                body = outer["bodyAssurance"]
                gap = old["previous"][i][2][1]
                row = dict(sqlSha256=old["id"], position=i, previous=gap, current=body["status"])
                if gap == "plpgsql_dynamic_sql":
                    row.update(kind="supplied-command", commandContext=body["commandContext"],
                               evidence=bound(binary, path, item, helpers))
                    body = command_caller(body)
                    require(body["diagnostic"]["code"] == gap and all(
                        e["context"] in row["commandContext"]["bindings"] for e in row["evidence"]), row)
                elif gap == "routine_signature":
                    fact = body["independentBody"]
                    require(outer["status"] == "invalid" and outer["diagnostic"]["code"] == "postgresql.42704"
                            and fact["stage"] in ("signature", "on-entry") and fact["conditions"], row)
                    row.update(kind="missing-type", evidence=fact, signatureEntry=body["signatureEntry"])
                    body = signature_caller(body)
                else:
                    name = known[item["canonical"]]
                    for key in ("familyContext", "polymorphicEntry"):
                        if key in body:
                            row[key] = body[key]
                    body = invocation(body)
                    verify_fact(name, body)
                    field = next(k for k in ("entryFlow", "independentBody", "polymorphicFamily") if k in body)
                    row.update(kind="initializer" if name == "temporary" else "polymorphic",
                               evidence=body[field], rule=name)
                if body["status"] == "unsupported":
                    row["staticContract"] = symbolic_contract(binary, item, row)
                rows.append(row)
    counts = Counter(r["kind"] for r in rows)
    require(counts == {"supplied-command": 36, "missing-type": 2, "initializer": 1, "polymorphic": 12}, counts)
    bindings = Counter(e["binding"] for r in rows if r["kind"] == "supplied-command" for e in r["evidence"])
    require(bindings == {"argument": 21, "prepared-statement": 13, "temporary-view": 5}, bindings)
    contracts = Counter(r["staticContract"]["kind"] for r in rows if "staticContract" in r)
    require(contracts == {"dynamic": 36, "signature": 2, "polymorphic": 12}, contracts)
    return dict(counts=counts, bindings=bindings, staticContracts=contracts, rows=rows)
