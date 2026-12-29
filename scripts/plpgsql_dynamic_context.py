"""Keep conditional entry distinct from the still unknown PL/pgSQL command."""
import json

from check_postgresql_grammar_cli import require


def command_caller(body, requested=None):
    """Verify a command family and return the independent single-call obligation."""
    context = body["commandContext"]
    pending = body["invocationAssurance"]
    plan = pending["staticContract"]
    specialization = plan["specialization"]
    schema = specialization["schema"] or "public"
    installation = {"pg_temp": "temporary", "public": "public"}.get(schema, "supplied-schema")
    policy = "checked-bindings" if requested is None else "supplied-bindings"
    evidence = {"declarative": ("valid", "declarative-derivation"), "executable": ("checked", "checker-acceptance")}
    require((body["status"], body["evidence"]) == evidence[body["assurance"]] and
            body["stage"] == pending["stage"] == "plpgsql-body" and body["externalConditions"] and
            pending["profile"] == body["profile"] == "sqlean-pg16-routine-body-v0.1" and
            pending["assurance"] == body["assurance"] and pending["status"] == "unsupported" and
            pending["evidence"] == "none" and pending["diagnostic"]["code"] == "plpgsql_dynamic_sql" and
            all(key not in body for key in ("dynamicCommandBinding", "diagnostic", "staticContract")) and
            "creationAssurance" not in pending and plan["kind"] == "dynamic" and
            plan["stage"] == "conditional-plpgsql-body" and specialization["callerSupplied"] is False and
            plan["conditions"] and plan["obligations"], ("changed PL/pgSQL caller", context))
    inputs = plan["inputs"]
    require(len(inputs) in (1, 2) and inputs[0]["type"] == "text" and
            isinstance(specialization["initialCatalog"], bool), ("invalid command inputs", inputs))
    second = "plpgsqlCommandSecondArgument"
    bindings = context["bindings"]
    require(context == dict(kind="dynamic", policy=policy, installation=installation, schema=schema,
                            rule=plan["rule"], bindings=bindings) and isinstance(bindings, list) and
            bindings and (requested is None or
                          json.dumps(bindings, sort_keys=True) == json.dumps(requested, sort_keys=True)),
            ("changed command family", context))
    for env in bindings:
        require(env["tables"] == [] and isinstance(env["plpgsqlCommandText"], str) and
                set(env) <= {"tables", "plpgsqlCommandText", "plpgsqlInitialCatalog", second}
                and isinstance(env.get("plpgsqlInitialCatalog", False), bool)
                and (second in env) == (len(inputs) == 2)
                and (second not in env or type(env[second]) is {"boolean": bool, "text": str}.get(inputs[1]["type"]))
                and (not specialization["initialCatalog"] or env.get("plpgsqlInitialCatalog") is True),
                ("incomplete command binding", context))
    return pending
