"""Validate a specialized PL body and recover its original open obligation."""


def symbolic_body(result):
    """Works for direct answers, bodyAssurance and compact corpus observations."""
    if "bodyContext" not in result:
        return result
    context = result["bodyContext"]
    compact = "prerequisites" in result
    plan = result["prerequisites" if compact else "staticContract"]
    assert context["kind"] == plan["kind"] and plan["conditions"] and plan["obligations"], result
    assert context["independentOfCreation"] is True and result["stage"] == "plpgsql-body"
    assert context["site"] in {"call", "trigger", "event", "row", "argument", "descriptor",
                               "compilation", "composite-target", "extension"}
    assert context["facts"] and result["externalConditions"], context
    assert context["priorDiagnostic"]["code"] and context["priorDiagnostic"]["message"]
    status = result["status"]
    if status in {"valid", "checked"}:
        assert result.get("diagnostic") is None
        assert result["evidence"] == ("declarative-derivation" if status == "valid" else "checker-acceptance")
    else:
        assert status in {"invalid", "rejected"} and result["evidence"] == "none", result
        assert result["diagnostic"]["code"].startswith("postgresql."), result
    keys = ("assurance", "stage", "profile", "name", "creationAssurance")
    prior = dict({k: result[k] for k in keys if k in result}, status="unsupported", evidence="none",
                diagnostic=context["priorDiagnostic"], staticContract=plan)
    # Existing CLI digests retain the JSON object order emitted by Lean.
    return dict(sorted(prior.items()))


def stock_obligation(sql, body, site):
    """Compare the specialization with the independent initial use before checking its plan."""
    from check_assurance_cli import EXE
    from check_sql_polymorphic_families_cli import assurance
    context = body["bodyContext"]
    assert context["site"] == site, (sql, context)
    tier = {"declarative": "contract", "executable": "checked"}[body["assurance"]]
    initial = assurance(EXE, sql, tier)
    for key in ("status", "stage", "diagnostic", "evidence", "externalConditions"):
        assert body.get(key) == initial.get(key), (sql, key, body, initial)
    if site == "compilation":
        assert context["facts"] == initial["compileFailure"]
    else:
        assert site in {"trigger", "event", "call"} and context["facts"]["installation"] == "stock"
        assert initial["creationAssurance"]["status"] in ("valid", "checked")
    return symbolic_body(body)
