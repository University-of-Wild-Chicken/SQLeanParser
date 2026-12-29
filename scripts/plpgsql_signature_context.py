"""Validate a PL/pgSQL domain installation and recover the stock caller."""
import json

from check_postgresql_grammar_cli import require


def signature_caller(body, *, compact=False):
    """Keep the signature refusal separate from results after installation."""
    if "signatureEntry" not in body:
        return body
    pending = body["invocationAssurance"]
    entry = body["signatureEntry"]
    fact = body["independentBody"]
    proof = pending["staticContract"]
    tier = pending["assurance"]
    status, evidence, failure = {
        "declarative": ("valid", "declarative-derivation", "invalid"),
        "executable": ("checked", "checker-acceptance", "rejected"),
    }[tier]
    require(body["status"] == status and body["evidence"] == evidence and body["externalConditions"]
            and body["profile"] == pending["profile"] and "diagnostic" not in body
            and (compact or body["assurance"] == tier)
            and body["stage"] == pending["stage"] == "plpgsql-body"
            and pending["status"] == "unsupported" and pending["evidence"] == "none"
            and pending["diagnostic"]["code"] == "routine_signature"
            and pending["diagnostic"]["message"]
            and "creationAssurance" not in pending and "outputRoutine" not in body
            and fact["conditions"] and fact["scope"], ("signature caller", body))
    require(proof["kind"] == proof["stage"] == "signature" and proof["invocation"] == "unresolved"
            and proof["registration"] == {"status": "invalid", "sqlstate": "42704"}
            and proof["evidence"] == "declarative-derivation" and proof["conditions"] and proof["obligations"],
            ("signature obligation", proof))
    if "creationAssurance" in body:
        creation = body["creationAssurance"]
        require(creation["stage"] == "plpgsql-creation" and creation["status"] == failure
                and "outputRoutine" not in creation
                and (compact or creation["diagnostic"]["code"] == "postgresql.42704"),
                ("stock signature", creation))
    array = fact["stage"] == "signature"
    if array:
        require(fact["rule"] == "missing-array" and fact["sqlstate"] == "42704", fact)
        name = "void"
        missing = dict(position="result", name=name, array=True)
        transfer = dict(rule="return-null", reachesReturn=True, value=None)
        values = [None]
    else:
        name = fact["requiresBinaryInt4"]
        both, fallback = fact["bothNull"], fact["fallback"]
        require(fact["stage"] == "on-entry" and isinstance(name, str) and name and type(both) is bool
                and (fallback is None or type(fallback) is int and 0 <= fallback < 2**31), fact)
        missing = dict(position="inputs", arguments=[1, 2], name=name, array=False)
        transfer = dict(rule="integer-equality", comparisonTypeOid=23, resultTypeOid=16,
                        bothNull=both, singleNullReplacement=fallback)
        values = [None, False, True] if fallback is None else [False, True]
    expected = dict(schema="public", domain=name, baseTypeOid=23,
                    searchPath=["public", "pg_catalog"] if array else ["pg_catalog", "public"],
                    installation="supplied-domain", compiled=True, rule=transfer["rule"], values=values,
                    result="domain[]" if array else "boolean", sqlstate="00000")
    # JSON must keep true/false distinct from integer 1/0.
    actual = [entry, proof["missingType"], proof["conditionalResult"], pending["independentBody"]]
    require(json.dumps(actual, sort_keys=True) == json.dumps([expected, missing, transfer, fact], sort_keys=True),
            ("signature entry", actual))
    prior = dict(pending)
    if compact:
        del prior["staticContract"], prior["assurance"]
    if "creationAssurance" in body:
        prior["creationAssurance"] = body["creationAssurance"]
    return dict(sorted(prior.items()))
