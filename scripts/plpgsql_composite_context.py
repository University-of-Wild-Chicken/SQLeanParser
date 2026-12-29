"""Check a supplied composite invocation and recover its unbound caller."""
import json

from check_postgresql_grammar_cli import require


def same(left, right):
    """JSON booleans are distinct from integer arguments and row fields."""
    return json.dumps(left, sort_keys=True) == json.dumps(right, sort_keys=True)


def expected_call(proof, fact):
    """Derive the standalone type, arguments and result from the stock obligation."""
    target = proof["registration"]["missingType"]
    rule = proof["rule"]
    env = dict(tables=[], routineInvocationArguments=[])
    read = None
    result = {}
    if rule in ("row-literal", "scalar-mismatch"):
        fields = [("x", "integer"), ("y", "varchar")]
        op = "row-construction" if rule == "row-literal" else "scalar-mismatch"
        state = fact.get("sqlstate", "00000")
        if rule == "row-literal":
            layout, = [case for case in proof["descriptorCases"] if case["types"] == ["integer", "varchar"]]
            require(state == layout["sqlstate"] and fact["columns"] == layout["types"], (proof, fact))
            if state == "00000":
                require("overflowOperands" not in fact and same(layout["rows"], fact["rows"]), (proof, fact))
                result["rows"] = [[None, None] if row is None else [row["number"], row["label"]]
                                  for row in layout["rows"]]
            else:
                require("rows" not in layout and "rows" not in fact, (proof, fact))
                if state == "22003":
                    x, y = fact["overflowOperands"]
                    require(all(type(n) is int and 0 <= n < 2**31 for n in (x, y))
                            and x + y >= 2**31 and proof["coercion"] == "positional", fact)
                else:
                    require(state == "42804" and "overflowOperands" not in fact, fact)
        else:
            require(state == "42804", fact)
    elif rule in ("scan", "conflict") or (rule == "stream" and "integerKey" in fact):
        state, read = "42809", target
        if rule == "scan":
            op, fields = "table-scan", [("x", "integer")]
        elif rule == "conflict":
            first, second = fact["fields"]
            op, fields = "variable-conflict", [(first, "bigint"), (second, "bigint")]
        else:
            op, fields = "select-into", [(fact["integerKey"], "integer")]
            env["routineInvocationArguments"] = [0]
    elif rule == "stream" and "map" in fact:
        op, state = "series-map", "42883"
        fields = [("t", "text"), ("i", "integer"), ("b", "boolean")]
        env.update(routineInvocationArguments=[0],
                   plpgsqlRowSource=dict(function=fact["map"], candidates=[], calls=[]))
    else:
        require(rule == "stream" and "nextval" in fact, (proof, fact))
        op, state = "sequence", "42P01"
        fields = [("x", "integer"), ("y", "bigint")]
        env.update(routineInvocationArguments=[1, 1],
                   plpgsqlRowSource=dict(sequence=fact["nextval"], lookup="absent"))
    require(fact["relation" if read else "requiresComposite"] == target
            and type(proof["returnsSet"]) is bool
            and len(proof["inputs"]) == len(env["routineInvocationArguments"])
            and all(same([item["typeOid"], item["position"]], [23, i])
                    for i, item in enumerate(proof["inputs"], 1)), (proof, fact))
    env["plpgsqlCompositeTypes"] = [
        dict(name=target, schema="public", exposeUnqualified=True,
             columns=[dict(name=n, type=t) for n, t in fields])]
    return dict(operation=op, routine=proof["routine"], returnsSet=proof["returnsSet"],
                environment=env, relationRead=read, sqlstate=state, **result)


def composite_caller(body, *, compact=False):
    """Validate the separate installation before comparing historical caller reports."""
    if "compositeReturn" not in body:
        return body
    caller = body["invocationAssurance"]
    proof = caller["staticContract"]
    fact = caller["independentBody"]
    tier = caller["assurance"]
    good, bad, evidence = {"declarative": ("valid", "invalid", "declarative-derivation"),
                           "executable": ("checked", "rejected", "checker-acceptance")}[tier]
    require(caller["status"] == "unsupported" and caller["evidence"] == "none"
            and caller["diagnostic"]["code"] == "routine_plpgsql_arguments" and caller["diagnostic"]["message"]
            and "creationAssurance" not in caller and "outputRoutine" not in body
            and body["profile"] == caller["profile"] and body["stage"] == caller["stage"] == "plpgsql-body"
            and body["externalConditions"] and (compact or body["assurance"] == tier)
            and fact["conditions"] and fact["scope"] and fact["stage"] == "on-entry"
            and same(body["independentBody"], fact), ("unbound composite caller", body))
    require(proof["kind"] == "row-entry" and proof["stage"] == "plpgsql-invocation-context"
            and proof["evidence"] == "declarative-derivation" and proof["registration"]["sqlstate"] == "42704"
            and proof["conditions"] and proof["obligations"], ("composite registration", proof))
    if "creationAssurance" in body:
        create = body["creationAssurance"]
        require(create["stage"] == "plpgsql-creation" and create["status"] == bad
                and "outputRoutine" not in create and (compact or create["diagnostic"]["code"] == "postgresql.42704"),
                ("initial composite CREATE", create))
    expected = expected_call(proof, fact)
    require(same(body["compositeReturn"], expected), ("composite return", expected, body))
    if expected["sqlstate"] == "00000":
        require(body["status"] == good and body["evidence"] == evidence and "diagnostic" not in body, body)
    else:
        require(body["status"] == bad and body["evidence"] == "none"
                and body["diagnostic"]["code"] == "postgresql." + expected["sqlstate"], body)
    prior = dict(caller)
    if compact:
        del prior["staticContract"], prior["assurance"]
    if "creationAssurance" in body:
        prior["creationAssurance"] = body["creationAssurance"]
    return dict(sorted(prior.items()))
