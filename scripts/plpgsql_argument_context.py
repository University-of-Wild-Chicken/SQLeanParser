"""Validate a named-type installation before recovering its unresolved PL/pgSQL caller."""
from check_postgresql_grammar_cli import require
from plpgsql_composite_context import same


def domain(name, base, operation):
    binding = dict(schema="public", layers=[name], baseOid=base, typmod=-1,
                   notNull=False, checks=[], default=None)
    return dict(domain=name, operation=operation, baseOid=base, binding=binding)


def result_domain(proof, fact):
    target = proof["domain"]
    writes, base, inputs = proof["writes"], proof["baseOid"], proof["inputOids"]
    forms = {
        ("argument-1",): ("text-cast", 25, "text", [25]),
        ("null", "argument-1"): ("integer-local", 23, "integer", [23]),
        ("null", "array[1,2]"): ("array-local", 1007, "integer[]", [23, 23]),
        ("null", "array[1,2]", "array[1,3]"): ("overwrite-cell", 1007, "integer[]", [23, 23, 23]),
    }
    op, oid, label, args = forms[tuple(writes)]
    require(proof["kind"] == "domain-entry" and proof["stage"] == "on-entry"
            and fact["requiresDomain"] == target and fact["base"] == label
            and fact["ordered"] is (op == "overwrite-cell")
            and same([base, inputs], [oid, args]), (proof, fact))
    return domain(target, oid, op)


def input_type(proof, fact, actual):
    name, rule = proof["missingType"], proof["rule"]
    require(proof["kind"] == "input-binding" and proof["stage"] == "signature"
            and proof["evidence"] == "declarative-derivation" and proof["routine"]
            and proof["registration"] == dict(sqlstate="42704", status="invalid"), proof)
    oid = 100000  # The existing example illustrates substitution, not an assigned pg_type OID.
    args, result = [oid], oid
    if rule == "domain":
        require(fact["requiresPositiveInt4"] == name, fact)
        if "subtract" in fact:
            a, b = actual["subtract"]
            require(all(type(n) is int and 0 <= n < 2**31 for n in (a, b))
                    and same(a + b, fact["subtract"]), (fact, actual))
            expected = domain(name, 23, "decrement")
            expected.pop("baseOid")
            expected.update(subtract=[a, b], minimumNonNull=-(2**31) + a + b)
        else:
            op = {"23502": "implicit-null", "23514": "zero-initializer"}[fact["sqlstate"]]
            expected = domain(name, 23, op)
    elif rule == "array":
        require(fact["arrayDomain"] == name, fact)
        args, result = [oid, oid], 16
        expected = domain(name, 1007, "array-equality")
    elif rule in ("transition", "finish", "predicate"):
        require(fact["requiresComposite"] == name, fact)
        if rule == "predicate":
            require(same(fact["greaterThan"], 0), fact)
            op, fields, result = "compare", [fact["integerField"]], 16
        else:
            # Only field names are shared. The previous proof used bigint.
            op, fields = fact["operation"], fact["bigintFields"]
            if rule == "transition":
                args = [oid, 23]
                require(op == "accumulate", fact)
            else:
                result = 23
                require(op in ("divide", "narrow"), fact)
        require(len(set(fields)) == len(fields) == (2 if op in ("accumulate", "divide") else 1), fields)
        expected = dict(type=name, operation=op, fields=fields, fieldOid=23)
    elif rule == "identity":
        require(fact["requiresBase"] == name and same(fact["inputPosition"], 1), fact)
        expected = dict(type=name, rule=rule)
    elif rule == "enum":
        require(fact["requiresEnum"] == name, fact)
        result = 25
        expected = dict(type=name, rule=rule, suffix=fact["append"])
    else:
        require(rule == "negate" and fact["inputType"] == name, fact)
        args, result = [oid, oid], 16
        expected = dict(type=name, rule=rule, function=fact["negate"])
    example = dict(oid=oid, inputs=args, result=result, returnsSet=False, composite="fields" in expected)
    require(same(proof["signatureExample"], example), (proof, example))
    return expected


def argument_caller(body, *, compact=False):
    """Only project a historical caller after checking both independent contexts."""
    if "argumentEntry" not in body:
        return body
    caller = body["invocationAssurance"]
    proof, fact = caller["staticContract"], caller["independentBody"]
    tier = caller["assurance"]
    good, bad, evidence = {"declarative": ("valid", "invalid", "declarative-derivation"),
                           "executable": ("checked", "rejected", "checker-acceptance")}[tier]
    require(caller["status"] == "unsupported" and caller["evidence"] == "none"
            and caller["diagnostic"]["message"] and "creationAssurance" not in caller
            and not {"signatureEntry", "compositeReturn", "diagnostic", "outputRoutine"}.intersection(body)
            and body["profile"] == caller["profile"] and body["stage"] == caller["stage"] == "plpgsql-body"
            and body["externalConditions"] and (compact or body["assurance"] == tier)
            and body["status"] == good and body["evidence"] == evidence
            and fact["conditions"] and fact["scope"] and fact["stage"] == "on-entry"
            and same(body["independentBody"], fact) and proof["invocation"] == "unresolved"
            and proof["conditions"] and proof["obligations"], ("unbound argument caller", body))
    if "creationAssurance" in body:
        create = body["creationAssurance"]
        require(create["stage"] == "plpgsql-creation" and create["status"] == bad
                and "outputRoutine" not in create and (compact or create["diagnostic"]["code"] == "postgresql.42704"),
                ("initial argument CREATE", create))
    actual = body["argumentEntry"]
    code = caller["diagnostic"]["code"]
    if code == "routine_plpgsql_arguments":
        expected = result_domain(proof, fact)
    else:
        require(code == "routine_signature", body)
        expected = input_type(proof, fact, actual)
    expected.update(schema="public", scope="every-admitted-input", sqlstate="00000")
    require(same(actual, expected), ("argument installation", expected, body))
    prior = dict(caller)
    if compact:
        del prior["staticContract"], prior["assurance"]
    if "creationAssurance" in body:
        prior["creationAssurance"] = body["creationAssurance"]
    return dict(sorted(prior.items()))
