"""Validate installed PL/pgSQL judgments and recover the original unresolved calls."""
from check_postgresql_grammar_cli import require
from plpgsql_composite_context import same

PL = "src/test/regress/sql/plpgsql.sql"
# The expected outcome is for the installed body, never the initial declaration.
SITES = {
    ("contrib/hstore/sql/hstore.sql", 387): ("hstore", None),
    ("contrib/postgres_fdw/sql/postgres_fdw.sql", 1462): ("append", None),
    ("contrib/seg/sql/security.sql", 11): ("seg", "42710"),
    ("src/test/regress/sql/object_address.sql", 36): ("fallthrough", "2F005"),
    (PL, 2686): ("record", "42804"), (PL, 2696): ("record", "42804"),
    (PL, 4350): ("domain", None), (PL, 4357): ("domain", "23514"),
    (PL, 4372): ("array", None), (PL, 4380): ("array", "23514"),
    (PL, 4752): ("target", "42601"),
}
INLINE = {"domain", "array", "record", "hstore"}


def local(proof, fact):
    """Compute the first rejected assignment from the original ordered operands."""
    name = proof["missingType"]
    require(name == fact["requiresType"] and proof["stage"] == fact["stage"] == "inline-entry", fact)
    state = value = failed = None
    if "selectWidths" in fact:
        kind, rule = "record", "record-into"
        widths = fact["selectWidths"]
        require(same(widths, proof["selectWidths"]) and proof["error"] == "42804"
                and widths and all(type(w) is int and 0 < w <= 1664 for w in widths), fact)
        binding = dict(schema="public", name=name, attributeOids=[23, 23], typmods=[-1, -1],
                       strictMultiAssignment=True)
        failed = next((i for i, width in enumerate(widths, 1) if width != 2), None)
        state = "42804" if failed else None
    elif "checkedValues" in fact:
        array = fact["array"]
        kind, rule = ("array" if array else "domain"), "positive-check"
        base, arg, cell = (1007, "int[]", "[1]") if array else (23, "int", "")
        predicate = (f"CREATE FUNCTION is_positive(val {arg}) RETURNS boolean AS $$ BEGIN RETURN "
                     f"val{cell} > 0; END $$ LANGUAGE plpgsql IMMUTABLE")
        values = fact["checkedValues"]
        failed = next((i for i, v in enumerate(values, 1) if v == 0), None)
        require(type(array) is bool and values and all(type(v) is int and 0 <= v < 2**31 for v in values)
                and same([proof["checks"], proof["baseOid"], proof["failedWrite"]], [values, base, failed])
                and proof["error"] == "23514", (proof, fact))
        binding = dict(schema="public", layers=[name], baseOid=base, typmod=-1, notNull=False,
                       checks=[predicate], default=None)
        state = "23514" if failed else None
    else:
        kind, rule = "hstore", "hstore-read"
        require(name == "hstore" and proof["key"] == fact["key"] and proof["value"] == fact["value"], fact)
        value = fact["value"]
        binding = dict(name=name, schema="public", extension=name, version="1.8", handler="hstore_subscript_handler")
    resolved = dict(stage="inline-entry", type=name, rule=rule, sqlstate=state, value=value, failedWrite=failed)
    return kind, state, dict(kind="inline-local", initialSqlstate="42704", compiled=True,
                             environment=dict(tables=[], plpgsqlLocalBinding=binding), resolvedLocal=resolved)


def target(proof, fact, actual):
    name = proof["missingType"]
    signature = dict(oid=100000, inputs=[100000], result=2278, returnsSet=False, composite=True)
    require(proof["stage"] == "signature" and proof["rule"] == "diagnostic" and proof["routine"]
            and proof["registration"] == dict(status="invalid", sqlstate="42704")
            and same(proof["signatureExample"], signature) and fact["stage"] == "compilation"
            and fact["requiresComposite"] == name and fact["sqlstate"] == "42601" and actual["target"], fact)
    composite = dict(name=name, schema="public", exposeUnqualified=True, columns=[dict(name="i", type="integer")])
    control = dict(domainControl=dict(baseTypeOid=23, compiled=True))
    if "shadowedKeyword" in actual:
        require(actual["target"] in {"current", "diagnostics"}, actual)
        control = dict(shadowedKeyword=actual["target"],
                       domainControl=dict(baseTypeOid=23, compiled=False, sqlstate="42601"))
    return "target", "42601", dict(stage="compilation", target=actual["target"], item="ROW_COUNT",
        environment=dict(tables=[], plpgsqlCompositeTypes=[composite]), sqlstate="42601",
        validator="postgresql.42601", deferredRegistration="valid", firstCompilation="postgresql.42601",
        **control)


def schema(proof, fact, actual, direct):
    k = proof["kind"]
    base = dict(kind=k, schema=actual["schema"], routine=actual["routine"], initialSqlstate="3F000", validated=True)
    require(base["schema"] and base["routine"], base)
    if k == "trigger-transfer":
        require(proof["stage"] == "trigger-firing" and "conditionalSqlstate" not in proof, proof)
        firing = dict(stage="trigger-firing", scope="every-entry", sqlstate="2F005",
                      control=proof["control"], frameUnchanged=True)
        return "fallthrough", "2F005", dict(base, kind="trigger-end", sqlstate="2F005", firing=firing)
    require(proof["stage"] == fact["stage"] == "on-entry", base)
    if k == "extension-conflict":
        name = proof["extension"]
        require(name == fact["installed"] and proof["error"] == fact["sqlstate"] == "42710"
                and direct is None, (proof, fact))
        return "seg", "42710", dict(base, sqlstate="42710", extension=name, version=proof["version"],
            reachedCommands=1, environment=dict(tables=[], plpgsqlEntry=dict(installedExtension=name)))
    require(direct["conditions"] and direct["obligations"], direct)
    if k == "trigger-end":
        require(proof["error"] == fact["sqlstate"] == direct["conditionalSqlstate"] == "2F005"
                and direct["kind"] == "trigger-transfer" and direct["stage"] == "trigger-firing", direct)
        firing = dict(stage="trigger-firing", scope="every-entry", sqlstate="2F005",
                      control=direct["control"], frameUnchanged=True)
        return "fallthrough", "2F005", dict(base, sqlstate="2F005", firing=firing)
    field = proof["field"]
    require(k == "trigger-append" and field == fact["field"] and proof["suffix"] == fact["append"]
            and direct["kind"] == "trigger-fields" and direct["stage"] == "trigger-descriptor"
            and direct["assignments"] == [dict(field=field, reads=[field], type="text")], (proof, direct))
    table = dict(schema="public", name="probe", exposeUnqualified=True,
                 columns=[dict(name=field, type="text", nullable=True)])
    trigger = dict(schema="public", table="probe", operation="insert", timing="before", rowLevel=True)
    if actual["kind"] == "trigger-field-binding":
        require(field in {"all", "begin", "by", "case", "declare", "else", "end", "execute", "for",
                          "foreach", "from", "if", "in", "into", "loop", "not", "null", "or",
                          "strict", "then", "to", "using", "when", "while"}, field)
        return "append", "42703", dict(base, kind="trigger-field-binding", sqlstate="42703", field=field,
            suffix=fact["append"], fieldDatum=False, environment=dict(tables=[table], triggerInvocation=trigger))
    return "append", None, dict(base, sqlstate=None, field=field, suffix=fact["append"], returns="NEW",
                               nullPreserved=True, environment=dict(tables=[table], triggerInvocation=trigger))


def outcome(body):
    actual, prior = body["installedBody"], body["invocationAssurance"]
    fact, proof = prior.get("independentBody"), prior["staticContract"]
    kind = proof["kind"]
    reasons = {"input-binding": "routine_signature", "local-entry": "plpgsql_local_type",
               "trigger-transfer": "routine_plpgsql_fallthrough",
               "trigger-end": "routine_plpgsql_fallthrough", "trigger-append": "plpgsql_field_assignment",
               "extension-conflict": "plpgsql_install_inventory"}
    require(prior["status"] == "unsupported" and prior["evidence"] == "none"
            and prior["diagnostic"]["code"] == reasons[kind] and prior["diagnostic"]["message"]
            and prior["profile"] == body["profile"] and "creationAssurance" not in prior
            and (("independentBody" not in prior and "independentBody" not in body and "invocation" not in proof)
                 if kind == "trigger-transfer" else
                 (same(body["independentBody"], fact) and fact["conditions"] and fact["scope"]
                  and proof["invocation"] == "unresolved"))
            and proof["conditions"] and proof["obligations"]
            and not {"signatureEntry", "compositeReturn", "argumentEntry", "outputRoutine",
                     "compileFailure", "staticContract"}.intersection(body)
            and ("directContract" in body) == (kind in {"trigger-end", "trigger-append"})
            and prior.get("stage") == (None if kind == "local-entry" else "plpgsql-body")
            and body["stage"] == "plpgsql-body" and body["externalConditions"], body)
    if kind == "local-entry":
        result = local(proof, fact)
    elif kind == "input-binding":
        result = target(proof, fact, actual)
    else:
        result = schema(proof, fact, actual, body.get("directContract"))
    require(same(result[2], actual), ("installed environment or outcome", result, actual))
    return result[:2]


def installed_caller(body, *, compact=False, direct=False):
    """Check both judgments before projecting the prior typed or direct contract."""
    if "installedBody" not in body:
        return body
    kind, state = outcome(body)
    old = dict(body["invocationAssurance"])
    tier = old["assurance"]
    good, bad, evidence = {"declarative": ("valid", "invalid", "declarative-derivation"),
                           "executable": ("checked", "rejected", "checker-acceptance")}[tier]
    require((tier == "declarative" if compact else body["assurance"] == tier)
            and body["status"] == (bad if state else good)
            and body["evidence"] == ("none" if state else evidence)
            and ((body.get("diagnostic") or {}).get("code") == "postgresql." + state
                 if state else "diagnostic" not in body), body)
    if compact or (direct and old["staticContract"]["kind"] != "trigger-transfer"):
        del old["staticContract"]
        if direct and "directContract" in body:
            old["staticContract"] = body["directContract"]
    if compact:
        del old["assurance"]
    if "creationAssurance" in body:
        creation = body["creationAssurance"]
        code = "postgresql.42704" if kind == "target" else "postgresql.3F000"
        require(kind not in INLINE and creation["status"] == bad and creation["stage"] == "plpgsql-creation"
                and "outputRoutine" not in creation and (compact or creation["diagnostic"]["code"] == code), creation)
        old["creationAssurance"] = creation
    return dict(sorted(old.items()))


def installed_entries(rows, *, required=False):
    """Join paired compiler observations and independently checked installations by occurrence."""
    entries, seen = [], set()
    for row in rows:
        pair = row["initialBodyContract"]
        if not any("installedBody" in body for body in pair.values()):
            continue
        key = row["source"], row["line"]
        kind, state = SITES[key]
        native = row["nativeDefinition"]
        code = "42704" if kind in INLINE or kind == "target" else "3F000"
        require(key not in seen and "initialBodyReplay" not in row and same(pair["source"], pair["canonical"])
                and native["stage"] == ("compileInline" if kind in INLINE else "create")
                and native["sourceSqlstate"] == native["canonicalSqlstate"] == code, key)
        for body in pair.values():
            installed_caller(body, compact=True)
            require(outcome(body) == (kind, state) and ("creationAssurance" in body) == (kind not in INLINE), key)
        entries.append(dict(source=key[0], line=key[1], sqlSha256=row["sqlSha256"],
                            canonicalSha256=native["canonicalSha256"], initialSqlstate=code, kind=kind,
                            installedBody=pair["source"]["installedBody"]))
        seen.add(key)
    require(seen == SITES.keys() or (not required and not seen), ("incomplete body installations", seen))
    return entries
