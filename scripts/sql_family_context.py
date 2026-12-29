"""Validate a conditional stock SQL body separately from the unbound call."""
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_containers_cli import operation


def context(family):
    decisions = family["broadDecisions"]
    calls = family["broadVectors"]
    accepted = decisions["accepted"]
    rejected = decisions["refutations"]
    keys = [tuple(c["types"]) for c in calls]
    require(len(set(keys)) == len(calls) == decisions["count"] and
            len(accepted) == decisions["validCount"] > 0 and
            len(accepted) + len(rejected) == len(calls) and
            accepted == [v for v in calls if v in accepted] and
            [r["call"] for r in rejected] == [v for v in calls if v not in accepted] and
            all(r["cause"] and len(r["sqlstate"]) == 5 and r["sqlstate"] != "00000" for r in rejected) and
            all(v in accepted for v in family["vectors"]), "unverified SQL family partition")
    return dict(schema="public", domain="broad", policy="partitioned" if rejected else "uniform",
                count=len(calls), admitted=len(accepted), refused=len(rejected))


def entry_invocation(body):
    """Audit the installation and the decision before recovering the unknown call."""
    entry = body["polymorphicEntry"]
    pending = dict(body["invocationAssurance"])
    proof = pending["staticContract"]
    schema = proof["specialization"]["schema"] or "public"
    rule = proof["rule"]
    assumed = entry["installation"] == "assumed"
    failure = rule == "missing-range"
    valid, invalid, evidence = {"declarative": ("valid", "invalid", "declarative-derivation"),
                                "executable": ("checked", "rejected", "checker-acceptance")}[body["assurance"]]
    site = "assumed" if assumed else "initial" if schema == "public" else "supplied-schema"
    base = dict(schema=schema, installation=site, rule=rule)
    require(body["stage"] == "sql-body" and body["profile"] == pending["profile"] and
            body["assurance"] == pending["assurance"] and body["externalConditions"] and
            pending["status"] == "unsupported" and pending["evidence"] == "none" and
            pending["diagnostic"]["code"] == "routine_polymorphic_invocation" and
            proof["kind"] == "polymorphic" and proof["specialization"]["callerSupplied"] is False and
            proof["obligations"] and proof["conditions"] and "creationAssurance" not in pending and
            (assumed or pending["stage"] == "sql-body") and "staticContract" not in body,
            ("lost original SQL invocation", base))
    if failure:
        require(entry == dict(base, relation=proof["derivation"]["relation"], sqlstate="42P01") and
                body["status"] == invalid and body["evidence"] == "none" and
                body["diagnostic"]["code"] == "postgresql.42P01" and "familyContext" not in body and
                "polymorphicFamily" not in pending, ("changed first use", entry))
    else:
        require(rule in ("greatest-max", "text-default", "projection", "guarded") and
                (schema != "public" or rule in ("greatest-max", "text-default")) and
                body["status"] == valid and body["evidence"] == evidence and "diagnostic" not in body and
                any("broadDecisions.accepted" in s for s in body["externalConditions"]) and
                entry == dict(base, broadVectors=entry["broadVectors"], broadDecisions=entry["broadDecisions"]),
                ("changed entry rule", base))
        family = dict(entry, vectors=[])
        expected = dict(context(family), schema=schema)
        if assumed:
            require("familyContext" not in body, ("inherited initial catalog", base))
        else:
            require(body["familyContext"] == expected, ("wrong entry domain", base))
        if site == "initial":
            old = pending["polymorphicFamily"]
            require(old["broadVectors"] == entry["broadVectors"] and
                    old["broadDecisions"] == entry["broadDecisions"] and context(old) == expected,
                    ("different initial invocation domain", base))
        else:
            require("polymorphicFamily" not in pending, ("unexpected public overload", base))
    if assumed:
        require("creationAssurance" not in body and "independentBody" not in pending and
                any("no registration inventory" in s for s in body["externalConditions"]),
                ("assumed installation", base))
        return pending
    # Earlier supplemental reports covered only one unnamed missing-table
    # argument and qualified functions with an older symbolic program.
    fact = pending.get("independentBody")
    if fact is None:
        require(failure or (site == "supplied-schema" and rule in ("greatest-max", "text-default")),
                ("lost symbolic evidence", base))
    else:
        require(fact["rule"] == ("unavailable-schema" if site == "supplied-schema" else rule) and
                (site != "supplied-schema" or fact["schema"] == schema), ("changed symbolic evidence", base))
    if "creationAssurance" in body:
        creation = body["creationAssurance"]
        require(creation["stage"] == "sql-creation" and
                ((creation["status"] == invalid and creation["diagnostic"]["code"] == "postgresql.3F000")
                 if site == "supplied-schema" else
                 (creation["status"] == valid and creation["outputRoutine"]["schema"] == schema)),
                ("changed SQL registration", base, creation))
        pending.pop("staticContract")
        pending["creationAssurance"] = creation
    return pending


def missing_relation(body, name):
    """Check first use before testing the remaining unsupported caller."""
    require(body["status"] == "invalid" and body["diagnostic"]["code"] == "postgresql.42P01" and
            body["polymorphicEntry"] == dict(schema="public", installation="assumed", rule="missing-range",
                                              relation=name, sqlstate="42P01"), body)
    return entry_invocation(body)


def invocation(body):
    """Recover the exact earlier caller result, auditing the extra body layer."""
    if "polymorphicEntry" in body:
        return entry_invocation(body)
    if "familyContext" not in body:
        return body
    pending = dict(body["invocationAssurance"])
    family = pending["polymorphicFamily"]
    evidence = {"valid": "declarative-derivation", "checked": "checker-acceptance"}
    fields = [k for k in ("polymorphicProjection", "polymorphicContainers", "polymorphicOperators",
                          "polymorphicFrames") if k in body]
    tokens = family["symbolicBody"]["tokens"]
    if fields == ["polymorphicContainers"]:
        tokens = [operation(t) for t in tokens]
    require(body["status"] in evidence and body["evidence"] == evidence[body["status"]] and
            body["stage"] == pending["stage"] == "sql-body" and body["profile"] == pending["profile"] and
            body["assurance"] == pending["assurance"] and "diagnostic" not in body and
            len(fields) == 1 and body[fields[0]].get("operations", [body[fields[0]].get("operation")]) == tokens and
            body["familyContext"] == context(family) and
            any("broadDecisions.accepted" in s for s in body["externalConditions"]) and
            pending["status"] == "unsupported" and pending["evidence"] == "none" and
            pending["diagnostic"]["code"] == "routine_polymorphic_invocation" and
            pending["staticContract"]["kind"] == "polymorphic" and
            pending["staticContract"]["specialization"]["callerSupplied"] is False,
            ("changed conditional SQL body", fields, body["familyContext"]))
    if "creationAssurance" in body:
        creation = body["creationAssurance"]
        require(creation["status"] == body["status"] and creation["stage"] == "sql-creation" and
                creation["outputRoutine"]["schema"] == "public", ("changed SQL creation", creation))
        pending.pop("staticContract")
        pending["creationAssurance"] = creation
    return pending


def unbound(row):
    """Read new conditional reports and historical unresolved-body reports."""
    if "invocationContract" not in row:
        require("familyContext" not in row, "missing SQL caller contract")
        return row
    caller = row["invocationContract"]
    pair = row["initialPolymorphicFamily"]
    require(row["contract"] == "valid" and not row.get("diagnostic") and
            caller == {"contract": "unsupported", "diagnostic": "routine_polymorphic_invocation"} and
            pair["source"] == pair["canonical"] and row["familyContext"] == context(pair["source"]),
            "changed SQL family or unbound call")
    return caller
