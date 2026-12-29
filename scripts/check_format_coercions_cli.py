#!/usr/bin/env python3
"""Check six fixed formatting and prefix functions against PostgreSQL 16.15.

Pair ordinary calls with the identical argument vector under VARIADIC.
Distinguish conversion at parse time, SQL and PL/pgSQL routine creation,
and runtime format failures in a disposable cluster.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import audit_scalar_coercion_calls as screen
import check_array_dimensions_cli as arrays
import check_fixed_text_variadic_cli as fixed
import check_range_literal_bodies_cli as bodies
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_fixed_text_variadic_cli import Call, OK, result_code
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

PRIOR = "e54e0d547ddacb2c1a89864e056c653f26d353299b0aa44c16827cd34dced8e7"
CATALOG = "b7766a265693bda2b8c03b96919633431752ab81262fe5c329a53f303f7d8b7b"
TARGETS = dict(encode="text", decode="bytea", starts_with="bool", to_date="date", to_char="text",
               to_number="numeric")


def calls():
    for name, first, mask in (
        ("encode", "'abc'::bytea", "'base64'"),
        ("decode", "'YWJj'::text", "'base64'"),
        ("starts_with", "'abcd'::text", "'a'"),
        ("to_date", "'2001'::text", "'YYYY'"),
        ("to_number", "'42'::text", "'99'"),
        ("to_char", "1", "'FM9'"),
    ):
        target = TARGETS[name]
        yield Call("exact", name, target, (first, mask + "::text"))
        source = first.removesuffix("::text")
        implicit = source + "::varchar" if first.endswith("::text") else first
        yield Call("implicit", name, target, (implicit, mask + "::varchar"))
        yield Call("unknown", name, target, (source.removesuffix("::bytea"), mask))
        yield Call("null", name, target, (first, "NULL"))
        yield Call("no-match", name, target, (first, "true"), "42883")
        yield Call("arity", name, target, (first,), "42883")
        yield Call("bad-cast", name, target, (first, "'bad'::integer::text"), "22P02")
        state = "42725" if name == "to_char" else OK
        yield Call("null-pair", name, target, ("NULL", "NULL"), state)
    yield Call("unknown", "to_number", "numeric", ("'42'", "'99'::varchar"))
    yield Call("unknown", "to_date", "date", ("'2001'", "'YYYY'::text"))
    yield Call("unknown", "encode", "text", (r"'\x4142'", "'hex'::text"))
    yield Call("bad-byte", "encode", "text", (r"'\x123'", "'hex'"), "22023")
    yield Call("bad-byte", "encode", "text", (r"'\xZZ'", "'hex'"), "22023")
    # A failed signature match precedes contextual conversion of bytea.
    yield Call("no-match", "encode", "text", (r"'\x123'", "1"), "42883")
    yield Call("no-match", "encode", "text", ("'abc'::text", "'hex'"), "42883")
    yield Call("no-match", "decode", "bytea", ("'61'::bytea", "'hex'"), "42883")
    yield Call("implicit", "starts_with", "bool", ("'abc'::name", "'a'::char"))
    yield Call("no-match", "starts_with", "bool", ("'abc'::bytea", "'a'::bytea"), "42883")
    for operand, fmt in (
        ("2::bigint", "FM9"), ("2::numeric", "FM9"), ("2::real", "FM9"), ("2::float8", "FM9"),
        ("timestamp '2000-01-02 15:30'", "YYYY-MM-DD"), ("timestamptz '2000-01-02 15:30+00'", "YYYY-MM-DD"),
        ("interval '2 hours'", "HH24:MI"),
    ):
        yield Call("exact", "to_char", "text", (operand, f"'{fmt}'::text"))
    yield Call("implicit", "to_char", "text", ("2::smallint", "'FM9'"))
    yield Call("implicit", "to_char", "text", ("date '2000-01-02'", "'YYYY-MM-DD'"))
    yield Call("implicit", "to_char", "text", ("time '15:30'", "'HH24:MI'"))
    yield Call("null", "to_char", "text", ("NULL::numeric", "'99'"))
    yield Call("ambiguous", "to_char", "text", ("'42'", "'99'::text"), "42725")
    yield Call("ambiguous", "to_char", "text", ("NULL", "'99'::varchar"), "42725")
    yield Call("no-match", "to_char", "text", ("'42'::text", "'99'"), "42883")
    yield Call("no-match", "to_char", "text", ("NULL", "true"), "42883")
    yield Call("bad-cast", "to_char", "text", ("'2000-02-30'::date", "'YYYY'"), "22008")
    yield Call("runtime", "encode", "text", ("'abc'::bytea", "'bad-format'"), runtime="22023")
    yield Call("runtime", "decode", "bytea", ("'0'", "'hex'"), runtime="22023")
    yield Call("runtime", "decode", "bytea", ("'!'", "'base64'"), runtime="22023")
    yield Call("runtime", "to_number", "numeric", ("'no'", "'99'"), runtime="22P02")
    yield Call("runtime", "to_date", "date", ("'2001-02-29'", "'YYYY-MM-DD'"), runtime="22008")
    yield Call("runtime", "to_char", "text", ("1", "'9.9.9'"), runtime="42601")


def cases():
    for call in calls():
        for form, marker in (("ordinary", ""), ("variadic", "VARIADIC ")):
            args = ",".join((*call.args[:-1], marker + call.args[-1]))
            for kind, sql in arrays.programs(call.target, f"pg_catalog.{call.name}({args})"):
                yield form, call, kind, sql


SOURCES = "c85ea1aa0ab8f150c91151ef3064dfa95cfb6ae410a583c14da34068d2497077"
RENDERED = "8c250ababa018581953d6d5a05520e515e1e3aac41f38e67f001573b2b1f9fd7"
SYNTAX = "f7745c59c031575bce8db2e8f2253f586e08bba8f987313763056d74a9cdf42f"


def oracle(bins, items, rendered):
    with local_cluster(bins) as db:
        require(db.execute("SHOW check_function_bodies").fetchone() == ("on",), "body validation disabled")
        declarations = db.execute("""
            SELECT proname, oid, provariadic, proargtypes::text, prorettype, pronargdefaults, prokind
              FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace AND proname=ANY(%s)
             ORDER BY proname COLLATE "C", oid
        """, (list(TARGETS),)).fetchall()
        names = {r[1]: r[0] for r in declarations}
        require(len(names) == 13 and set(names.values()) == set(TARGETS) and fingerprint(declarations) == CATALOG
                and all(r[2] == r[5] == 0 and r[6] == "f" for r in declarations), declarations)
        oids = {t: db.execute("SELECT %s::regtype::oid", (t,)).fetchone()[0] for t in sorted(set(TARGETS.values()))}
        observations, ordinary = [], {}
        bindings, chosen = [], {}
        for (form, call, kind, sql), alt in zip(items, rendered, strict=True):
            oid = oids[call.target]
            obs = fixed.native(db, call, kind, sql, oid)
            require(fixed.native(db, call, kind, alt, oid) == obs, (sql, alt, obs))
            if kind == "select" and obs[0] == OK:
                for source in (sql, alt):
                    selected = fixed.resolved_function(db, source)
                    require(names.get(selected) == call.name and chosen.setdefault(call, selected) == selected,
                            ("overload mismatch", source, selected))
                    bindings.append((source, selected))
            if form == "ordinary":
                ordinary[call, kind] = obs
            else:
                require(ordinary.pop((call, kind)) == obs, ("native VARIADIC difference", sql, obs))
            observations.append(obs)
        require(not ordinary and set(chosen.values()) == set(names), "incomplete overload coverage")
        return declarations, oids, bindings, observations


NATIVE = "b4c54cc8145a1006271cdd45932078d5de261aee4a9c6deee3831fced6034c01"
BINDINGS = "54cdf8c3abc7a43ca41827bf9c4c642d2d82f1236d55f7d036bdbb1e1192dc6a"


def history(form, call, kind):
    """Partition earlier decisions by the rule that now supplies the evidence."""
    if call.family == "bad-cast":
        return "retained"
    if form == "variadic":
        gap = (call.state != OK or call.name == "to_date" or call.family == "implicit"
               or (call.name == "encode" and call.family in ("unknown", "null-pair"))
               or call.args[-1].endswith("::varchar"))
        return "pg_scalar_operands" if gap else "retained"
    if call.name == "to_date" and call.state != OK:
        return "diagnostic"
    conditional = (call.name in ("decode", "starts_with", "to_number")
                   and (call.args[-1] == "true" or call.args[-1].endswith("::varchar")))
    if conditional or call.state == "42725":
        return "catalog" if kind == "select" else "function_signature"
    if call.state == "42883" or (call.name == "starts_with" and call.family == "implicit"):
        return "function_signature"
    return "retained"


def prior_checked(mode, form, call):
    prior = history(form, call, "select")
    if prior in ("function_signature", "pg_scalar_operands", "diagnostic"):
        return "expanded.rejected"
    if call.state == OK:
        return "checked"
    if prior == "catalog" or (form == "variadic" and call.name != "to_date"):
        return "postgresql." + call.state
    if mode == "fresh" and (call.name in ("encode", "to_char") or form == "variadic"):
        return "postgresql." + call.state
    return "expanded.rejected"


def preserved(items, docs):
    # Keep prior routines' registrations even when their bodies gain a decision.
    projection = []
    for (form, call, kind, sql), doc in zip(items, docs, strict=True):
        old = history(form, call, kind)
        if old == "retained":
            projection.append((sql, doc))
        elif old == "catalog":
            projection.append((sql, result_code(doc), doc.get("outputColumns"), doc.get("outputCollations")))
        elif kind.startswith("plpgsql"):
            projection.append((sql, {k: v for k, v in doc.items() if k != "bodyAssurance"}))
        elif kind == "do":
            projection.append((sql, doc["inlineCompilation"]))
    return fingerprint(projection)


def column(call):
    nullable = call.name != "to_date" or "NULL" in call.args
    return dict(name="v", type=call.target, nullable=nullable)


def category(form, call, kind):
    label = history(form, call, kind)
    if label in ("pg_scalar_operands", "function_signature"):
        label += "/body" if kind.startswith("plpgsql") else "/statement"
    return label


# Each entry pins the complete prior static reports and the portion
# that must remain identical after resolving these calls.
BEFORE = {
    ("fresh", "source"): (
        "ae58404186310a7fc04a2f52bc876f2d44e4428ff98270866996ff3e52cf1349",
        "98db24afddfa39ceed5f674ec4c25219ee193c6740a6f3f6f0911325f31822b3",
    ),
    ("fresh", "canonical"): (
        "ba08f187ae500c979490649ce7962d67915b19e74f91161c6d1be6cc77ac47e0",
        "7867b3a3cbeace2868cba1ba0abca202f7d90bfc7b1882d664f9ccff18079aac",
    ),
    ("explicit", "source"): (
        "315cdb4f4c465527115ac71f696bf417f53ffae942bae1c4c4a1a12adf4dfe83",
        "aad73f800782629bc9fbb543f91639e2e81b206b7cb2ec1368b070c866abc78f",
    ),
    ("explicit", "canonical"): (
        "1ea4487de3bd49e78f006d8944b828d76142f56b5f17002f0f56fb49e0bfdff4",
        "68020eac87e598caefaf7a2724f6dfdf428f6aa265f0750c8515975fa7a3ca38",
    ),
}
CHECKED_BEFORE = {
    "fresh": "8defa517a5f595c2b55762963a9fb5287cdfa9e0b18107ae009ddb575af97fe3",
    "explicit": "17953513b90494b6e452c5030ad43de70d4144420225e4daa16a7684b1e10d9b",
}


def verify_prior(binary, path, schema, mode, spelling, items, forms):
    rows = typed(binary, path, forms, schema)
    docs = [r["static"] for r in rows]
    require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX, "prior syntax changed")
    require((fingerprint(docs), preserved(items, docs)) == BEFORE[mode, spelling],
            (mode, spelling, "prior format reports changed"))
    checked = []
    for (form, call, kind, sql), row, doc in zip(items, rows, docs, strict=True):
        old = history(form, call, kind)
        decision = doc["bodyAssurance"] if kind.startswith("plpgsql") else doc
        if old in ("function_signature", "pg_scalar_operands"):
            require(decision["status"] == "unsupported" and result_code(decision) == old, (sql, decision))
        elif old == "diagnostic":
            require(decision["status"] == "invalid" and result_code(decision) == "function_signature",
                    (sql, decision))
        else:
            bodies.decision(decision, call.state, sql)
            if old == "catalog":
                require(doc.get("externalConditions"), (sql, doc))
        if kind == "select":
            executable = assurance(binary, row["source"], "checked", path if schema else None)
            require(result_code(executable) == prior_checked(mode, form, call), (mode, sql, executable))
            checked.append(executable)
    require(fingerprint(checked) == CHECKED_BEFORE[mode], (mode, spelling, "prior checked format reports changed"))


def projection(binary, path, call, row, state):
    sql, doc = row["source"], row["static"]
    bodies.decision(doc, state, sql)
    checked = assurance(binary, sql, "checked", path)
    require(checked["assurance"] == "executable" and not doc.get("externalConditions")
            and not checked.get("externalConditions"), (sql, doc, checked))
    if state != OK:
        require(checked["status"] == "rejected" and checked["evidence"] == "none"
                and result_code(checked) == "postgresql." + state, (sql, checked))
        return checked
    col = column(call)
    require(doc["outputColumns"] == [col] and doc["typePrecision"] == "exact" and doc["catalogUnchanged"]
            and doc["outputCollations"] == ["default" if call.target == "text" else None], (sql, col, doc))
    # The expanded checker reports numeric types under the real family.
    if checked["profile"] == "sqlean-expanded-v0" and call.target == "numeric":
        col = dict(col, type="real")
    require(checked["status"] == "checked" and checked["evidence"] == "checker-acceptance"
            and checked["typePrecision"] == "family" and checked["outputColumns"] == [col], (sql, checked))
    return checked


def check_batch(binary, path, mode, spelling, items, rows, observations):
    docs = [r["static"] for r in rows]
    stages, changes, checked_changes = Counter(), Counter(), Counter()
    checked = []
    for (form, call, kind, _), row, doc, obs in zip(items, rows, docs, observations, strict=True):
        if kind == "select":
            executable = projection(binary, path, call, row, obs[0])
            checked_changes[f"{form}/{prior_checked(mode, form, call)}/{result_code(executable)}"] += 1
            checked.append(executable)
        else:
            fixed.check_body(call, kind, row, obs, mode)
        decision = doc["bodyAssurance"] if kind.startswith("plpgsql") else doc
        stages[f"{form}/{kind}/{call.state}"] += 1
        changes[category(form, call, kind) + "/" + decision["status"]] += 1
    before, retained = BEFORE[mode, spelling]
    require(preserved(items, docs) == retained, (mode, spelling, "prior decisions or registrations changed"))
    require(changes == {"retained/valid": 600, "retained/invalid": 128, "diagnostic/invalid": 16,
                        "catalog/valid": 4, "catalog/invalid": 6,
                        "pg_scalar_operands/statement/valid": 120, "pg_scalar_operands/statement/invalid": 138,
                        "pg_scalar_operands/body/valid": 40, "pg_scalar_operands/body/invalid": 46,
                        "function_signature/statement/valid": 26, "function_signature/statement/invalid": 108,
                        "function_signature/body/valid": 10, "function_signature/body/invalid": 38},
            (mode, spelling, changes))
    require(len(checked) == 160, (mode, spelling, len(checked)))
    return dict(stages=stages, transitions=changes, executableTransitions=checked_changes,
                priorReportsSha256=before, reportsSha256=fingerprint(docs), retainedSha256=retained,
                executableChecks=len(checked), priorExecutableSha256=CHECKED_BEFORE[mode],
                executableSha256=fingerprint(checked))


def run(args, path):
    binary, bins, prior = args.binary.resolve(), args.local_bin.resolve(), args.prior_binary
    start = digest(binary)
    if prior:
        require(digest(prior) == PRIOR, "wrong prior executable")
    items = list(cases())
    sources = [sql for _, _, _, sql in items]
    overlap = set(sources).intersection(x[-1] for x in screen.cases())
    require(fingerprint(items) == SOURCES and len(set(sources)) == len(items) and len(overlap) == 96,
            "format programs changed")
    profiles = {}
    for mode, schema in (("fresh", None), ("explicit", dict(tables=[]))):
        rows = typed(binary, path, sources, schema)
        rendered = [r["canonical"] for r in rows]
        require(fingerprint(rendered) == RENDERED and len(set(rendered)) == len(items), "rendered programs changed")
        if mode == "fresh":
            declarations, oids, bindings, observations = oracle(bins, items, rendered)
            require(fingerprint(bindings) == BINDINGS, "native overload selection changed")
            require(fingerprint((declarations, oids, bindings, observations)) == NATIVE, "native observations changed")
        alternate = typed(binary, path, rendered, schema)
        for sql, a, b in zip(sources, rows, alternate, strict=True):
            require(a["source"] == sql and b["source"] == a["canonical"].removesuffix(";")
                    and a["ast"] == b["ast"] and a["canonical"] == b["canonical"], sql)
        spellings = {}
        for spelling, forms, batch in (("source", sources, rows), ("canonical", rendered, alternate)):
            require(fingerprint([(r["ast"], r["canonical"]) for r in batch]) == SYNTAX, (mode, spelling))
            if prior:
                verify_prior(prior, path, schema, mode, spelling, items, forms)
            spellings[spelling] = check_batch(binary, path if schema else None, mode, spelling,
                                              items, batch, observations)
        profiles[mode] = spellings
    require(start == digest(binary) and (not prior or digest(prior) == PRIOR), "parser changed during replay")
    invocations = sum(kind != "select" and obs[1] is not None
                      for (_, _, kind, _), obs in zip(items, observations, strict=True))
    execution = Counter(obs[1] for (_, _, kind, _), obs in zip(items, observations, strict=True)
                        if kind == "select" and obs[0] == OK)
    require(invocations == 720 and execution == {OK: 88, "22023": 6, "22P02": 2, "22008": 2, "42601": 2},
            (invocations, execution))
    return dict(binarySha256=start, priorBinarySha256=PRIOR, driverSha256=digest(Path(__file__)),
                helpers={Path(m.__file__).name: digest(Path(m.__file__)) for m in (arrays, bodies, fixed, screen)},
                serverVersion=160015, postgresSha256=digest(bins / "postgres"), programs=len(items),
                sourcesSha256=SOURCES, canonicalSha256=RENDERED, syntaxSha256=SYNTAX, nativeSha256=NATIVE,
                signaturesSha256=CATALOG, resolvedOidsSha256=BINDINGS, declarations=len(declarations),
                names=len(TARGETS), nativeTypeOids=oids, pairsByFunction=Counter(c.name for c in calls()),
                sharedScreenPrograms=len(overlap), callsPerSpelling=invocations, executionStates=execution,
                profiles=profiles)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    opts = parser.parse_args()
    with TemporaryDirectory() as temp:
        report = run(opts, Path(temp) / "schema.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["programs"], "format programs,", report["callsPerSpelling"], "calls per spelling,",
          report["profiles"]["fresh"]["source"]["transitions"])
