#!/usr/bin/env python3
"""Check ordinary and explicit VARIADIC text calls against PostgreSQL 16.15.

The two forms have the same argument vector. Native preparation, returned
values, routine creation and first use are separate observations. Run only
pinned constant programs in an isolated PostgreSQL cluster.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import NamedTuple

import audit_fixed_scalar_calls as screen
import check_array_dimensions_cli as arrays
import check_range_literal_bodies_cli as bodies
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_guarded_utility_syntax_cli import describe
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

OK = "00000"
PRIOR = "9d5e3461028d3794171e59ad1da6e62289a3cf0b456451b40e7bd1859a9c5335"
CATALOG = "eaf20d3411df9c9f0933e7dcb5cb9ba379a1d81fe6f458002d330707f5e3d82a"
BINDINGS = "89b7d8065154d85de582a014491d444bd7ac74b240dad2cd2a887d756c89c23d"
NAMES = (
    "lower", "upper", "length", "octet_length", "bit_length", "ascii", "chr", "md5", "reverse",
    "btrim", "ltrim", "rtrim", "left", "right", "repeat", "substr", "replace", "strpos",
    "char_length", "character_length", "substring",
)


class Call(NamedTuple):
    family: str
    name: str
    target: str
    args: tuple[str, ...]
    state: str = OK
    runtime: str = OK


def primary(name):
    # Exact, implicit coercion, unknown literal, NULL and no match.
    if name == "chr":
        return ("65",), ("66::smallint",), ("'67'",), ("NULL::integer",), ("true",)
    if name in ("left", "right", "repeat", "substr", "substring"):
        first = ("'abc'::text", "1", "2") if name in ("substr", "substring") else ("'abc'::text", "2")
        return (first, ("'xyz'::varchar", "2::smallint"), ("'xyz'", "'2'"),
                ("'xyz'::text", "NULL::integer"), ("'xyz'::text", "true"))
    if name == "replace":
        return (("'abc'::text", "'a'::text", "'b'::text"), ("'abc'::varchar", "'b'::varchar", "'z'::char"),
                ("'abc'", "'a'", "'z'"), ("'abc'::text", "'a'", "NULL::text"), ("'a'::text", "'b'", "true"))
    if name == "strpos":
        return (("'abc'::text", "'b'::text"), ("'abc'::varchar", "'b'::char"),
                ("'abc'", "'a'"), ("'abc'::text", "NULL::text"), ("'abc'::text", "true"))
    value = "'ABC'" if name == "lower" else "' abc '" if name in ("btrim", "ltrim", "rtrim") else "'abc'"
    return (value + "::text",), ("'abc'::varchar",), ("'abc'",), ("NULL::text",), ("true",)


def calls():
    for name in NAMES:
        target = "integer" if name in ("length", "char_length", "character_length", "octet_length",
                                       "bit_length", "ascii", "strpos") else "text"
        groups = ("exact", "implicit", "unknown", "null", "no-match")
        for group, args in zip(groups, primary(name), strict=True):
            yield Call(group, name, target, args, "42883" if group == "no-match" else OK)
    for name in ("btrim", "ltrim", "rtrim"):
        yield Call("exact", name, "text", ("'xax'::text", "'x'::text"))
        yield Call("bytes", name, "bytea", ("'xax'::bytea", "'x'::bytea"))
    for name in ("length", "octet_length", "bit_length", "md5"):
        yield Call("bytes", name, "text" if name == "md5" else "integer", ("'abc'::bytea",))
    for name in ("length", "octet_length", "bit_length"):
        yield Call("bits", name, "integer", ("B'1010'",))
    for name in ("length", "char_length", "character_length", "octet_length"):
        yield Call("exact", name, "integer", ("' x '::char(4)",))
    for name in ("substr", "substring"):
        yield Call("bytes", name, "bytea", ("'abc'::bytea", "2", "1"))
        yield Call("bytes", name, "bytea", ("'abc'::bytea", "2"))
        yield Call("exact", name, "text", ("'abc'::text", "2"))
        yield Call("runtime", name, "text", ("'abc'::text", "1", "-1"), runtime="22011")
    for name in ("left", "right", "repeat", "substr"):
        yield Call("bad-number", name, "text", ("'a'::text", "'x'"), "22P02")
    yield Call("bad-number", "chr", "text", ("'2147483648'",), "22003")
    yield Call("bad-cast", "chr", "text", ("'bad'::integer",), "22P02")
    yield Call("bad-cast", "left", "text", ("'a'::text", "'bad'::integer"), "22P02")
    for value in ("0", "1114112"):
        yield Call("runtime", "chr", "text", (value,), runtime="54000")
    yield Call("exact", "length", "integer", ("'abc'::bytea", "'UTF8'::name"))
    yield Call("bits", "substring", "bit", ("B'1010'", "2", "2"))
    yield Call("bits", "substring", "bit", ("B'1010'", "2"))
    yield Call("regex", "substring", "text", ("'abc'::text", "'z'::text"))
    yield Call("regex", "substring", "text", ("'abc'::text", "'a'::text", "'#'::text"))
    yield Call("runtime", "substring", "text", ("'abc'::text", "'['::text"), runtime="2201B")
    yield Call("no-match", "left", "text", ("'abc'::text",), "42883")
    yield Call("no-match", "upper", "text", ("'abc'::text", "'abc'::text"), "42883")
    yield Call("no-match", "md5", "text", ("ARRAY['abc']",), "42883")
    # lower/upper also accept ranges. length has several non-text results.
    for name in ("lower", "upper"):
        for value in ("int4range(1,3)", "int4multirange(int4range(1,3))"):
            yield Call("range", name, "integer", (value,))
    for value in ("NULL::path", "NULL::lseg"):
        yield Call("geometry", "length", "double precision", (value,))
    yield Call("tsvector", "length", "integer", ("'abc'::tsvector",))


def cases():
    for call in calls():
        for form, marker in (("ordinary", ""), ("variadic", "VARIADIC ")):
            args = ",".join((*call.args[:-1], marker + call.args[-1]))
            expr = f"pg_catalog.{call.name}({args})"
            for kind, sql in arrays.programs(call.target, expr):
                yield form, call, kind, sql


def catalog(db):
    rows = db.execute("""
        SELECT proname, oid, provariadic, proargtypes::text, prorettype, pronargdefaults, prokind
          FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace AND proname=ANY(%s)
         ORDER BY proname COLLATE "C", oid
    """, (list(NAMES),)).fetchall()
    require(len(rows) == 56 and {r[0] for r in rows} == set(NAMES)
            and all(r[2] == r[5] == 0 and r[6] == "f" for r in rows)
            and fingerprint(rows) == CATALOG, ("stock declarations changed", rows))
    return rows


def native(db, call, kind, sql, oid):
    import psycopg
    state, runtime = call.state, call.runtime
    if kind == "select":
        fields = [("v", oid)] if state == OK else []
        result = describe(db, sql)
        require(result == (state, fields), (sql, result, state, fields))
        if state != OK:
            return state, None, None
        value = None
        try:
            with db.transaction(force_rollback=True):
                raw = db.execute(sql).pgresult.get_value(0, 0)
                value = raw.decode() if raw is not None else None
                execution = OK
        except psycopg.Error as exc:
            execution = exc.sqlstate
        require(execution == runtime, (sql, runtime, execution))
        return state, execution, value
    observed = bodies.native(db, kind, sql)
    evaluation = state if state != OK else runtime
    if kind == "do":
        expected = evaluation, None
    elif kind.startswith("plpgsql"):
        expected = OK, evaluation
    else:
        expected = state, runtime if state == OK else None
    require(observed == expected, (sql, observed, expected))
    return *observed, None


def resolved_function(db, sql):
    # Each SELECT has one output, a direct function call. Its FuncExpr
    # precedes its arguments in PostgreSQL 16.15's stored rewrite tree.
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW binding AS " + sql)
        ((oid,),) = db.execute("""
            SELECT substring(ev_action::text from ':funcid ([0-9]+)')::int
              FROM pg_catalog.pg_rewrite
             WHERE ev_class='pg_temp.binding'::regclass AND rulename='_RETURN'
        """).fetchall()
        return oid


def oracle(bins, items, rendered):
    with local_cluster(bins) as db:
        require(db.execute("SHOW check_function_bodies").fetchone() == ("on",), "body validation disabled")
        signatures = catalog(db)
        targets = sorted({c.target for c in calls()})
        oids = {t: db.execute("SELECT %s::regtype::oid", (t,)).fetchone()[0] for t in targets}
        observations, ordinary = [], {}
        names = {row[1]: row[0] for row in signatures}
        bindings, chosen = [], {}
        for (form, call, kind, sql), alt in zip(items, rendered, strict=True):
            oid = oids[call.target]
            obs = native(db, call, kind, sql, oid)
            require(native(db, call, kind, alt, oid) == obs, (sql, alt, obs))
            if kind == "select" and obs[0] == OK:
                for source in (sql, alt):
                    selected = resolved_function(db, source)
                    require(names.get(selected) == call.name and chosen.setdefault(call, selected) == selected,
                            ("overload mismatch", source, selected))
                    bindings.append((source, selected))
            if form == "ordinary":
                ordinary[call, kind] = obs
            else:
                require(ordinary.pop((call, kind)) == obs, ("native VARIADIC difference", sql, obs))
            observations.append(obs)
        require(not ordinary, "unpaired ordinary calls")
        require(set(chosen.values()) == set(names) and fingerprint(bindings) == BINDINGS,
                ("stock overload coverage changed", set(names) - set(chosen.values())))
        return signatures, oids, observations


# Previously the generated exact signatures treated every output as
# potentially nullable. Some implicit inputs also needed catalog evidence.
GENERATED = {"ascii", "chr", "repeat", "strpos", "reverse", "bit_length", "md5"}
SINGLE = {"ascii", "chr", "repeat", "reverse", "strpos"}


def history(form, c, kind):
    if form == "variadic":
        return "retained" if c.family == "bad-cast" else "pg_scalar_operands"
    if c.family == "no-match" and c.name not in GENERATED:
        return "diagnostic"
    catalog = ((c.family == "no-match" and c.name in SINGLE)
               or (c.family == "implicit" and c.name in SINGLE - {"strpos"})
               or (c.family in ("unknown", "bad-number") and c.name in ("chr", "repeat")))
    if catalog:
        return "catalog" if kind == "select" else "function_signature"
    if c.family == "no-match" or (c.family == "implicit" and c.name in GENERATED):
        return "function_signature"
    return "retained"


def prior_checked(mode, form, c):
    if form == "variadic":
        if mode == "fresh" and c.family == "bad-cast":
            return "postgresql.22P02"
        return "expanded.rejected"
    if c.state != OK:
        return "postgresql." + c.state if history(form, c, "select") == "catalog" else "expanded.rejected"
    if c.family == "geometry" or (mode == "explicit" and c.family in ("bits", "tsvector")):
        return "expanded.rejected"
    return "checked"


def nullable(c):
    # substring(text, text) can miss even when both operands are non-NULL.
    regex = c.name == "substring" and (c.family in ("unknown", "regex") or c.runtime == "2201B")
    return c.name in GENERATED or c.family in ("null", "geometry", "range") or regex


def result_code(doc):
    return doc.get("diagnostic", {}).get("code", doc["status"])


def preserved(items, docs):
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


SOURCES = "b2cddfe1c38aac136a3b6b973ae570dfa20a69ff47c0dbc18454ee7a632c7afc"
RENDERED = "3a3df873998e050b6fb4a8604169dc990fe009898b62dbf04407997b93674832"
SYNTAX = "da5a67f90d95379cfca22ef363172205110f8e4a0334d419593a4da1f14f44f4"
NATIVE = "62d71f8af4b00a84c8d9374459ba9ab69dd2a6e644bb39e2e46d3c43c8d49069"
# Complete prior reports and retained decisions, including registrations
# whose bodies previously needed further expression rules.
BEFORE = {
    ("fresh", "source"): (
        "d6b3336b023225a7ed295daae8b1af1d0a44d66ece88a7d31c6306db2b1d76c1",
        "d6d13295573e81940042179f714a8144399a058cadfca9b8ce7a928e45a7f40d",
    ),
    ("fresh", "canonical"): (
        "ca5927a6697a90b57dbe3b41ddc4e5e32ac9e0290f74156e4400a504fd87c35d",
        "77de16ba93f6cb5b5400eb94b952ecb5a2fcb2ca374d6e5a31e146b7c5f2ac0f",
    ),
    ("explicit", "source"): (
        "39593d2aec6671c1120e3355851f87b43b275389bcb798e0acb341700c9666f9",
        "542517df96e79f9664f725c7da7b14158a9abef14a7aad18b39496621f12c3cf",
    ),
    ("explicit", "canonical"): (
        "fb5b6fe45215b9c04767b6565b9a1434605bdcd3eba09de3c31e043953ac5c39",
        "176f5757a1280c9c99c416780e4d3b471b4f7a9ea5726954764afedc3b17b0a1",
    ),
}
CHECKED_BEFORE = {
    "fresh": "27cbc88ae92bfce4524e2ef1ba25a4ff309e8a8aac1918be848f7a9e08ef356f",
    "explicit": "3741e385522777a7aac1afc2765511ed9f18441224db5f53e740e0b3b61e6f45",
}


def verify_prior(binary, path, schema, mode, spelling, items, forms):
    rows = typed(binary, path, forms, schema)
    docs = [r["static"] for r in rows]
    require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX, "prior syntax changed")
    require((fingerprint(docs), preserved(items, docs)) == BEFORE[mode, spelling],
            (mode, spelling, "prior fixed text reports changed"))
    checked = []
    for (form, call, kind, sql), row, doc in zip(items, rows, docs, strict=True):
        change = history(form, call, kind)
        decision = doc["bodyAssurance"] if kind.startswith("plpgsql") else doc
        if change in ("function_signature", "pg_scalar_operands"):
            require(decision["status"] == "unsupported" and result_code(decision) == change, (sql, decision))
        elif change == "diagnostic":
            # The same code also appeared on genuinely unsupported inputs.
            require(decision["status"] == "invalid" and result_code(decision) == "function_signature",
                    (sql, decision))
        else:
            bodies.decision(decision, call.state, sql)
            if change == "catalog":
                require(doc.get("externalConditions"), (sql, doc))
        if kind == "select":
            executable = assurance(binary, row["source"], "checked", path if schema else None)
            require(result_code(executable) == prior_checked(mode, form, call), (mode, sql, executable))
            checked.append(executable)
    require(fingerprint(checked) == CHECKED_BEFORE[mode], (mode, spelling, "prior checked text results changed"))


def projection(binary, path, call, row, state):
    sql, doc = row["source"], row["static"]
    bodies.decision(doc, state, sql)
    if state == OK:
        t = "int32" if call.target == "integer" else call.target
        column = dict(name="v", type=t, nullable=nullable(call))
        require(doc["outputColumns"] == [column] and doc["typePrecision"] == "exact" and doc["catalogUnchanged"]
                and doc["outputCollations"] == ["default" if t == "text" else None], (sql, column, doc))
    checked = arrays.executable(binary, path, row, state)
    require(not doc.get("externalConditions") and not checked.get("externalConditions"), (sql, doc, checked))
    return checked


def check_body(call, kind, row, obs, mode):
    if call.runtime == OK:
        bodies.check(kind, row, obs[:2], mode)
        return
    # The corresponding SELECT prepared successfully, but the native
    # operation (negative length, invalid character or regex) failed at use.
    doc, sql = row["static"], row["source"]
    bodies.decision(doc, call.state, sql)
    if kind == "do":
        require(doc["inlineCompilation"]["status"] == "valid", sql)
    elif kind.startswith("plpgsql"):
        require(doc["stage"] == "plpgsql-creation" and doc["bodyAssurance"]["stage"] == "plpgsql-body", sql)
        bodies.decision(doc["bodyAssurance"], call.state, sql)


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
            check_body(call, kind, row, obs, mode)
        body = kind.startswith("plpgsql")
        decision = doc["bodyAssurance"] if body else doc
        stages[f"{form}/{kind}/{call.state}"] += 1
        change = history(form, call, kind)
        if change in ("pg_scalar_operands", "function_signature"):
            change += "/body" if body else "/statement"
        changes[change + "/" + decision["status"]] += 1
    before, retained = BEFORE[mode, spelling]
    require(preserved(items, docs) == retained, (mode, spelling, "prior decisions or registrations changed"))
    require(changes == {"retained/valid": 920, "retained/invalid": 56, "diagnostic/invalid": 128,
                        "catalog/valid": 6, "catalog/invalid": 7,
                        "pg_scalar_operands/statement/valid": 744, "pg_scalar_operands/statement/invalid": 174,
                        "pg_scalar_operands/body/valid": 248, "pg_scalar_operands/body/invalid": 58,
                        "function_signature/statement/valid": 48, "function_signature/statement/invalid": 53,
                        "function_signature/body/valid": 18, "function_signature/body/invalid": 20},
            (mode, spelling, changes))
    require(len(checked) == 310, (mode, spelling, len(checked)))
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
    require(fingerprint(items) == SOURCES and len(set(sources)) == len(items) and len(overlap) == 288,
            "fixed text programs changed")
    profiles = {}
    for mode, schema in (("fresh", None), ("explicit", dict(tables=[]))):
        rows = typed(binary, path, sources, schema)
        rendered = [r["canonical"] for r in rows]
        require(fingerprint(rendered) == RENDERED and len(set(rendered)) == len(items), "rendered programs changed")
        if mode == "fresh":
            declarations, oids, observations = oracle(bins, items, rendered)
            require(fingerprint((declarations, oids, observations)) == NATIVE, "native text observations changed")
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
    require(invocations == 1612 and execution == {OK: 238, "22011": 4, "54000": 4, "2201B": 2},
            (invocations, execution))
    return dict(binarySha256=start, priorBinarySha256=PRIOR, driverSha256=digest(Path(__file__)),
                helpers={Path(m.__file__).name: digest(Path(m.__file__)) for m in (arrays, bodies, screen)},
                serverVersion=160015, postgresSha256=digest(bins / "postgres"), pairs=len(items),
                sourcesSha256=SOURCES, canonicalSha256=RENDERED, syntaxSha256=SYNTAX, nativeSha256=NATIVE,
                signaturesSha256=CATALOG, resolvedOidsSha256=BINDINGS, declarations=len(declarations),
                names=len(NAMES), nativeTypeOids=oids,
                pairsByFunction=Counter(c.name for c in calls()), sharedScreenPrograms=len(overlap),
                callsPerSpelling=invocations, executionStates=execution, profiles=profiles)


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
    print(report["pairs"], "fixed text programs,", report["callsPerSpelling"], "calls per spelling,",
          report["profiles"]["fresh"]["source"]["transitions"])
