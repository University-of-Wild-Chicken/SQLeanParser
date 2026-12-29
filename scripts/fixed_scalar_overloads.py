"""Stock scalar versus application overloads, including explicit VARIADIC."""
from collections import Counter
import json
from pathlib import Path

from check_array_dimensions_cli import programs
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_range_literal_bodies_cli import native as native_body
from check_session_parameters_cli import direct, observe
from json_delete_overloads import typed_report

# Public definitions return boolean (OID 16). Exact argument types beat a
# coercion even with pg_catalog implicitly first. The identical abs(integer)
# signatures instead depend on the explicit position of pg_catalog.
FUNCTIONS = (
    ("abs", "integer", "1", 23),
    ("lower", "varchar", "'Ab'::varchar", 25),
    ("reverse", "varchar", "'Ab'::varchar", 25),
    ("length", "varchar", "'Ab'::varchar", 23),
    ("chr", "smallint", "65::smallint", 25),
    ("mod", "smallint,integer", "5::smallint,2", 23),
)
TYPES = {16: "boolean", 23: "integer", 25: "text"}
PRESERVED = "78330941708cf29114cf295c14447de3fac9a0bab3286ef21275a3dced4a78ba"
SOURCES = "5dd4c30950ad81c22faa59cd985e53c3b77fe2e526fde406815424ac95f2fd5d"
NATIVE = "58b6aabfcc01702f92ae52c1f547e9392b8f2d4d7b19e79647fc06608b4305eb"


def definitions(namespace):
    signatures = [(name, sig) for name, sig, _, _ in FUNCTIONS] + [("external_v", "integer")]
    return [f"CREATE FUNCTION {namespace}.{name}({sig}) RETURNS boolean LANGUAGE SQL AS $$SELECT true$$"
            for name, sig in signatures]


def batches():
    visible, hidden, public = [], [], []
    for name, _, args, stock in FUNCTIONS:
        prefix, comma, last = args.rpartition(",")
        for marker in ("", "VARIADIC "):
            suffix = f"({prefix}{comma}{marker}{last})"
            call = name + suffix
            for group, expr in (("visible", call), ("quoted", f'"{name}"{suffix}'), ("nested", f"NOT ({call})")):
                visible.append((group, "select", f"SELECT {expr} AS v", 16))
            # All six stock results are text or integer. NOT requires the
            # boolean overload, even in procedures that discard their output.
            for kind, sql in programs("boolean", f"NOT ({call})"):
                if kind != "select":
                    visible.append(("visible", kind, sql, 16))
            for kind, sql in programs(TYPES[stock], "pg_catalog." + call):
                visible.append(("qualified", kind, sql, stock))
            for kind, sql in programs(TYPES[stock], call):
                hidden.append(("hidden", kind, sql, stock))
            public.append(("implicit", "select", f"SELECT {call} AS v", stock if name == "abs" else 16))
            if marker:
                visible.append(("literal", "select", f"SELECT $${call}$$::text AS v", 25))
            else:
                # The supplied-scalar profile proves public.name ordinary
                # calls. Keep the existing query and routine derivations.
                for kind, sql in programs("boolean", "public." + call):
                    if kind not in ("sql-procedure", "sql-atomic-procedure"):
                        public.append(("registered", kind, sql, 16))
    public.append(("registered", "select", "SELECT external_v(42) AS v", 16))
    yield ["public", "pg_catalog"], definitions("public"), visible
    yield ["public"], definitions("alt"), hidden
    yield ["public"], definitions("public"), public

    # PG selects a matching procedure or window function before checking
    # whether the invocation syntax is legal. WINDOW is stored as a routine
    # declaration rather than a plain scalar definition.
    for group, ddl in (
        ("procedure", "CREATE PROCEDURE {}.lower(varchar) LANGUAGE SQL AS $$SELECT 1$$"),
        ("window", "CREATE FUNCTION {}.lower(varchar) RETURNS boolean LANGUAGE SQL AS $$SELECT true$$ WINDOW"),
    ):
        visible, hidden = [], []
        for marker in ("", "VARIADIC "):
            call = f"lower({marker}'Ab'::varchar)"
            visible.append((group, "select", f"SELECT {call} AS v", None))
            visible.append(("qualified", "select", f"SELECT pg_catalog.{call} AS v", 25))
            hidden.append(("hidden", "select", f"SELECT {call} AS v", 25))
        yield ["public"], [ddl.format("public")], visible
        yield ["public"], [ddl.format("alt")], hidden


def native_check(db, kind, text, oid):
    if kind == "select":
        with db.transaction(force_rollback=True):
            observed = observe(db, text)
        expected = ("42809", [], []) if oid is None else ("00000", [], [("v", oid)])
    else:
        observed = native_body(db, kind, text)
        expected = ("00000", None if kind == "do" else "00000")
    require(observed == expected, (kind, text, observed, expected))
    return observed


def without_functions(db, kind, text):
    result = native_body(db, kind, text)
    # SQL checks NOT at creation, PL/pgSQL at first use and DO inline.
    expected = ("00000", "42804") if kind.startswith("plpgsql") else ("42804", None)
    require(result == expected, (kind, text, result))
    return result


COMPETING = {"visible", "quoted", "nested", "implicit", "procedure", "window"}
VISIBLE = "sqlean-pg16-visible-scalar-v0.1"
SQL_TYPES = {16: "boolean", 17: "bytea", 20: "bigint", 21: "smallint", 23: "integer", 25: "text",
             700: "real", 701: "double precision", 1043: "varchar", 1082: "date", 1083: "time",
             1114: "timestamp", 1186: "interval", 1700: "numeric", 2278: None}
KINDS = {"f": "function", "p": "procedure", "w": "window"}


def visible_routines(db):
    """Every competitor in the pinned DDL exactly matches its call's input OIDs.

    A same-signature pg_catalog entry may hide it. Ask PostgreSQL about
    visibility separately from observing the enclosing expression's type.
    """
    rows = db.execute("""
        SELECT app.proname, app.proargtypes::oid[], current_schemas(true),
               pg_function_is_visible(app.oid), app.prokind, app.prorettype,
               stock.oid, pg_function_is_visible(stock.oid), stock.prokind, stock.prorettype
          FROM pg_proc app LEFT JOIN pg_proc stock
            ON stock.pronamespace = 'pg_catalog'::regnamespace
           AND stock.proname = app.proname AND stock.proargtypes = app.proargtypes
         WHERE app.pronamespace = 'public'::regnamespace
    """).fetchall()
    routines = {}
    for name, inputs, path, public, kind, result, oid, stock, stock_kind, stock_result in rows:
        require(name not in routines and (public != stock) and (public or stock), (name, rows))
        routines[name] = dict(schema="public" if public else "pg_catalog", name=name,
                              kind=KINDS[kind if public else stock_kind], searchPath=path,
                              inputs=[SQL_TYPES[t] for t in inputs], stockOid=None if public else oid,
                              result=SQL_TYPES[result if public else stock_result])
    return routines


def visible_calls(node, routines):
    """Only unqualified call nodes compete. Ignore literals and wrapper functions."""
    if isinstance(node, list):
        for child in node:
            yield from visible_calls(child, routines)
    elif isinstance(node, dict):
        name, marked = [], False
        if node.get("constructor") == "call":
            name = node["name"]
        elif node.get("constructor") == "pgScalar":
            form = node["form"].get("quantifiedCall", {})
            if form.get("style") == "variadic":
                name, marked = form["names"], True
        if len(name) == 1 and name[0] in routines:
            routine = routines[name[0]]
            require(len(routine["inputs"]) == len(node["args"]), (node, routine))
            yield dict(routine, variadicNotation=marked)
        for child in node.values():
            yield from visible_calls(child, routines)


def state(result):
    # Legacy fixtures use None for wrong-kind calls.
    return "42809" if result is None else result if isinstance(result, str) else "00000"


def verify_visible(report, kind, result, checked, sql, expected):
    require(report["profile"] == VISIBLE and report["externalConditions"]
            and report["assurance"] == ("executable" if checked else "declarative")
            and report["visibleRoutine"] == expected, (sql, expected, report))
    if state(result) != "00000":
        require(report["status"] == ("rejected" if checked else "invalid") and report["evidence"] == "none"
                and report["diagnostic"]["code"] == "postgresql." + state(result)
                and "outputColumns" not in report, (sql, report))
        return
    require(report["status"] == ("checked" if checked else "valid")
            and report["evidence"] == ("checker-acceptance" if checked else "declarative-derivation")
            and report["typePrecision"] == ("family" if checked else "exact")
            and "diagnostic" not in report, (sql, report))
    if kind == "select":
        typ = {16: "bool", 23: "int32"}.get(result, SQL_TYPES[result])
        require([(c["name"], c["type"]) for c in report["outputColumns"]] == [("v", typ)]
                and report["catalogUnchanged"], (sql, typ, report))
        require(report["outputCollations"] == ["default" if result in (25, 1043) else None], (sql, report))
    else:
        stage = "plpgsql-inline" if kind == "do" else "plpgsql-body" if kind.startswith("plpgsql") else "sql-body"
        require(report["stage"] == stage and report["outputColumns"] == report["outputCollations"] == [],
                (sql, report))
        if kind.startswith("plpgsql"):
            creation = report["creationAssurance"]
            require(creation["status"] == "unsupported" and creation["evidence"] == "none"
                    and creation["stage"] == "plpgsql-creation" and creation["assurance"] == report["assurance"]
                    and creation["diagnostic"]["code"] == "plpgsql.creation_catalog", (sql, report))


def prior_guard(kind, static):
    """Before visible lookup the guard stopped before any body or creation judgment."""
    diagnostic = dict(code="function_signature",
                      message="A scalar function has a competing signature on the supplied search path")
    contract = dict(assurance="declarative", profile="sqlean-basic-select-v0.37", status="unsupported",
                    evidence="none", diagnostic=diagnostic)
    script = dict(contract, inlineCompilation=static["inlineCompilation"]) if kind == "do" else contract
    return script, contract, dict(contract, assurance="executable")


# Measured on a single binary for all three unchanged populations. Earlier
# published runs used different revisions of the noncompeting checked tier.
PRIOR_BINARY = "f26687d9a81bd01000b76584b121e8e59709329dbf29c49732740b9f64b420f5"


class Replay:
    """Count query or body decisions once, and verify both spellings at each assurance tier."""

    def __init__(self):
        self.stages, self.states = Counter(), Counter()
        self.resolved, self.resolved_stages = Counter(), Counter()
        self.reports, self.registered, self.syntax = [], [], []
        self.prior, self.guarded, self.bindings = [], [], []

    def check(self, binary, path, entry, a, b, routines, verify_other, script=typed_report):
        group, kind, sql, result = entry
        require(a["source"] == sql and b["source"] == a["canonical"].removesuffix(";")
                and a["ast"] == b["ast"] and a["canonical"] == b["canonical"], sql)
        self.syntax.append((a["ast"], a["canonical"]))
        code = state(result)
        self.states[code] += 1
        stage = kind + ("/valid" if code == "00000" else "/invalid")
        self.stages[stage] += 1
        if group in COMPETING:
            expected, = visible_calls(a["ast"], routines)
            self.resolved[code] += 1
            self.resolved_stages[stage] += 1
            self.bindings.append(expected)
        for text, row in ((sql, a), (a["canonical"], b)):
            contract = direct(binary, path, text, "contract")
            checked = direct(binary, path, text, "checked")
            live = (row["static"], contract, checked)
            if group in COMPETING:
                verify_visible(contract, kind, result, False, text, expected)
                verify_visible(checked, kind, result, True, text, expected)
                require(contract["externalConditions"] == checked["externalConditions"]
                        and contract.get("outputColumns") == checked.get("outputColumns"), (text, contract, checked))
                # Supplied PL/pgSQL now has a body judgment separate from creation.
                typed_report(kind, "resolved", row, contract)
                old = prior_guard(kind, row["static"])
                self.guarded.append((group, kind, text, result, old))
            else:
                verify_other(contract, group, kind, result, False, text)
                verify_other(checked, group, kind, result, True, text)
                script(kind, group, row, contract)
                old = live
                if group == "registered":
                    self.registered.append((text, *live))
            self.reports.append(live)
            self.prior.append(old)

    def summary(self, *, syntax, reports, guards, decisions, bindings, publication, sha, sources, native):
        archived = Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37" / publication
        require(digest(archived) == sha, ("published scalar overload report changed", archived))
        doc = json.loads(archived.read_bytes())
        suite = doc.get("overloads", doc)
        published = Counter(suite["groups"])
        published.update(suite.get("bodyGroups", {}))
        count = sum(published[g] for g in COMPETING)
        require(suite["contexts"] == len(self.syntax) and suite["sourcesSha256"] == sources
                and suite["nativeSha256"] == native and count == sum(decisions.values()), suite)
        # Replay the entire predecessor including every unchanged report,
        # then separately pin the identities and spellings of the old gaps.
        require(fingerprint(self.syntax) == syntax, "scalar overload syntax changed")
        require(fingerprint(self.prior) == reports, ("prior report drift", fingerprint(self.prior)))
        require(fingerprint(self.guarded) == guards, ("prior deferral drift", fingerprint(self.guarded)))
        require(self.resolved == decisions, (self.resolved, decisions))
        require(fingerprint(self.bindings) == bindings, ("PostgreSQL bindings changed", self.bindings))
        valid = self.states["00000"]
        return dict(stages=self.stages, valid=valid, invalid=sum(self.states.values()) - valid, deferred=0,
                    states=self.states, priorDeferred=count, publishedReportSha256=sha, bindingsSha256=bindings,
                    resolved=sum(self.resolved.values()), resolvedStates=self.resolved, resolvedStages=self.resolved_stages,
                    resolvedValid=self.resolved["00000"], resolvedInvalid=count - self.resolved["00000"],
                    syntaxSha256=syntax,
                    priorBinarySha256=PRIOR_BINARY, priorReportsSha256=reports, priorDeferredSha256=guards,
                    reportsSha256=fingerprint(self.reports), typedChecks=len(self.reports),
                    assuranceChecks=2 * len(self.reports))


def verify(report, group, kind, oid, checked, sql):
    require(report["assurance"] == ("executable" if checked else "declarative"), (sql, report))
    require(report["status"] == ("checked" if checked else "valid")
            and report["evidence"] == ("checker-acceptance" if checked else "declarative-derivation")
            and report["typePrecision"] == ("family" if checked else "exact"), (sql, report))
    if kind != "select":
        require(report["outputColumns"] == [], (sql, report))
        return
    if group == "registered":
        require(report["profile"] == "sqlean-pg16-supplied-scalar-calls-v0.1" and report["externalConditions"],
                (sql, report))
    integer = "int" if checked and report["profile"] == "sqlean-expanded-v0" else "int32"
    typ = {16: "bool", 23: integer, 25: "text"}[oid]
    require([(c["name"], c["type"]) for c in report["outputColumns"]] == [("v", typ)]
            and report["catalogUnchanged"], (sql, report))


def check(binary: Path, bins: Path, path: Path) -> dict:
    queries, bodies, kinds = Counter(), Counter(), Counter()
    native, replay = [], Replay()
    samples = list(batches())
    require(fingerprint(samples) == SOURCES, "changed scalar overload inputs")
    with local_cluster(bins) as db:
        require(db.execute("SHOW check_function_bodies").fetchone() == ("on",), "body validation disabled")
        for search, definitions_sql, entries in samples:
            schema = dict(tables=[], routineRegistry=dict(searchPath=search, definitions=definitions_sql))
            rows = typed(binary, path, [e[2] for e in entries], schema)
            rendered = typed(binary, path, [a["canonical"] for a in rows], schema)
            with db.transaction(force_rollback=True):
                db.execute("CREATE SCHEMA alt")
                db.execute("SET LOCAL search_path = " + ", ".join(search))
                for (group, kind, sql, _), row in zip(entries, rows, strict=True):
                    if group == "visible" and kind != "select":
                        for text in (sql, row["canonical"]):
                            native.append(without_functions(db, kind, text))
                for definition in definitions_sql:
                    db.execute(definition)
                routines = visible_routines(db)
                for entry, a, b in zip(entries, rows, rendered, strict=True):
                    group, kind, sql, oid = entry
                    if kind == "select":
                        queries[group] += 1
                    else:
                        bodies[group] += 1
                        kinds[kind] += 1
                    replay.check(binary, path, entry, a, b, routines, verify)
                    for text in (sql, a["canonical"]):
                        native.append(native_check(db, kind, text, oid))
    require(queries == dict(visible=12, quoted=12, nested=12, qualified=16, hidden=16,
                            implicit=12, literal=6, registered=7, procedure=2, window=2), queries)
    require(bodies == dict(visible=84, qualified=84, hidden=84, registered=30), bodies)
    require(fingerprint(native) == NATIVE, ("native scalar overload drift", fingerprint(native)))
    require(fingerprint(replay.registered) == PRESERVED, "registered derivations changed")
    history = replay.summary(
        syntax="a4d29e0ef24966ef8362b97c280fb92365e12a9c17013a7ae4cdc01875c5dd88",
        reports="0ea465edd32c5bb0f534bcc2d06336b28b0a44a9759b9453f8751461db6c1a97",
        guards="720a24ca3bb75c8ccd504c3d8bae145385bb7ab9833e1801826488fb0a710445",
        bindings="3fd357d3bb3144315fe84426c901b489bea77a4a19ae6fb634484c630c645f5e",
        decisions={"00000": 132, "42809": 4}, sources=SOURCES, native=NATIVE,
        publication="2026-12-28-scalar-variadic/fixed-scalar-calls.json",
        sha="180e77173a184f613e4dcb208ea384e2ddb4b67d9410912110629dea466aaa7d")
    return dict(helperSha256=digest(Path(__file__)), groups=queries, bodyGroups=bodies, bodyKinds=kinds,
                queryContexts=sum(queries.values()), bodyContexts=sum(bodies.values()),
                contexts=sum(queries.values()) + sum(bodies.values()), sourcesSha256=SOURCES,
                nativeSha256=NATIVE, registeredSha256=PRESERVED, **history)
