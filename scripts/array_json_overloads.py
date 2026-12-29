"""PostgreSQL 16.15 routine resolution for array and JSON transformations."""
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

# Every public competitor returns integer (OID 23). Its concrete argument
# types beat a polymorphic candidate or the coercion of varchar[] to text[]
# even with pg_catalog implicitly first on the search path.
SIGNATURES = (
    ("array_cat", "integer[],integer[]", "ARRAY[1],ARRAY[2]", 1007),
    ("array_replace", "integer[],integer,integer", "ARRAY[1],1,2", 1007),
    ("to_json", "integer[]", "ARRAY[1]", 114),
    ("to_jsonb", "integer[]", "ARRAY[1]", 3802),
    ("jsonb_insert", "jsonb,varchar[],jsonb", "'{}'::jsonb,ARRAY['x'::varchar],'1'::jsonb", 3802),
    ("jsonb_set_lax", "jsonb,varchar[],jsonb", "'{}'::jsonb,ARRAY['x'::varchar],NULL::jsonb", 3802),
)
STOCK_TYPES = {25: "text", 114: "json", 1007: "integer[]", 3802: "jsonb"}


def batches():
    definitions, visible, stock, bodies = [], [], [], []
    for name, signature, args, builtin in SIGNATURES:
        definitions.append(f"CREATE FUNCTION public.{name}({signature}) RETURNS integer LANGUAGE SQL AS $$SELECT 99$$")
        call = f"{name}({args})"
        stock.append(("stock", f"SELECT {call} AS v", builtin))
        for group, value, oid in (
            ("visible", call, 23),
            ("quoted", f'"{name}"({args})', 23),
            ("nested", f"pg_catalog.abs({call})", 23),
            ("subquery", f"(SELECT {call})", 23),
            ("qualified", f"pg_catalog.{call}", builtin),
            ("qualified", f'"pg_catalog"."{name}"({args})', builtin),
            ("nestedQualified", f"pg_catalog.to_jsonb(pg_catalog.{call})", 3802),
            ("literal", f"$${call}$$::text", 25),
        ):
            visible.append((group, f"SELECT {value} AS v", oid))
        # Adding one makes the selected type observable even in PERFORM
        # and in procedures that otherwise discard their result.
        for kind, sql in programs("integer", f"{call} + 1"):
            if kind != "select":
                bodies.append((kind, sql, None))
    yield "visible", "public", definitions, visible + bodies
    yield "hidden", "alt", definitions, stock
    yield "unrelated", "public", [
        "CREATE FUNCTION public.other_array_cat(integer[],integer[]) RETURNS integer LANGUAGE SQL AS $$SELECT 99$$"
    ], stock


PRIOR_BINARY = "3c687bba3005a627e3476e05c0b2b8924c17d0db5ffaad38248db2faa5755f29"
TYPE_NAMES = {21: "smallint", 23: "integer", 25: "text", 114: "json", 1007: "integer[]",
              1009: "text[]", 1015: "varchar[]", 1043: "varchar", 3802: "jsonb"}


def applications(node):
    """Find only the unqualified application, including inside scalar subqueries."""
    if isinstance(node, list):
        for child in node:
            yield from applications(child)
    elif isinstance(node, dict):
        if node.get("constructor") == "call" and len(node["name"]) == 1:
            yield node, node["name"][0], False
        elif node.get("constructor") == "pgScalar":
            form = node["form"].get("quantifiedCall", {})
            if form.get("style") == "variadic" and len(form["names"]) == 1:
                yield node, form["names"][0], True
        for child in node.values():
            yield from applications(child)


def native_binding(db, sql, name, marked, arity):
    """Read the selected function OID before planning or inlining the expression."""
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW selected_overload AS " + sql)
        selected, = db.execute("""
            SELECT n.nspname, p.oid, p.proargtypes::oid[], p.prorettype, p.provariadic, current_schemas(true)
              FROM pg_rewrite r
              CROSS JOIN LATERAL regexp_matches(r.ev_action::text, ':funcid ([0-9]+)', 'g') AS f(id)
              JOIN pg_proc p ON p.oid=f.id[1]::oid JOIN pg_namespace n ON n.oid=p.pronamespace
             WHERE r.ev_class='pg_temp.selected_overload'::regclass AND r.rulename='_RETURN'
               AND p.proname=%s AND p.prokind='f'""", (name,)).fetchall()
    namespace, oid, inputs, result, variadic, path = selected
    # Temp namespaces can contain relations, never unqualified routine candidates.
    binding = dict(schema=namespace, name=name, kind="function", inputs=[TYPE_NAMES[t] for t in inputs],
                   result=TYPE_NAMES[result], searchPath=[s for s in path if not s.startswith("pg_temp_")],
                   stockOid=oid if namespace == "pg_catalog" else None, variadicNotation=marked)
    if variadic:
        binding["variadic"] = dict(element=TYPE_NAMES[variadic], expanded=0 if marked else arity - len(inputs) + 1)
    return binding


def verify_visible(kind, oid, binding, sql, contract, checked):
    require(contract["profile"] == "sqlean-pg16-visible-scalar-v0.1" and contract["externalConditions"]
            and contract["visibleRoutine"] == binding and contract["assurance"] == "declarative"
            and contract["status"] == "valid" and contract["evidence"] == "declarative-derivation"
            and contract["typePrecision"] == "exact" and "diagnostic" not in contract, (sql, binding, contract))
    expected = dict(contract, assurance="executable", evidence="checker-acceptance", status="checked",
                    typePrecision="family")
    if kind == "select":
        typ = {23: "int32", 3802: "jsonb"}[oid]
        require(contract["catalogUnchanged"] and contract["outputCollations"] == [None] and
                [(c["name"], c["type"]) for c in contract["outputColumns"]] == [("v", typ)], (sql, contract))
    else:
        stage = "plpgsql-inline" if kind == "do" else "plpgsql-body" if kind.startswith("plpgsql") else "sql-body"
        require(contract["stage"] == stage and contract["outputColumns"] == contract["outputCollations"] == [],
                (sql, contract))
        if kind.startswith("plpgsql"):
            creation = contract["creationAssurance"]
            require(creation["stage"] == "plpgsql-creation" and creation["status"] == "unsupported"
                    and creation["evidence"] == "none" and creation["assurance"] == "declarative"
                    and creation["diagnostic"]["code"] == "plpgsql.creation_catalog", creation)
            expected["creationAssurance"] = dict(creation, assurance="executable")
    require(checked == expected, (sql, checked, expected))


def typed_report(kind, group, row, contract):
    # The script reports inline compilation or routine installation
    # separately from the direct expression judgment.
    expected = contract
    if kind == "do":
        inline = row["static"]["inlineCompilation"]
        require(inline["stage"] == "plpgsql-inline-compilation" and inline["status"] == "valid"
                and inline["source"], (row["source"], inline))
        expected = dict(contract, inlineCompilation=inline)
    elif kind.startswith("plpgsql") and group != "visible":
        body = contract.copy()
        creation = body.pop("creationAssurance")
        require(creation["status"] == "unsupported" and creation["diagnostic"]["code"] == "plpgsql.creation_catalog"
                and body["stage"] == "plpgsql-body", (row["source"], contract))
        expected = dict(creation, bodyAssurance=body)
    require(row["static"] == expected, (row["source"], row["static"], expected))


def prior_guard(kind, static):
    diagnostic = dict(code="function_signature",
                      message="An array or JSON function has a competing signature on the supplied search path")
    prior = dict(status="unsupported", evidence="none", assurance="declarative",
                 profile="sqlean-basic-select-v0.37", diagnostic=diagnostic)
    script = dict(prior, inlineCompilation=static["inlineCompilation"]) if kind == "do" else prior
    return script, prior, dict(prior, assurance="executable")


class JsonReplay:
    """Retain the old evidence for every unaffected control and replay the former deferrals."""

    def __init__(self):
        self.live, self.prior, self.guards, self.syntax = [], [], [], []
        self.stages, self.resolved, self.forms = Counter(), Counter(), Counter()
        self.states, self.schemas = Counter(), Counter()
        self.bindings = []

    def record(self, db, cache, entry, kind, oid, competing, text, row, contract, checked):
        live = row["static"], contract, checked
        self.live.append(live)
        require(row["source"] == text.removesuffix(";"), (text, row["source"]))
        source = text == entry[-2]
        if source:
            self.syntax.append((row["ast"], row["canonical"]))
            self.stages[kind + "/" + contract["status"]] += 1
            code = "00000" if contract["status"] == "valid" else contract["diagnostic"]["code"].removeprefix("postgresql.")
            self.states[code] += 1
        old = live
        if competing:
            (node, name, marked), = applications(row["ast"])
            key = fingerprint(node)
            if kind == "select":
                binding = native_binding(db, text, name, marked, len(node["args"]))
                require(cache.setdefault(key, binding) == binding, (text, binding, cache[key]))
            else:
                # Each body embeds the same call AST as a previously analyzed SELECT
                # under this exact search path and set of installed declarations.
                binding = cache[key]
            verify_visible(kind, oid, binding, text, contract, checked)
            if source:
                form = "variadic" if "variadic" in binding else "fixed"
                notation = "marked" if marked else "expanded" if form == "variadic" else "ordinary"
                self.forms[form + "/" + notation] += 1
                self.schemas[binding["schema"]] += 1
                self.resolved[kind + "/valid"] += 1
                self.bindings.append(binding)
            old = prior_guard(kind, row["static"])
            self.guards.append((entry, text, old))
        self.prior.append(old)

    def summary(self, *, publication, sha, samples, native, syntax, guards, bindings, resolved, full_prior=None):
        path = Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37" / publication
        require(digest(path) == sha, ("published overload report changed", path))
        old = json.loads(path.read_bytes())["overloads"]
        # The earlier array suite published direct results only. Both suites
        # compare the full typed predecessor as well as the published shape.
        previous = [r[1:] for r in self.prior] if full_prior else self.prior
        latest = [r[1:] for r in self.live] if full_prior else self.live
        require(old["sourcesSha256"] == fingerprint(samples) and old["nativeSha256"] == fingerprint(native)
                and old["contexts"] == len(self.syntax) and old["reportsSha256"] == fingerprint(previous),
                ("overload history drift", old, fingerprint(previous)))
        require(fingerprint(self.prior) == (full_prior or old["reportsSha256"]), "typed predecessor changed")
        require(fingerprint(self.syntax) == syntax and fingerprint(self.guards) == guards
                and fingerprint(self.bindings) == bindings and sum(self.resolved.values()) == resolved,
                (fingerprint(self.syntax), fingerprint(self.guards), fingerprint(self.bindings), self.resolved))
        valid, invalid = self.states["00000"], self.states["42883"]
        require(valid + invalid == len(self.syntax), self.states)
        return dict(valid=valid, invalid=invalid, deferred=0, priorDeferred=resolved,
                    resolved=resolved, resolvedValid=resolved, resolvedInvalid=0, resolvedStages=self.resolved,
                    states=self.states, resolvedStates={"00000": resolved}, resolvedSchemas=self.schemas,
                    stages=self.stages, resolvedForms=self.forms, priorBinarySha256=PRIOR_BINARY,
                    publishedReportSha256=sha, priorReportsSha256=old["reportsSha256"],
                    priorTypedAndDirectSha256=fingerprint(self.prior), priorDeferredSha256=guards,
                    bindingsSha256=bindings, syntaxSha256=syntax, reportsSha256=fingerprint(latest),
                    typedChecks=len(self.live), assuranceChecks=2 * len(self.live))


def verify(report, oid, checked, sql):
    require(report["assurance"] == ("executable" if checked else "declarative"), (sql, report))
    require(report["status"] == ("checked" if checked else "valid")
            and report["evidence"] == ("checker-acceptance" if checked else "declarative-derivation")
            and [(c["name"], c["type"]) for c in report["outputColumns"]] == [("v", STOCK_TYPES[oid])],
            (sql, report))


def stock_body(db, kind, sql):
    # SQL checks the operator at creation. PL/pgSQL defers until
    # invocation, and DO runs its block in the statement itself.
    result = native_body(db, kind, sql)
    expected = ("00000", "42883") if kind.startswith("plpgsql") else ("42883", None)
    require(result == expected, (kind, sql, result))
    return result


def check(binary: Path, bins: Path, path: Path) -> dict:
    groups, bodies, native, replay = Counter(), Counter(), [], JsonReplay()
    samples = list(batches())
    require(fingerprint(samples) == "0d1221b77ee7850478ae03a359a59ee7de367cde526fa8a3c45518c0f4cfba50",
            "changed array and JSON overloads")
    with local_cluster(bins) as db:
        require(db.execute("SHOW check_function_bodies").fetchone() == ("on",), "body validation disabled")
        for label, namespace, definitions, entries in samples:
            schema = dict(tables=[], routineRegistry=dict(searchPath=[namespace], definitions=definitions))
            rows = typed(binary, path, [sql for _, sql, _ in entries], schema)
            rendered = typed(binary, path, [a["canonical"] for a in rows], schema)
            with db.transaction(force_rollback=True):
                db.execute("CREATE SCHEMA alt")
                db.execute(f"SET LOCAL search_path = {namespace}")
                # Use the same public.f() entry point before and after installing
                # the overloads so 42883 can only come from inside the body.
                stock = {text: stock_body(db, kind, text)
                         for (kind, sql, oid), a in zip(entries, rows, strict=True) if oid is None
                         for text in (sql, a["canonical"])}
                for definition in definitions:
                    db.execute(definition)
                cache = {}
                for entry, a, b in zip(entries, rows, rendered, strict=True):
                    group, sql, oid = entry
                    require(a["source"] == sql and a["ast"] == b["ast"] and a["canonical"] == b["canonical"], sql)
                    if oid is None:
                        bodies[group] += 1
                    else:
                        groups[label if group == "stock" else group] += 1
                    for text, row in ((sql, a), (a["canonical"], b)):
                        if oid is None:
                            observed = native_body(db, group, text)
                            require(observed == ("00000", None if group == "do" else "00000"),
                                    (group, text, observed))
                            native.append((stock[text], observed))
                        else:
                            observed = observe(db, text)
                            require(observed == ("00000", [], [("v", oid)]), (label, text, observed, oid))
                            native.append(observed)
                        contract = direct(binary, path, text, "contract")
                        checked = direct(binary, path, text, "checked")
                        kind = group if oid is None else "select"
                        competing = oid in (23, None)
                        if not competing:
                            verify(contract, oid, False, text)
                            verify(checked, oid, True, text)
                        typed_report(kind, "resolved", row, contract)
                        if group == "do":
                            # The typed script adds an independent compilation
                            # judgment for the decoded inline source.
                            body = (text.split("$$")[1] if text == sql else
                                    text.removeprefix("DO LANGUAGE plpgsql '").removesuffix("';").replace("''", "'"))
                            expected = dict(contract, inlineCompilation=dict(
                                status="valid", stage="plpgsql-inline-compilation", source=body))
                            require(row["static"] == expected, (label, text, row["static"], expected))
                        replay.record(db, cache, entry, kind, oid, competing, text, row, contract, checked)
    require(groups == dict(visible=6, quoted=6, nested=6, subquery=6, qualified=12,
                           nestedQualified=6, literal=6, hidden=6, unrelated=6), groups)
    require(bodies == {kind: 6 for kind in ("sql-string", "sql-return", "sql-procedure", "sql-atomic-procedure",
                                           "plpgsql-function", "plpgsql-procedure", "do")}, bodies)
    history = replay.summary(
        publication="2026-12-28-array-json/array-json-bodies.json",
        sha="c980c99e6c586c8ae3536d03fb5c408d62413c67ed0d19a11433adb545156fd8",
        full_prior="ee40d017e398ffd4e37f439c50b3ab0ece957b04c21125c387026a880b62340b",
        syntax="3df45e86026a1f56d485cc2d6f6094b566d5d03ff3d8282d9f794915807eb110",
        guards="d97aed7c16fe1db7ea1c99842c4e171419d92dc1f1659de873060ce82ef211ae",
        bindings="ae10ffb254b78b8e60f7bc7409af5d2a5a4a7b31e3d4a90d81b2da7ec476de2e",
        samples=samples, native=native, resolved=66)
    return dict(helperSha256=digest(Path(__file__)), groups=groups, bodyGroups=bodies,
                queryContexts=sum(groups.values()), bodyContexts=sum(bodies.values()),
                contexts=sum(groups.values()) + sum(bodies.values()), sourcesSha256=fingerprint(samples),
                nativeSha256=fingerprint(native), **history)
