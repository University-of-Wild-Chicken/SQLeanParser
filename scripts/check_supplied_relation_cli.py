#!/usr/bin/env python3
"""Check supplied relations, join aliases and ordered set projections on PostgreSQL 16.15."""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import NamedTuple

from audit_application_contracts import observe, same_type
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance


CONTEXTS = "48ebe94765fdd2a08b946f0d0e110979a99e4748c6d95cdd5194d5b58058d5c4"
NATIVE = "74027362289c5b5392b87a557b8e5c893287e1b2125aef3b71bb59b9c570ea1f"
RELATION = "sqlean-pg16-supplied-relation-v0.1"
BASIC = "sqlean-basic-select-v0.37"
SCOPE = "sqlean-pg16-supplied-scopes-v0.1"
SERIES = "sqlean-pg16-set-returning-select-v0.1"
EXPANDED = "sqlean-expanded-v0"
TABLES = {
    "jobs": {"id": "int", "qty": "smallint", "cost": "bigint"},
    "lots": {"id": "int", "units": "int"},
    "rates": {"pct": "int", "seed": "int"},
    "shadow": {"shadow": "int", "price": "int"},
}
SCHEMA = dict(tables=[
    dict(name=name, columns=[dict(name=col, type=t, nullable=True) for col, t in cols.items()])
    for name, cols in TABLES.items()
])


class Case(NamedTuple):
    sql: str
    profile: str = RELATION
    status: str = "valid"
    state: str = "00000"
    reason: str | None = None


def invalid(sql, state, reason=None, profile=RELATION):
    return Case(sql, profile, "invalid", state, reason or "postgresql." + state)


def deferred(sql, state, reason, profile=BASIC):
    return Case(sql, profile, "unsupported", state, reason)


def lateral():
    for join in ("RIGHT", "FULL"):
        head = f"SELECT * FROM jobs j {join} JOIN "
        # Range functions are implicitly lateral. The first illegal
        # reference precedes both function resolution and later arguments.
        for fun in ("LATERAL generate_series(1,j.id) g", "generate_series(j.id,10) g",
                    "generate_series(1,4,j.id) WITH ORDINALITY AS g(n,r)",
                    "LATERAL generate_series(j.id,missing.id) g"):
            yield invalid(head + fun + " ON TRUE", "42P10")
        yield deferred(head + "LATERAL generate_series(missing.id,j.id) g ON TRUE",
                       "42P01", "lateral_function_scope")
        yield Case(head + "LATERAL generate_series(0,1) g ON TRUE", BASIC)
    yield Case("SELECT * FROM jobs j LEFT JOIN LATERAL generate_series(1,j.id) g ON TRUE", SCOPE)
    yield Case("SELECT * FROM jobs j INNER JOIN generate_series(j.id,10) g ON TRUE", SCOPE)


def aliases():
    cross = "(jobs j CROSS JOIN lots l)"
    merged = "(jobs j JOIN lots l USING(id))"
    for sql in [f"SELECT * FROM {cross} x", f"SELECT x.id FROM {cross} x(first_id)",
                f"SELECT * FROM {merged} j", f"SELECT x.* FROM {merged} x(link,units2)",
                "SELECT * FROM (jobs j FULL JOIN lots l USING(id)) x(link,quantity,amount,volume)",
                "SELECT * FROM (jobs j NATURAL LEFT JOIN lots l) x(link)",
                "SELECT * FROM jobs j JOIN (lots j CROSS JOIN lots k) x(old,vol) ON j.id=x.id",
                "SELECT * FROM jobs j, (lots j JOIN lots k USING(id)) x"]:
        yield Case(sql, BASIC)
    # USING reduces the joined width by one before applying the column list.
    yield invalid(f"SELECT * FROM {merged} x(link,q,c,u,v)", "42P10", profile=BASIC)
    yield invalid(f"SELECT * FROM {cross} x(link,q,c,u,v,z)", "42P10", profile=BASIC)
    yield invalid(f"SELECT x.id FROM {cross} x", "42702", "column_binding", BASIC)
    yield invalid(f"SELECT j.* FROM {cross} x", "42P01", "relation_reference", BASIC)
    yield invalid("SELECT * FROM jobs j JOIN (lots j CROSS JOIN lots k) x ON j.id=k.id",
                  "42P01", "relation_reference", BASIC)
    yield invalid("SELECT * FROM jobs j, (lots i CROSS JOIN lots k) j",
                  "42712", "duplicate_relation_alias", BASIC)
    yield deferred(f"SELECT q.qty FROM {merged} q(id,amount)", "42703", "whole_row_function")


def samples():
    def query(spec, left="rates r, LATERAL", alias="s(total)"):
        return f"SELECT * FROM {left} (SELECT count(*) AS n FROM jobs j TABLESAMPLE {spec}) {alias}"

    yield Case(query("SYSTEM(pct)"))
    yield Case(query("BERNOULLI(r.pct)", "(VALUES (0,10),(75,12)) r(pct,seed), LATERAL"))
    yield Case(query("SYSTEM(r.pct) REPEATABLE(r.seed)", "rates r CROSS JOIN LATERAL"))
    yield Case(query("BERNOULLI(pct) REPEATABLE(seed)"))
    yield Case(query("pg_catalog.bernoulli(pct)"))
    for spec, state in [("SYSTEM(id)", "42703"), ("SYSTEM(j.id)", "42P01"),
                        ("SYSTEM(pct) REPEATABLE(j.qty)", "42P01"),
                        ("unknown(pct)", "42704"), ("SYSTEM(pct,seed)", "2202H")]:
        yield deferred(query(spec), state, "lateral_source")
    yield deferred(query("SYSTEM(pct)", alias="s(x,y)"), "42P10", "lateral_source")
    yield deferred(query("SYSTEM(pct)", alias="r"), "42712", "lateral_source")
    yield deferred(query("SYSTEM(pct)", "rates r,"), "42703", "relation_source")


def rows():
    yield Case("SELECT row_to_json(jobs) AS data FROM jobs")
    yield Case("SELECT pg_catalog.row_to_json(j) AS data FROM jobs j(a,b,c)")
    yield Case("SELECT to_jsonb(j) FROM jobs j")
    yield Case("SELECT row_to_json(s) FROM shadow s")
    # Scalar columns hide a whole row with the same name.
    yield Case("SELECT to_json(j) AS data FROM jobs j(j,k,l)", BASIC)
    yield deferred("SELECT row_to_json(j) AS data FROM jobs j(j,k,l)", "42883", "function_signature")
    yield deferred("SELECT row_to_json(shadow) AS data FROM shadow", "42883", "function_signature")
    yield invalid("SELECT * FROM jobs j(j,b,c) WHERE j IN (ROW(1,2,3))",
                  "42883", "comparison_signature", BASIC)

    def membership(values):
        return f"SELECT * FROM jobs j(a,b,c) WHERE j IN ({values})"

    anon, named, text = "ROW(1,2,3)", "ROW(1,2,3)::jobs", "'(2,3,4)'"
    for values in [anon, named, f"{anon}, {named}", f"{named}, {text}", f"{text}, {named}"]:
        yield Case(membership(values))
    # A singleton unknown literal, or an unknown mixed with anonymous
    # ROW values, invokes unsupported anonymous composite input. Multiple
    # unknown literals alone can instead resolve to the named table type.
    for values, state in [(text, "0A000"), (f"{anon}, {text}", "0A000"),
                          (f"{named}, {text}, {anon}", "0A000"), (f"{text}, {text}", "00000"),
                          ("ROW(1,2,3)::j", "42704"), (f"{named}, '(1,32768,3)'", "22003"),
                          (f"{named}, '(1,2)'", "22P02")]:
        yield deferred(membership(values), state, "whole_row_reference")


def series():
    head = "SELECT id, generate_series(1,4) AS g FROM jobs j ORDER BY "
    for sort in ("g", "2 DESC", "id", "j.qty", "cost", "abs(j.qty)", "qty LIMIT 4 OFFSET 1"):
        yield Case(head + sort, SERIES)
    yield Case("SELECT generate_series(1,4) AS qty FROM jobs j ORDER BY qty", SERIES)
    yield Case("SELECT generate_series(1,4) AS qty FROM jobs j ORDER BY j.qty", SERIES)
    yield Case("SELECT id, generate_series(1,qty) AS g FROM jobs j ORDER BY qty", SERIES)
    yield Case("SELECT generate_series(1,4) AS g, unnest(ARRAY[2,4]) AS x FROM jobs ORDER BY x", SERIES)
    for sort, state, code in [("3", "42P10", "order_position"), ("false", "42601", "order_constant"),
                              ("missing", "42703", "column_binding"), ("g + 1", "42703", "column_binding"),
                              ("missing.id", "42P01", "relation_reference")]:
        yield invalid(head + sort, state, code, SERIES)
    yield deferred("SELECT id AS k, generate_series(1,4) AS k FROM jobs j ORDER BY k",
                   "42702", "output_expression_identity", SERIES)


def cases():
    return [(f.__name__, case) for f in (lateral, aliases, samples, rows, series) for case in f()]


def setup(conn):
    conn.execute("SET search_path = public")
    for table, columns in TABLES.items():
        fields = ", ".join(f"{col} {typ}" for col, typ in columns.items())
        conn.execute(f"CREATE TABLE {table} ({fields})")


def verify(case, native, contract, checked):
    detail = (case, native, contract, checked)
    require(contract["status"] == case.status and contract["profile"] == case.profile and
            contract.get("diagnostic", {}).get("code") == case.reason, detail)
    if case.profile == RELATION:
        require(contract["externalConditions"] == checked["externalConditions"] and
                bool(contract["externalConditions"]), detail)
    if case.status != "valid":
        # The checked tier retains its own reason when it falls back to
        # expanded analysis. Its rejections do not establish a SQLSTATE.
        for doc in (contract, checked):
            require("outputColumns" not in doc and doc["evidence"] == "none", detail)
        profile = RELATION if case.profile == RELATION else EXPANDED
        reason = case.reason
        if case.profile == SERIES or reason in {"function_signature", "whole_row_reference", "comparison_signature"}:
            reason = "expanded.rejected"
        require((checked["profile"], checked["status"], checked["diagnostic"]["code"]) ==
                (profile, "rejected", reason), detail)
        return
    require(contract["typePrecision"] == "exact" and contract["evidence"] == "declarative-derivation"
            and checked["status"] == "checked" and checked["evidence"] == "checker-acceptance"
            and checked["profile"] == (EXPANDED if case.profile == BASIC else case.profile), detail)
    for doc in (contract, checked):
        cols = doc["outputColumns"]
        require(doc["catalogUnchanged"] and len(cols) == len(native["columns"]), detail)
        expanded = doc["profile"] == EXPANDED
        if expanded:
            require(doc["typePrecision"] == "family", detail)
        else:
            require(doc["outputCollations"] == [None] * len(cols), detail)
        for col, (name, typ) in zip(cols, native["columns"], strict=True):
            family = expanded and col["type"] == "int" and typ in {"integer", "bigint", "smallint"}
            require(col["name"] == name and (family or same_type(col["type"], typ)), detail)
    if checked["profile"] != EXPANDED:
        require(contract["outputColumns"] == checked["outputColumns"], detail)


def replay(binary, path, conn, inputs):
    originals = [case.sql for _, case in inputs]
    statements = typed(binary, path, originals)
    rendered = typed(binary, path, [s["canonical"] for s in statements])
    cache, syntax, native, results = {}, [], [], []
    for (_, case), item, back in zip(inputs, statements, rendered, strict=True):
        canonical = item["canonical"]
        require(back["ast"] == item["ast"] and back["canonical"] == canonical, ("typed round trip", case))
        syntax.append([item["ast"], canonical])
        observations, reports = [], []
        for sql, row in ((case.sql, item), (canonical, back)):
            observed = observe(conn, sql, cache)
            if case.state == "00000":
                require(observed["status"] == "described" and observed["parameters"] == [], (sql, observed))
            else:
                require(observed == dict(status="prepare_error", sqlstate=case.state), (sql, observed, case.state))
            observations.append(observed)
            pair = [assurance(binary, sql, tier, path) for tier in ("contract", "checked")]
            require(row["static"] == pair[0], ("script disagrees with contract", sql, row["static"], pair[0]))
            verify(case, observed, *pair)
            reports.append(pair)
        require(observations[0] == observations[1] and reports[0] == reports[1], ("changed canonical result", case))
        native.append(observations[0])
        results.append(reports[0])
    return syntax, native, results


def run(args, root):
    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    path = root / "schema.json"
    path.write_text(json.dumps(SCHEMA))
    inputs = cases()
    contexts = sorted(fingerprint([SCHEMA, case.sql]) for _, case in inputs)
    size = len(contexts)
    require(size == len(set(contexts)) == 79 and fingerprint(contexts) == CONTEXTS, "changed relation inputs")
    with local_cluster(args.local_bin) as conn:
        setup(conn)
        syntax, native, results = replay(args.binary, path, conn, inputs)
    counts, states, decided, groups = Counter(), Counter(), Counter(), defaultdict(Counter)
    for (group, _), (doc, _), observed in zip(inputs, results, native, strict=True):
        status = doc["status"]
        counts[status] += 1
        groups[group][status] += 1
        state = observed.get("sqlstate", "00000")
        states[state] += 1
        if status != "unsupported":
            decided[state] += 1
    require(counts == dict(valid=38, invalid=20, unsupported=21), counts)
    require(fingerprint(native) == NATIVE, ("changed PostgreSQL observations", fingerprint(native)))
    require(digest(args.binary) == binary and digest(args.local_bin / "postgres") == pg, "executables changed")
    return dict(binarySha256=binary, postgresSha256=pg, serverVersion=160015, driverSha256=digest(Path(__file__)),
                contexts=size, contextsSha256=CONTEXTS, syntaxSha256=fingerprint(syntax), nativeSha256=NATIVE,
                reportsSha256=fingerprint(results), counts=counts, groups=groups, sqlstates=states,
                checked=Counter(doc["status"] for _, doc in results), decidedStates=decided,
                nativeChecks=2 * size, typedChecks=2 * size, assuranceChecks=4 * size)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--report-json", type=Path)
    args = cli.parse_args()
    with TemporaryDirectory() as folder:
        result = run(args, Path(folder))
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print("Supplied relations", result["contexts"], result["counts"], result["sqlstates"])
