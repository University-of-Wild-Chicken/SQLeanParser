"""Name resolution controls for PostgreSQL 16 array dimension calls."""
from collections import Counter
from pathlib import Path

from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct, observe

# Name, exact public signature, SQL arguments, stock result OID (None for
# no match), public result OID. An exact match can beat a polymorphic
# pg_catalog routine even when pg_catalog is implicitly first on the path.
SIGNATURES = (
    ("cardinality", "boolean[]", "ARRAY[true,false]", 23, 25),
    ("cardinality", "integer", "42", None, 25),
    ("array_ndims", "integer[]", "ARRAY[1,2]", 23, 25),
    ("array_dims", "integer[]", "ARRAY[1,2]", 25, 23),
    ("array_length", "integer[],integer", "ARRAY[1,2],1", 23, 25),
    ("array_lower", "integer[],integer", "ARRAY[1,2],1", 23, 25),
    ("array_upper", "integer[],integer", "ARRAY[1,2],1", 23, 25),
)


def batches():
    definitions, visible, stock = [], [], []
    for name, signature, args, builtin, override in SIGNATURES:
        result, body = ("text", "'overload'::text") if override == 25 else ("integer", "99")
        definitions.append(f"CREATE FUNCTION public.{name}({signature}) RETURNS {result} LANGUAGE SQL AS $$SELECT {body}$$")
        sql = f"SELECT {name}({args}) AS v"
        stock.append(("stock", sql, builtin))
        visible.append(("visible", sql, override))
        visible.append(("quoted", f'SELECT "{name}"({args}) AS v', override))
        visible.append(("qualified", f"SELECT pg_catalog.{name}({args}) AS v", builtin))
        visible.append(("qualified", f'SELECT "pg_catalog"."{name}"({args}) AS v', builtin))
    for expr, oid in (("coalesce(array_ndims(ARRAY[1,2]),NULL)", 25),
                      ("cardinality(ARRAY[true])::text", 25),
                      ("(SELECT array_ndims(ARRAY[1]))", 25),
                      ("pg_catalog.abs(array_ndims(ARRAY[1]))", None),
                      ("pg_catalog.cardinality(ARRAY[array_ndims(ARRAY[1,2])])", 23)):
        visible.append(("nested", f"SELECT {expr} AS v", oid))
    for expr in ("'cardinality(42)'", "'array_ndims(ARRAY[1])'::text", "pg_catalog.lower('ARRAY_DIMS(')"):
        visible.append(("literal", f"SELECT {expr} AS v", 25))
    yield "visible", "public", definitions, visible
    yield "hidden", "alt", definitions, stock
    yield "unrelated", "public", [
        "CREATE FUNCTION public.other_cardinality(integer) RETURNS integer LANGUAGE SQL AS $$SELECT 99$$"
    ], stock


def verify(report, group, oid, checked, sql):
    if group in ("visible", "quoted", "nested"):
        require(report["status"] == "unsupported" and report["evidence"] == "none"
                and report["diagnostic"]["code"] == "function_signature" and "outputColumns" not in report,
                (sql, report))
    elif oid is None:
        require(report["status"] == ("rejected" if checked else "invalid")
                and report["diagnostic"]["code"] == "postgresql.42883", (sql, report))
    else:
        require(report["status"] == ("checked" if checked else "valid")
                and [(c["name"], c["type"]) for c in report["outputColumns"]] ==
                [("v", "text" if oid == 25 else "int32")], (sql, report))


def check(binary: Path, bins: Path, path: Path) -> dict:
    groups, native, reports = Counter(), [], []
    samples = list(batches())
    with local_cluster(bins) as db:
        for label, namespace, definitions, entries in samples:
            schema = dict(tables=[], routineRegistry=dict(searchPath=[namespace], definitions=definitions))
            queries = [sql for _, sql, _ in entries]
            rows = typed(binary, path, queries, schema)
            rendered = typed(binary, path, [a["canonical"] for a in rows], schema)
            with db.transaction(force_rollback=True):
                db.execute("CREATE SCHEMA alt")
                for definition in definitions:
                    db.execute(definition)
                db.execute(f"SET LOCAL search_path = {namespace}")
                for (group, sql, oid), a, b in zip(entries, rows, rendered, strict=True):
                    require(a["source"] == sql and a["ast"] == b["ast"] and a["canonical"] == b["canonical"], sql)
                    groups[label if group == "stock" else group] += 1
                    for text, row in ((sql, a), (a["canonical"], b)):
                        with db.transaction(force_rollback=True):
                            observed = observe(db, text)
                        expected = ("42883", [], []) if oid is None else ("00000", [], [("v", oid)])
                        require(observed == expected, (label, text, observed, expected))
                        native.append(observed)
                        contract = direct(binary, path, text, "contract")
                        checked = direct(binary, path, text, "checked")
                        require(row["static"] == contract, (label, text, row["static"], contract))
                        verify(contract, group, oid, False, text)
                        verify(checked, group, oid, True, text)
                        reports.append((contract, checked))
    require(groups == dict(visible=7, quoted=7, qualified=14, nested=5, literal=3, hidden=7, unrelated=7), groups)
    return dict(helperSha256=digest(Path(__file__)), groups=groups, contexts=sum(groups.values()),
                sourcesSha256=fingerprint(samples), nativeSha256=fingerprint(native), reportsSha256=fingerprint(reports),
                typedChecks=len(reports), assuranceChecks=2 * len(reports))
