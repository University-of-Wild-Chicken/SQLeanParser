#!/usr/bin/env python3
"""Check ordered expression lookup, query descriptors and utility registrations on PostgreSQL 16.15."""
import re

from check_call_actions_cli import describe
from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import typed
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY, previous as prior_reports
from check_stock_call_inputs_cli import ids
from check_table_source_lookup_cli import project
from transition_replay import changed_inputs, replay


INDICES = ids("""
    8014 8037 8039 8166 8177 8178 8193 8254 8262 14744 14745 14770 14773 14783 15364
    15380 15778 15779 15897 15898 15899 15900 16379 16399 16402 16476 16488 16500 16501 16502
    16518 16612 16760 16761 16763 17784 17841 18002 18109 18115 18116 18117 18417 18418 18488
    19102 19232 19967 19968 19969 20197 20684 20863 21650 21651 22081 22118 22716 22769 22772
    22773 23405 23406 23425 23433 23434 23435 23438 23451 23638 23741 25105 25110 25116 25118
    25137 25170 25178 25179 25185 25187 28918 28927 28968 28969 32434 32446 32453 32624 32627
    32842 32918 32947 32948 32963 32964 33142 33331 34293 34294 34295 34296 34297 34298 34418
    34478 34720 34737 34742 35010 35276 35393 36132 36133 36138 36926 37093 37222 37238 37244
    37248 37253 37267 37270 37271 37274 37281 37283 37740 37796 37797 37798 37799
""")
ERRORS = {
    "42704": ids("""
    8014 8177 8178 14770 14783 15364 15380 15778 15779 15897 15898 15899 15900 16379 16500
    16501 16502 18002 19102 21650 23425 23433 23434 23435 23438 23451 25185 32453 32627 32842
    34293 34294 34295 34296 35010 37222 37796 37797 37798 37799
    """),
    "42P01": ids("""
    14773 25105 25187 32434
    """),
    "42883": ids("""
    16399 16402 16476 16488 16518 16612 17784 18109 18115 18116 18117 18417 18418 18488 19967
    19968 19969 20197 20684 20863 21651 22081 22716 22769 22772 22773 23405 23406 25178 25179
    28918 32624 32947 32948 32963 32964 33142 33331 34297 34298 34418 34478 34720 34737 35393
    36132 36133 36138 36926 37093 37238 37244 37248 37253 37267 37270 37271 37274 37281 37283
    """),
    "42P19": ids("""
    25137
    """),
    "42703": ids("""
    32918
    """),
}
PINS = (
    "dc457a12b4fcd0416f2da0924e2c0df4840d2b9b9064f56fa38984fdfeac92a1",
    "949fdea44a6e7109f75e1020c1745f401073fbddc4beb37a794ad1429342afaf",
    "82a6663e0170bb32e93fefe2141f24993706a58dfb260b90bb96f338c4d52ebe",
    "80f5c6b2fe6d2b3cdd32d21c9b4e08abfe84b45445ad8df99a63dcc949952453",
)
LIST_SYNTAX = (
    "1f4bda9c594c3c2e8274fff6e05d0f53c478e2e965e1fd00ad1227c45e4f6a13",
    "2f81aef7f4fd53f692fa4f6c76dd7e86018aa0f2cce18c55c80f0b92aab6a493",
)
CHECKED = "b01ce370249bd1a86878ba681d3480736d73542b3fa898f4ada9e1b594812817"



def changed():
    return changed_inputs(INDICES, ERRORS)


def previous(row):
    if "expressionResolution" not in row:
        return row
    extra = {k: row[k] for k in ("staticContract",) if k in row}
    return dict(assurance="declarative", diagnostic=row["expressionResolution"]["priorDiagnostic"],
                evidence="none", profile=row["profile"], **extra, status="unsupported")


def restore_expressions(indexed, count):
    """Check each promoted result before comparing the earlier, pinned reports."""
    data = list(indexed)
    selected = [(i, r) for i, r in data if i in INDICES]
    require(len(selected) == count, ("expression resolution overlap", count, len(selected)))
    invalid = {i: state for state, indices in ERRORS.items() for i in indices}
    for i, row in selected:
        status = invalid.get(i)
        require(row["externalConditions"] and row["expressionResolution"]["sqlstate"] == status and
                row["status"] == ("invalid" if status else "valid") and
                row.get("diagnostic", {}).get("code") == ("postgresql." + status if status else None),
                (i, row))
        if not status:
            require(row["outputColumns"] and len(row["outputColumns"]) == len(row["outputCollations"]), row)
    return [(i, previous(row) if i in INDICES else row) for i, row in data]


def both_tiers(binary, path, pairs, rows):
    if all(row["status"] == "unsupported" for row in rows):
        prior_reports(binary, path, pairs, rows, CHECKED)
    else:
        direct(binary, path, pairs, rows)


def register(conn, ast, text):
    """Observe stored view fields or describe the SQL PREPARE result. Never execute a prepared query."""
    import psycopg
    require(set(ast) in ({"view"}, {"prepared"}) and conn.info.host.startswith("/"), ast)
    with psycopg.connect(host=conn.info.host, port=conn.info.port, user=conn.info.user,
                          dbname="postgres", autocommit=True) as db, db.transaction(force_rollback=True):
        db.execute(text)
        if "view" in ast:
            obj, = db.execute("""
                SELECT c.oid, c.relname FROM pg_class c JOIN pg_namespace n ON c.relnamespace=n.oid
                WHERE n.nspname='public' AND c.relkind='v' AND c.relpersistence='p'
            """).fetchall()
            columns = [dict(name=n, sqlType=t, collation=c) for n, t, c in db.execute("""
                SELECT a.attname, format_type(a.atttypid, a.atttypmod), c.collname
                FROM pg_attribute a LEFT JOIN pg_collation c ON a.attcollation=c.oid
                WHERE a.attrelid=%s AND a.attnum>0 AND NOT a.attisdropped ORDER BY a.attnum
            """, (obj[0],))]
            return dict(name=obj[1], kind="view", columns=columns, parameters=[])
        (name, parameters), = db.execute("""
            SELECT name, parameter_types::text[] FROM pg_prepared_statements WHERE from_sql
        """).fetchall()
        desc = db.pgconn.describe_prepared(name.encode())
        require(desc.status == psycopg.pq.ExecStatus.COMMAND_OK, name)
        columns = []
        for i in range(desc.nfields):
            # Describe does not expose result collation. These registrations
            # have only uncollatable types and default-collated text outputs.
            typ, coll = db.execute("""
                SELECT format_type(t.oid,%s), c.collname FROM pg_type t
                LEFT JOIN pg_collation c ON t.typcollation=c.oid WHERE t.oid=%s
            """, (desc.fmod(i), desc.ftype(i))).fetchone()
            columns.append(dict(name=desc.fname(i).decode(), sqlType=typ, collation=coll))
        return dict(name=name, kind="prepared", columns=columns, parameters=parameters)


def observe(db, ast, text):
    import psycopg
    if set(ast) in ({"query"}, {"withStatement"}):
        with db.transaction(force_rollback=True):
            state, detail = describe(db, text)
        if state == "00000":
            require(set(ast) == {"query"}, ast)
            if any(t == 2249 for _, t, _ in detail):
                # Record cannot be persisted as an ordinary view column.
                require(detail == [["ident", 2249, -1], ["addr", 2249, -1], ["descr", 25, -1]], detail)
                query = "SELECT descr FROM (" + text.rstrip().removesuffix(";") + ") t"
                cols = [c + [0] for c in detail[:2]] + project(db, query, detail[2:])
            else:
                cols = project(db, text, detail)
            return dict(state=state, columns=cols)
    else:
        try:
            return dict(state="00000", registration=register(db, ast, text))
        except psycopg.Error as exc:
            state, detail = exc.sqlstate, exc.diag.message_primary
    name = re.match(r'function ([a-z_0-9]+)\(', detail)
    if state == "42883" and name:
        n = name.group(1)
        require(db.execute("""
            SELECT NOT EXISTS (SELECT FROM pg_proc WHERE proname=%s AND pg_function_is_visible(oid))
               AND NOT EXISTS (SELECT FROM pg_type WHERE typname=%s AND pg_type_is_visible(oid))
            """, (n, n)).fetchone() == (True,), detail)
        return dict(state=state, missing=n)
    return dict(state=state, detail=detail)


def inspect(row, native):
    proof = row["expressionResolution"]
    require((proof["sqlstate"] or "00000") == native["state"], (proof, native))
    if proof["rule"] == "routine-or-type":
        require(proof["name"] == native["missing"], (proof, native))
    elif proof["rule"] in ("type", "relation"):
        suffix = r"(?:\[\])*" if proof["rule"] == "type" else ""
        require(re.search('"' + re.escape(proof["name"]) + suffix + '"', native["detail"]), (proof, native))
    elif proof["rule"] == "operator":
        require(proof["symbol"] in native["detail"], (proof, native))
    if "registration" in native:
        require(proof["registration"] == native["registration"] and row["outputColumns"] == []
                and not row.get("catalogUnchanged"), (row, native))
    elif "columns" in native:
        types = {16: "bool", 20: "bigint", 23: "int32", 25: "text", 114: "json", 142: "xml",
                 143: "xml[]", 790: "money", 2249: "record"}
        cols, colls = [], []
        for name, oid, mod, coll in native["columns"]:
            if oid == 1043:
                require(mod >= 5, native)
                label = f"varchar({mod - 4})"
            else:
                require(mod == -1, native)
                label = types[oid]
            cols.append((name, label))
            colls.append({0: None, 100: "default"}[coll])
        require(row["catalogUnchanged"] and cols == [(c["name"], c["type"]) for c in row["outputColumns"]]
                and colls == row["outputCollations"], (row, native))


def controls(args, db, path):
    require(db.execute("SHOW xmloption").fetchone() == ("content",), "unexpected XML mode")
    trials = [
        ("SELECT missing_outer(missing_inner(1))", "42883", "missing_inner"),
        ("SELECT missing_outer(1::missing_type)", "42704", "missing_type"),
        ("SELECT missing_inner(1)::missing_type", "42704", "missing_type"),
        ("SELECT 'x'::sq_local = 'z'::sq_local", "42704", "sq_local"),
        ("SELECT f3(ROW(1,2))", "42883", "f3"),
        ("PREPARE sq_expr(sq_local) AS SELECT 1 FROM no_table", "42704", "sq_local"),
        ("CREATE VIEW sq_expr AS SELECT sq_missing_get()", "42883", "sq_missing_get"),
        ("CREATE VIEW sq_expr AS SELECT xmlcomment('new')", "00000", None),
    ]
    queries = [query for query, _, _ in trials]
    docs = typed(args.binary, path, queries, EMPTY)
    forms = [doc["canonical"] for doc in docs]
    again = typed(args.binary, path, forms, EMPTY)
    explicit = typed(args.binary, path, queries, dict(EMPTY, rawModeVariables=[]))
    for (query, state, name), a, b, c in zip(trials, docs, again, explicit, strict=True):
        row = a["static"]
        require(a["ast"] == b["ast"] == c["ast"] and row == b["static"] == c["static"], query)
        live = observe(db, a["ast"], query)
        require(live == observe(db, b["ast"], a["canonical"]) and live["state"] == state, (query, live))
        if args.baseline:
            require(row["status"] == "unsupported", (query, row))
        else:
            require(row["expressionResolution"].get("name") == name and
                    row["status"] == ("valid" if state == "00000" else "invalid"), (query, row))
            inspect(row, live)

    # The type and function editions alter the native outcome, which is why
    # the signature and type inventory assumptions must be explicit.
    with db.transaction(force_rollback=True):
        db.execute("CREATE TYPE public.sq_local AS ENUM ('x', 'z')")
        db.execute("CREATE FUNCTION public.missing_inner(int) RETURNS int LANGUAGE SQL AS 'SELECT $1'")
        for text in (queries[0], forms[0]):
            require(observe(db, docs[0]["ast"], text)["missing"] == "missing_outer", text)
        db.execute("CREATE FUNCTION public.missing_outer(int) RETURNS int LANGUAGE SQL AS 'SELECT $1'")
        for i in (0, 3):
            for text in (queries[i], forms[i]):
                require(describe(db, text)[0] == "00000", text)
    for supplied in [
        dict(EMPTY, rawModeVariables=["x"]),
        dict(EMPTY, routineRegistry=dict(searchPath=["public"], definitions=[])),
        dict(EMPTY, typeCatalog=dict(searchPath=["pg_catalog", "public"], enums=[], relations=[])),
        dict(tables=[dict(name="t", columns=[dict(name="i", type="int")])]),
    ]:
        rows = typed(args.binary, path, queries, supplied)
        require(all("expressionResolution" not in row["static"] for row in rows), supplied)


if __name__ == "__main__":
    replay(__doc__, INDICES, [], PINS, previous, changed(), observe, inspect, controls, direct_check=both_tiers,
           list_syntax=LIST_SYNTAX)
