#!/usr/bin/env python3
"""Check conditional foreign table definitions without opening a foreign connection."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import paired, direct
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
import check_foreign_server_lookup_cli as lookup
from check_select_dependencies_cli import EMPTY, corpus
from check_stock_call_inputs_cli import ids

REVIEWED = ids("""
    3203 3207 3219 3221-3222 3224 3226-3230 3235-3236 3240-3241 3243-3245 3248-3252
    3254-3255 3257-3258 3260-3262 3265 3270-3272 3274-3276 3278-3309 3311 3314-3317
    26265-26275 26277
""")
RESOLVED = ids("""
    3203 3207 3224 3226-3230 3241 3243 3248-3252 3254-3255 3257-3258 3260-3262 3265
    3270-3272 3275-3276 3278-3309 3311 3314-3317 26265 26268-26269 26274-26275 26277
""")
PAIRS = "fa9764e9ad920be306eea84e86da1a0d8b11e7e015e0f3f6eeabb9576ace4f17"
TREES = "a3b21f93c7ee2d760ab7e1414e1b813287df6502252be6532f191b04f0986a8e"
PRIOR = "1bda4ec46ad4a0a300f939781e9f1b8dc3a6a8ef975d5d558b5bc2d7d94efb0c"
NATIVE = "b90804dc9ba72e935401ec578058c4d82cc0379ca38df9ed7e34242b0be3e1ff"
CURRENT = "fe532d4ef67745a802d1e89f910d8a8493242659838993a3b6d03483a0b12dc0"
GENERATED = {64, 2267}
PROFILE = "sqlean-pg16-foreign-tables-v0.1"


def changed():
    texts = corpus()
    return {texts[i]: ("invalid", "foreign_table.option_key") if i == 3285 else ("valid", None)
            for i in RESOLVED}


def previous(row):
    plan = dict(row["staticContract"], status="unsupported", resolution="lookup")
    if row["status"] == "valid":
        del plan["effect"], plan["conditions"]
    return dict(assurance="declarative", diagnostic=dict(code="foreign_table.catalog", message=(
        "Supply registered foreign objects, local type and namespace inventory, and the effective remote catalog")),
        evidence="none", profile=PROFILE, staticContract=plan, status="unsupported")


def inspect(row):
    plan = row["staticContract"]
    require(row["status"] == "valid" and row["profile"] == PROFILE and
            row["evidence"] == "declarative-derivation" and
            plan["resolution"] == "conditional-creation" and plan["status"] == "valid" and
            plan["kind"] == "foreign-table-prerequisites" and plan["action"] == "create" and
            not plan["parents"] and not plan["partition"] and not plan["ifNotExists"] and
            plan["conditions"] == row["externalConditions"] and len(plan["conditions"]) == 3 and
            [x["field"] for x in plan["obligations"]] == ["foreignState", "foreignTableState"] and
            not ({"diagnostic", "outputForeignTableState", "outputForeignState", "catalogUnchanged"} & row.keys()), row)
    return plan["effect"]


def generated_effect(i):
    return dict(kind="createForeignTable", owner="current-user", columns=[], builtinUsage=[],
                arrayName="_witness_1", postgresFdwOptions=i == 64,
                options=[] if i == 64 else [dict(name="witness_1", valueFrom=0)])


def read_options(values):
    return [item.split("=", 1) for item in values or []]


def native(db, sql):
    import psycopg
    # There are no existing foreign tables in the fixture. Read the new
    # pg_class row directly, independently of the parser's target name.
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            relation, = db.execute("""
                SELECT r.oid, n.nspname, r.relname, pg_get_userbyid(r.relowner), s.srvname,
                       t.typname, array_type.typname, f.ftoptions
                FROM pg_foreign_table f JOIN pg_class r ON r.oid=f.ftrelid
                JOIN pg_namespace n ON n.oid=r.relnamespace
                JOIN pg_foreign_server s ON s.oid=f.ftserver
                JOIN pg_type t ON t.oid=r.reltype AND t.typrelid=r.oid
                JOIN pg_type array_type ON array_type.oid=t.typarray AND array_type.typelem=t.oid
                WHERE r.relkind='f'""").fetchall()
            oid, schema, name, actor, server, rowtype, array, opts = relation
            if schema.startswith("pg_temp_"):
                schema = "pg_temp"
            columns = db.execute("""
                SELECT a.attname, t.typname, a.atttypmod, c.collname, a.attnotnull,
                       pg_get_expr(d.adbin, d.adrelid), a.attfdwoptions
                FROM pg_attribute a JOIN pg_type t ON a.atttypid=t.oid
                LEFT JOIN pg_collation c ON a.attcollation=c.oid
                LEFT JOIN pg_attrdef d ON d.adrelid=a.attrelid AND d.adnum=a.attnum
                WHERE a.attrelid=%s AND a.attnum>0 AND NOT a.attisdropped
                ORDER BY a.attnum""", (oid,)).fetchall()
            return dict(schema=schema, name=name, owner=actor, server=server, rowType=rowtype, arrayName=array,
                        options=read_options(opts), columns=[
                            dict(name=n, type=dict(name=t, modifier=m, collation=c), notNull=nn,
                                 defaultSQL=default, options=read_options(options))
                            for n, t, m, c, nn, default, options in columns])
    except psycopg.Error as exc:
        require(exc.sqlstate is not None, exc)
        return exc.sqlstate


def references(opts):
    return [dict(name=k, valueFrom=i) for i, (k, _) in enumerate(opts)]


def stock_options(actual):
    return (all(k in {"table_name", "schema_name"} for k, _ in actual["options"]) and
            all(k == "column_name" for col in actual["columns"] for k, _ in col["options"]))


def compare(cmd, row, actual):
    action = inspect(row)
    plan = row["staticContract"]
    require(isinstance(actual, dict) and actual["owner"] == "sqlean_test" and
            actual["schema"] == (cmd["schema"] or "public") and actual["name"] == cmd["name"] == actual["rowType"]
            and plan["target"] == ([cmd["schema"]] if cmd["schema"] else []) + [cmd["name"]]
            and actual["server"] == cmd["server"] == plan["server"] and cmd["options"] == actual["options"],
            (cmd, row, actual))
    columns = []
    for field, col in zip(cmd["fields"], actual["columns"], strict=True):
        opts = col["options"]
        require(opts == field["options"], (field, col))
        converted = dict(col, options=references(opts))
        default = converted.pop("defaultSQL")
        converted["defaultValue"] = None if default is None else int(default)
        columns.append(converted)
    wanted = dict(kind="createForeignTable", owner="current-user", arrayName=actual["arrayName"],
                  builtinUsage=list(dict.fromkeys(c["type"]["name"] for c in columns)), columns=columns,
                  options=references(actual["options"]), postgresFdwOptions=stock_options(actual))
    require(wanted == action, (actual, wanted, action))


def fixture(db, servers):
    from psycopg.sql import Identifier, SQL
    for schema in ("addr_nsp", "tststats"):
        db.execute(SQL("CREATE SCHEMA {}").format(Identifier(schema)))
    db.execute("CREATE FOREIGN DATA WRAPPER bare NO HANDLER NO VALIDATOR")
    for name in sorted(servers):
        db.execute(SQL("CREATE SERVER {} FOREIGN DATA WRAPPER bare").format(Identifier(name)))


def replay(args, path, db):
    texts = corpus()
    queries = [texts[i] for i in REVIEWED]
    forms, rows = paired(args.binary, path, EMPTY, queries)
    pairs = list(zip(REVIEWED, queries, forms, strict=True))
    require(len(pairs) == 86 and digest(pairs) == PAIRS, "foreign table source or rendering changed")
    trees = [doc["ast"] for doc in typed(args.binary, path, queries, EMPTY)]
    require(digest(trees) == TREES, "typed foreign table drift")
    require(paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), queries) == (forms, rows),
            "raw variable list changed table decisions")
    checked = [(i, r) for i, r in zip(REVIEWED, rows, strict=True) if i in RESOLVED]
    if not args.baseline:
        require(len(checked) == 71 and digest(checked) == CURRENT, ("reviewed conditional effects", digest(checked)))
    prior = rows if args.baseline else [
        previous(r) if i in RESOLVED else lookup.restore(r, False)
        for i, r in zip(REVIEWED, rows, strict=True)]
    require(digest(prior) == PRIOR, "retained foreign table reports changed")
    # Replay the compact lookup before installing the servers which
    # allow this gate to inspect the resulting relation and columns.
    for i, sql, form in pairs:
        if i not in RESOLVED:
            require(i in lookup.INDICES and native(db, sql) == native(db, form) == "42704", (i, sql))
    fixture(db, {r["staticContract"]["server"] for r in rows})
    observed = []
    for (i, sql, form), tree, row in zip(pairs, trees, rows, strict=True):
        actual = native(db, sql)
        require(actual == native(db, form), (i, actual))
        if i == 3285:
            require(actual == "22023", (i, actual))
            if not args.baseline:
                require(row["status"] == "invalid" and row["diagnostic"]["code"] == "foreign_table.option_key"
                        and row["refutation"] == "foreign-option-key"
                        and row["staticContract"]["resolution"] == "option-key", row)
        elif i in RESOLVED:
            require(isinstance(actual, dict), (i, actual))
            if not args.baseline:
                compare(tree["foreignTable"]["command"]["create"], row, actual)
        observed.append(dict(index=i, sql=sql, canonical=form, native=actual, static=row))
    pin = digest([(x["index"], x["native"]) for x in observed])
    require(pin == NATIVE, ("review native layouts", pin))
    direct(args.binary, path, pairs, rows)
    return observed


def successors(args, path, db, selected, wrapper):
    """Replay both spellings with the fixture's actual registered wrapper and server bindings."""
    owner, = db.execute("SELECT current_user").fetchone()
    name, handler, validator = db.execute("""
        SELECT fdwname,
               CASE WHEN h.oid IS NOT NULL THEN ARRAY[hn.nspname,h.proname]::text[] END,
               CASE WHEN v.oid IS NOT NULL THEN ARRAY[vn.nspname,v.proname]::text[] END
          FROM pg_foreign_data_wrapper w
          LEFT JOIN pg_proc h ON h.oid=w.fdwhandler
          LEFT JOIN pg_namespace hn ON hn.oid=h.pronamespace
          LEFT JOIN pg_proc v ON v.oid=w.fdwvalidator
          LEFT JOIN pg_namespace vn ON vn.oid=v.pronamespace
         WHERE fdwname=%s""", (wrapper,)).fetchone()
    if name == "bare":
        require(handler is None and validator is None, (handler, validator))
    else:
        require(handler == ["public", "postgres_fdw_handler"] and
                validator == ["public", "postgres_fdw_validator"], (handler, validator))
    servers = db.execute("""SELECT srvname, fdwname, has_server_privilege(s.oid,'USAGE')
                              FROM pg_foreign_server s JOIN pg_foreign_data_wrapper w ON s.srvfdw=w.oid
                              ORDER BY srvname""").fetchall()
    require(all(w == name for _, w, _ in servers), servers)
    foreign = dict(actor=owner, sessionUser=owner, superuser=True, roles=[owner], mappings=[],
                   wrappers=[dict(name=name, owner=owner, handler=handler, validator=validator, options=[], usage=True)],
                   servers=[dict(name=n, owner=owner, wrapper=w, kind=None, version=None, options=[], usage=u)
                            for n, w, u in servers])
    namespaces = ["pg_catalog", "public", "addr_nsp", "tststats"]
    names = dict(creationSchema="public", namespaces=namespaces, createSchemas=namespaces,
                 searchPath=["pg_catalog", "public"], relations=[], types=[])
    tables = dict(names=names, tables=[], remotes=[], postgresWrapper="postgres_fdw", extensionSchema="public",
                  builtinUsage=["int2", "int4", "int8", "text", "varchar", "bool"])
    schema = dict(EMPTY, foreignState=foreign, foreignTableState=tables)
    forms, rows = paired(args.binary, path, schema, [r["sql"] for r in selected])
    for sample, form, row in zip(selected, forms, rows, strict=True):
        actual = sample["native"]
        ns, name = actual["schema"], actual["name"]
        table = {k: actual[k] for k in ("schema", "name", "server", "owner", "options")}
        table["columns"] = []
        for original in actual["columns"]:
            col = dict(original)
            value = col.pop("defaultSQL")
            col["defaultValue"] = None if value is None else int(value)
            table["columns"].append(col)
        new_names = dict(names, relations=[[ns, name]], types=[[ns, name], [ns, actual["arrayName"]]])
        require(sample["canonical"] == form and row["status"] == "valid" and
                row["outputForeignTableState"] == dict(tables, names=new_names, tables=[table]),
                (sample["index"], row))


def complete(args, path, db, observed):
    from psycopg.sql import Identifier, SQL
    selected = [r for r in observed if r["index"] in RESOLVED and r["index"] != 3285]
    require(len(selected) == 70, len(selected))
    successors(args, path, db, selected, "bare")
    # Derive the second cohort from the pinned native layout, independent of the parser's flag.
    stock = [r for r in selected if stock_options(r["native"])]
    require(len(stock) == 39, len(stock))
    with db.transaction(force_rollback=True):
        db.execute("CREATE EXTENSION postgres_fdw")
        for (name,) in db.execute("SELECT srvname FROM pg_foreign_server ORDER BY srvname").fetchall():
            db.execute(SQL("DROP SERVER {}").format(Identifier(name)))
            db.execute(SQL("CREATE SERVER {} FOREIGN DATA WRAPPER postgres_fdw").format(Identifier(name)))
        db.execute("DROP FOREIGN DATA WRAPPER bare")
        for sample in stock:
            for sql in (sample["sql"], sample["canonical"]):
                actual = native(db, sql)
                require(actual == sample["native"], (sample["index"], sql, actual))
        successors(args, path, db, stock, "postgres_fdw")


def absent_loopback(db, query, form, row):
    request = lookup.restore(row, False)["staticContract"]
    require(request["server"] == "loopback" and request["target"] == ["probe"], row)
    with db.transaction(force_rollback=True):
        db.execute("DROP SERVER loopback")
        require(native(db, query) == native(db, form) == "42704", (query, form))


def option_boundaries(args, path, db):
    # Exact 63-byte keys keep the equals sign. In the overlong key PostgreSQL
    # clips it away, so the untruncated AST cannot justify a refutation.
    keys = ["a" * 62 + "=", "é" * 31 + "=", "a" * 63 + "=k"]
    cases = []
    for key in keys:
        option = f"""OPTIONS ("{key}" 'x')"""
        cases.append((f"CREATE FOREIGN TABLE probe (n int) SERVER loopback {option}", key, False))
        cases.append((f"CREATE FOREIGN TABLE probe (n int {option}) SERVER loopback", key, True))
    queries = [sql for sql, _, _ in cases]
    forms, rows = paired(args.binary, path, EMPTY, queries)
    for (query, key, column), form, row in zip(cases, forms, rows, strict=True):
        actual = native(db, query)
        require(actual == native(db, form), (query, form, actual))
        clipped = len(key.encode("utf8")) > 63
        if clipped:
            require(isinstance(actual, dict), (query, actual))
            target = actual["columns"][0] if column else actual
            require(target["options"] == [["a" * 63, "x"]], (query, actual))
        else:
            require(actual == "22023", (query, actual))
        if args.baseline:
            require(row["status"] == "unsupported", (query, row))
        elif clipped:
            absent_loopback(db, query, form, row)
        else:
            require(row["status"] == "invalid" and row["diagnostic"]["code"] == "foreign_table.option_key"
                    and row["refutation"] == "foreign-option-key"
                    and row["staticContract"]["resolution"] == "option-key", (query, row))
    direct(args.binary, path, list(zip(range(len(rows)), queries, forms, strict=True)), rows)


def controls(args, path, db):
    queries = [
        """CREATE FOREIGN TABLE probe (n int DEFAULT 7 NOT NULL,
           v varchar(7) OPTIONS (column_name 'a=b') COLLATE "C", b boolean)
           SERVER loopback OPTIONS (schema_name 'a', table_name 'p=q')""",
        "CREATE FOREIGN TABLE probe (a text) SERVER loopback OPTIONS (secret 'test-value=x')",
        """CREATE FOREIGN TABLE probe () SERVER loopback OPTIONS ("bad=key" 'x')""",
        """CREATE FOREIGN TABLE IF NOT EXISTS probe () SERVER loopback OPTIONS ("bad=key" 'x')""",
        "CREATE FOREIGN TABLE probe (a varchar(0)) SERVER loopback",
        "CREATE FOREIGN TABLE probe (x int, x text) SERVER loopback",
        """CREATE FOREIGN TABLE probe (x int COLLATE "C") SERVER loopback""",
        "CREATE FOREIGN TABLE probe (n int OPTIONS (schema_name 'a')) SERVER loopback"]
    forms, rows = paired(args.binary, path, EMPTY, queries)
    trees = [doc["ast"]["foreignTable"]["command"] for doc in typed(args.binary, path, queries, EMPTY)]
    expected = [None, None, "22023", "22023", "22023", "42701", "42804", None]
    for i, (query, form, row, state) in enumerate(zip(queries, forms, rows, expected, strict=True)):
        actual = native(db, query)
        require(actual == native(db, form), (i, actual))
        if state:
            require(actual == state, (query, actual))
        elif not args.baseline:
            compare(trees[i]["create"], row, actual)
            require("test-value" not in json.dumps(row), row)
    outcomes = ["unsupported"] * 3 if args.baseline else ["valid", "valid", "invalid"]
    outcomes += ["unsupported" if args.baseline else "invalid", "unsupported", "invalid", "unsupported",
                 "unsupported" if args.baseline else "valid"]
    if not args.baseline:
        absent_loopback(db, queries[3], forms[3], rows[3])
        # Both errors precede foreign-server lookup. Check them again with
        # no loopback server, separately from the installed wrapper above.
        with db.transaction(force_rollback=True):
            db.execute("DROP SERVER loopback")
            for i, name in [(4, "a"), (6, "x")]:
                row, state = rows[i], expected[i]
                require(native(db, queries[i]) == native(db, forms[i]) == state, queries[i])
                require(row["profile"] == "sqlean-pg16-initial-relation-target-v0.1"
                        and row["diagnostic"]["code"] == "postgresql." + state
                        and row["priorDiagnostic"]["code"] == "foreign_table.catalog"
                        and row["targetAnalysis"] == dict(phase="column-definition", sqlstate=state,
                                                          facts=dict(column=name, server="loopback"))
                        and row["externalConditions"] and row["evidence"] == "none", row)
                outcomes[i] = "invalid"
    require([r["status"] for r in rows] == outcomes, rows)
    direct(args.binary, path, list(zip(range(len(rows)), queries, forms, strict=True)), rows)
    if not args.baseline:
        _, opened = paired(args.binary, path, dict(EMPTY, rawModeVariables=["bound"]), [queries[4], queries[6]])
        prior = []
        for i, entry in zip((4, 6), opened, strict=True):
            require(entry["status"] == "unsupported" and entry["diagnostic"] == rows[i]["priorDiagnostic"]
                    and "targetAnalysis" not in entry and "staticContract" not in entry, entry)
            prior.append(dict(sorted(dict(entry, staticContract=rows[i]["staticContract"]).items())))
        require(digest(prior) == "a87b244df5348ab3435b42191ff43b45d74f5dc122d0f6695e6d69f065ee0bfc",
                "foreign table prerequisites changed")
    # A guarded collision skips transformation of even a malformed option.
    with db.transaction(force_rollback=True):
        db.execute("CREATE TABLE probe(n int)")
        for query in (queries[3], forms[3]):
            db.execute(query)
            require(db.execute("SELECT relkind FROM pg_class WHERE oid='probe'::regclass").fetchone() == ("r",), query)
    # An unknown table option and a table-only key on a column both fail
    # under postgres_fdw. No data is read from a remote server.
    with db.transaction(force_rollback=True):
        db.execute("CREATE EXTENSION postgres_fdw")
        db.execute("DROP SERVER loopback")
        db.execute("CREATE SERVER loopback FOREIGN DATA WRAPPER postgres_fdw")
        for query in (queries[0], forms[0]):
            actual = native(db, query)
            require(isinstance(actual, dict), actual)
            if not args.baseline:
                compare(trees[0]["create"], rows[0], actual)
        for query in (queries[1], forms[1], queries[-1], forms[-1]):
            require(native(db, query) == "HV00D", query)
    for schema in [dict(EMPTY, rawModeVariables=["bound"]), dict(EMPTY, foreignState={}),
                   dict(EMPTY, foreignTableState={}), dict(tables=[dict(name="probe", columns=[])])]:
        for row in paired(args.binary, path, schema, queries[:2])[1]:
            require(row.get("staticContract", {}).get("resolution") != "conditional-creation", row)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    h = sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "schema.json"
        cases = replay(args, path, db)
        complete(args, path, db, cases)
        option_boundaries(args, path, db)
        controls(args, path, db)
    require(h == sha256(args.binary.read_bytes()).hexdigest(), "parser drift")
    counts = Counter(r["static"]["status"] for r in cases)
    report = dict(parserSha256=h, baseline=args.baseline, postgres=160015, counts=counts,
                  pairSha256=PAIRS, treeSha256=TREES, nativeSha256=NATIVE, cases=cases)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("86 foreign table declarations in both spellings", dict(counts))


if __name__ == "__main__":
    main()
