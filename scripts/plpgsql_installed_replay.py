"""Replay pinned PL/pgSQL definitions in isolated PostgreSQL 16.15 catalogs.

The caller selects the setup independently of the parser and supplies one
digest-checked statement to a temporary cluster. Each replay first executes it
unchanged in the bootstrap catalog. All installations and controls roll back.
"""
from psycopg import Error, sql as pg

from check_plpgsql_inline_catalog import HANDLERS, PREDICATES
from check_plpgsql_signature_entry_cli import stock, stored_body
from check_postgresql_grammar_cli import require


TYPES = {"hstore": "hstore", "record": "test_01", "domain": "plpgsql_domain",
         "array": "plpgsql_arr_domain", "target": "wslot"}
ROUTINES = {"fallthrough": ("addr_nsp", "trig"), "append": ("S 1", "f_brtrig"),
            "seg": ("regress_seg_schema", "exfun"), "target": ("public", "fx")}


def _attempt(db, statement, params=None):
    """Use a savepoint to recover from the expected PostgreSQL exceptions."""
    try:
        with db.transaction():
            db.execute(statement, params)
    except Error as exc:
        return exc.diag
    return None


def _expect(diag, state, origin):
    require(diag and (diag.sqlstate, diag.source_function) == (state, origin),
            (state, origin, diag and (diag.sqlstate, diag.source_function, diag.message_primary)))
    return diag.sqlstate


def _proc(db, text, schema, name, inputs, result, *, validate=True):
    row, = db.execute("""
        SELECT p.oid, p.proargtypes::oid[], p.prorettype, p.prosrc, p.proargnames
          FROM pg_proc p JOIN pg_namespace n ON p.pronamespace=n.oid
          JOIN pg_language l ON p.prolang=l.oid
         WHERE n.nspname=%s AND p.proname=%s AND p.prokind='f' AND NOT p.proretset
           AND NOT p.proisstrict AND NOT p.prosecdef AND p.proconfig IS NULL
           AND p.provolatile='v' AND p.proowner=current_user::regrole AND l.lanname='plpgsql'
           AND l.lanvalidator='pg_catalog.plpgsql_validator(oid)'::regprocedure
        """, (schema, name)).fetchall()
    require(row[1:4] == (inputs, result, stored_body(text)), (row, text))
    if validate:
        db.execute("SELECT pg_catalog.plpgsql_validator(%s::oid)", (row[0],))
    return row[0], row[4]


def _type(db, name, kind, base=0):
    row, = db.execute("""
        SELECT t.oid, t.typtype, t.typbasetype, t.typtypmod, t.typnotnull, t.typdefault,
               a.typname, t.typrelid
          FROM pg_type t JOIN pg_type a ON a.oid=t.typarray AND a.typelem=t.oid
         WHERE t.typnamespace='public'::regnamespace AND t.typname=%s AND t.typisdefined
           AND a.typnamespace=t.typnamespace AND a.typisdefined AND a.typcategory='A'
           AND pg_type_is_visible(t.oid) AND pg_type_is_visible(a.oid)
        """, (name,)).fetchall()
    require(row[1:7] == (kind, base, -1, False, None, "_" + name), (name, row))
    return row[0], row[7]


def _composite(db, name, fields):
    columns = pg.SQL(", ").join(pg.SQL("{} integer").format(pg.Identifier(x)) for x in fields)
    db.execute(pg.SQL("CREATE TYPE public.{} AS ({})").format(pg.Identifier(name), columns))
    oid, relation = _type(db, name, "c")
    attrs = db.execute("""
        SELECT attname, atttypid, atttypmod, attisdropped, attnotnull FROM pg_attribute
         WHERE attrelid=%s AND attnum>0 ORDER BY attnum
        """, (relation,)).fetchall()
    require(attrs == [(n, 23, -1, False, False) for n in fields], attrs)
    return oid


def _notices(db, text):
    messages = []

    def receive(diag):
        messages.append((diag.severity_nonlocalized, diag.message_primary))

    db.add_notice_handler(receive)
    try:
        return _attempt(db, text), messages
    finally:
        db.remove_notice_handler(receive)


def _hstore(db, text, name):
    db.execute("CREATE EXTENSION hstore VERSION '1.8'")
    oid, _ = _type(db, name, "b")
    (handler,), = db.execute(HANDLERS).fetchall()
    require(handler["typeOid"] == oid and handler["extensionName"] == name
            and handler["extensionVersion"] == "1.8" and handler["handler"] == "hstore_subscript_handler",
            handler)
    diag, notices = _notices(db, text)
    require(diag is None and notices == [("NOTICE", 'h = "a"=>"b", h[a] = b')], (diag, notices))
    return dict(state=None, value="b", handler=handler["handler"], version=handler["extensionVersion"])


def _record(db, text, name):
    _composite(db, name, ["a", "b"])
    db.execute("SET LOCAL plpgsql.extra_errors='strict_multi_assignment'")
    diag, notices = _notices(db, text)
    state = _expect(diag, "42804", "exec_move_row_from_fields")
    # In the two-write block PostgreSQL emits 'ok' after the first assignment.
    db.execute("SET LOCAL plpgsql.extra_errors='none'")
    relaxed, seen = _notices(db, text)
    require(relaxed is None and seen == notices and notices in ([], [("NOTICE", "ok")]), (notices, seen))
    return dict(state=state, failedWrite=1 + len(notices), strictMultiAssignment=True,
                relaxedState=None, attributes=["a", "b"])


def _domain(db, text, name, array):
    base, oid, term = ("int[]", 1007, "val[1]") if array else ("int", 23, "val")
    body = f" BEGIN RETURN {term} > 0; END "
    db.execute(f"CREATE FUNCTION is_positive(val {base}) RETURNS boolean AS $${body}$$ LANGUAGE plpgsql IMMUTABLE")
    setup = pg.SQL(f"CREATE DOMAIN public.{{}} AS {base} CHECK (is_positive(VALUE))")
    db.execute(setup.format(pg.Identifier(name)))
    domain, _ = _type(db, name, "d", oid)
    (check,), = db.execute(PREDICATES).fetchall()
    require(check["domainOid"] == domain and check["name"] == "is_positive" and check["argType"] == oid
            and check["body"] == body and check["argName"] == "val", check)
    # PL function counters retain the calls made in a failing savepoint.
    # Each block checks its initializer (NULL if omitted) then its writes.
    db.execute("SET LOCAL track_functions='pl'")
    diag = _attempt(db, text)
    (calls,), = db.execute("SELECT calls FROM pg_stat_xact_user_functions WHERE funcid=%s",
                           (check["functionOid"],)).fetchall()
    state = None
    if diag:
        state = _expect(diag, "23514", "ExecEvalConstraintCheck")
        require(diag.schema_name == "public" and diag.datatype_name == name
                and diag.context.endswith(" at assignment"), (name, diag.context))
    require(calls == (3 if array and not diag else 2), (text, calls))
    return dict(state=state, failedWrite=calls if diag else None, predicateCalls=calls, baseOid=oid)


def _target(db, text, name, function):
    """A domain keeps the parameter scalar. The record fails at validation."""
    ident = pg.Identifier(name)
    fn = pg.Identifier("public", function)
    with db.transaction(force_rollback=True):
        db.execute(pg.SQL("CREATE DOMAIN public.{} AS integer").format(ident))
        domain, _ = _type(db, name, "d", 23)
        db.execute(text)
        _, args = _proc(db, text, "public", function, [domain], 2278)
        db.execute(pg.SQL("SELECT {}(1::{})").format(fn, ident))
    record = _composite(db, name, ["i"])
    rejected = _attempt(db, text)
    state = _expect(rejected, "42601", "plpgsql_yyparse")
    db.execute("SET LOCAL check_function_bodies=off")
    db.execute(text)
    oid, names = _proc(db, text, "public", function, [record], 2278, validate=False)
    require(args == names and len(names) == 1, (args, names))
    db.execute("SET LOCAL check_function_bodies=on")
    validator = _attempt(db, "SELECT pg_catalog.plpgsql_validator(%s::oid)", (oid,))
    invocation = _attempt(db, pg.SQL("SELECT {}(ROW(1)::{})").format(fn, ident))
    for diagnostic in (rejected, validator, invocation):
        _expect(diagnostic, state, "plpgsql_yyparse")
        require(diagnostic.message_primary == f'"{names[0]}" is not a scalar variable',
                diagnostic.message_primary)
    require("compilation of PL/pgSQL function" in invocation.context, invocation.context)
    return dict(state=state, target=names[0], attributes=["i"], scalarState=None,
                uncheckedCreateState=None, validatorState=validator.sqlstate, firstCallState=invocation.sqlstate)


def _trigger(db, kind, fn, field, suffix):
    if kind == "fallthrough":
        db.execute("CREATE TABLE probe(id integer)")
        with db.transaction(force_rollback=True):
            db.execute(pg.SQL("CREATE TRIGGER tg BEFORE INSERT ON probe FOR EACH ROW "
                              "WHEN (false) EXECUTE FUNCTION {}()").format(fn))
            require(db.execute("INSERT INTO probe VALUES (1) RETURNING id").fetchall() == [(1,)], fn)
        db.execute(pg.SQL("CREATE TRIGGER tg BEFORE INSERT ON probe FOR EACH ROW EXECUTE FUNCTION {}()").format(fn))
        diag = _attempt(db, "INSERT INTO probe VALUES (1)")
        state = _expect(diag, "2F005", "plpgsql_exec_trigger")
        require(db.execute("SELECT * FROM probe").fetchall() == [], fn)
        return dict(state=state, skippedState=None, insertedRows=0)
    db.execute(pg.SQL("CREATE TABLE probe ({} text)").format(pg.Identifier(field)))
    db.execute(pg.SQL("CREATE TRIGGER tg BEFORE INSERT ON probe FOR EACH ROW EXECUTE FUNCTION {}()").format(fn))
    calls = []
    for value in (None, "", "abc", "雪"):
        (actual,), = db.execute("INSERT INTO probe VALUES (%s) RETURNING *", (value,)).fetchall()
        require(actual == (None if value is None else value + suffix), (value, actual))
        calls.append(dict(input=value, result=actual))
    return dict(state=None, field=field, suffix=suffix, calls=calls)


def _seg(db, fn, schema):
    db.execute("CREATE EXTENSION seg VERSION '1.4'")
    diag = _attempt(db, pg.SQL("SELECT {}(1)").format(fn))
    state = _expect(diag, "42710", "CreateExtension")
    require(diag.message_primary == 'extension "seg" already exists'
            and diag.context.splitlines()[0].replace('"', '') == "SQL statement CREATE EXTENSION seg VERSION '1.2'",
            diag.context)
    row, = db.execute("""
        SELECT extversion, EXISTS(SELECT FROM pg_proc WHERE pronamespace=%s::regnamespace AND proname='compare'),
               EXISTS(SELECT FROM pg_operator WHERE oprnamespace=%s::regnamespace)
          FROM pg_extension WHERE extname='seg'""",
                      (pg.Identifier(schema).as_string(db),) * 2).fetchall()
    require(row == ("1.4", False, False), row)
    return dict(state=state, extension="seg", installedVersion=row[0], requestedVersion="1.2")


def replay(conn, kind, sql, *, type_name=None, schema=None, function=None, field="c3", suffix="_trig_update"):
    """Execute one pinned spelling. A null state denotes successful execution."""
    require(conn.info.server_version == 160015 and conn.autocommit, conn.info.server_version)
    stock(conn)
    with conn.transaction(force_rollback=True):
        conn.execute("SET LOCAL statement_timeout='2s'")
        initial = _attempt(conn, sql)
        info = dict(kind=kind)
        if kind in ROUTINES:
            ns, fn = ROUTINES[kind]
            schema, function = schema or ns, function or fn
            info.update(schema=schema, function=function)
        if kind in TYPES:
            name = type_name or TYPES[kind]
            origin = "interpret_function_parameter_list" if kind == "target" else "typenameType"
            info.update(stock=_expect(initial, "42704", origin), type=name)
            require(name in initial.message_primary, initial.message_primary)
            if kind == "target":
                require(schema == "public", schema)
                result = _target(conn, sql, name, function)
            elif kind == "hstore":
                result = _hstore(conn, sql, name)
            elif kind == "record":
                result = _record(conn, sql, name)
            else:
                result = _domain(conn, sql, name, kind == "array")
        else:
            require(kind in ROUTINES, kind)
            info.update(stock=_expect(initial, "3F000", "get_namespace_oid"))
            require(initial.message_primary == f'schema "{schema}" does not exist', initial.message_primary)
            conn.execute(pg.SQL("CREATE SCHEMA {}").format(pg.Identifier(schema)))
            conn.execute(sql)
            inputs, result_type = ([23], 23) if kind == "seg" else ([], 2279)
            _proc(conn, sql, schema, function, inputs, result_type)
            info.update(compiled=True)
            call = pg.Identifier(schema, function)
            result = _seg(conn, call, schema) if kind == "seg" else _trigger(conn, kind, call, field, suffix)
    stock(conn)
    return dict(**info, **result)
