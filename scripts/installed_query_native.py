"""PostgreSQL reference for standalone SELECTs over installed functions.

Parse and Describe report the projection even if planning or execution
later fails. Execute the statement independently, then use EXPLAIN
without ANALYZE to distinguish planner errors from executor errors.
All installations, including successful ones, are rolled back.
"""

from check_postgresql_grammar_cli import require


def _descriptor(result):
    return [(result.fname(i).decode(), result.ftype(i), result.fmod(i)) for i in range(result.nfields)]


def _fields(db, descriptor):
    """Keep both the underlying type and the exact PostgreSQL type modifier."""
    names = {}
    for _, oid, modifier in descriptor:
        if (oid, modifier) not in names:
            names[oid, modifier] = db.execute(
                "SELECT format_type(%s::oid, NULL), format_type(%s::oid, %s::int)",
                (oid, oid, modifier)).fetchone()
    return ([[label, names[oid, modifier][0]] for label, oid, modifier in descriptor],
            [[label, names[oid, modifier][1]] for label, oid, modifier in descriptor])


def _observe(db, definition, query):
    from psycopg import pq

    def error(result, expected):
        if result.status == pq.ExecStatus.FATAL_ERROR:
            return result.error_field(pq.DiagnosticField.SQLSTATE).decode()
        require(result.status == expected, (query, result.status, result.error_message))
        return None

    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL search_path TO public")
        db.execute("SET LOCAL TIME ZONE 'UTC'")
        db.execute(definition, prepare=False)
        db.execute("SAVEPOINT installed_input")
        handle = db.pgconn
        sql = query.encode()
        parsed = error(handle.prepare(b"", sql), pq.ExecStatus.COMMAND_OK)
        if parsed:
            db.execute("ROLLBACK TO installed_input")
            descriptor = None
        else:
            described = handle.describe_prepared(b"")
            require(described.status == pq.ExecStatus.COMMAND_OK and described.nparams == 0,
                    (query, described.status, described.error_message))
            descriptor = _descriptor(described)

        result = handle.exec_params(sql, [])
        code = error(result, pq.ExecStatus.TUPLES_OK)
        if parsed:
            require(code == parsed, ("different parse and execution errors", query, parsed, code))
            return dict(sqlstate=code, fields=None, typedFields=None, stage="binding", phase="parse", rows=None)
        if code:
            db.execute("ROLLBACK TO installed_input")
            planned = error(handle.exec_params(b"EXPLAIN " + sql, []), pq.ExecStatus.TUPLES_OK)
            require(planned is None or planned == code, ("different plan and invocation errors", query, planned, code))
            if planned:
                db.execute("ROLLBACK TO installed_input")
            phase = "plan" if planned else "execute"
            require(code in ("42P13", "42804", "42883", "22000", "22003", "2201W", "2201X"),
                    ("unexpected post-analysis error", query, code))
            stage = "execution" if code.startswith("22") else "body"
            rows = None
        else:
            require(_descriptor(result) == descriptor, ("different result descriptor", query, descriptor))
            phase, stage = None, "success"
            rows = [[None if (v := result.get_value(i, j)) is None else v.decode()
                     for j in range(result.nfields)] for i in range(result.ntuples)]
        fields, typed = _fields(db, descriptor)
        return dict(sqlstate=code or "00000", fields=fields, typedFields=typed, stage=stage, phase=phase, rows=rows)


def native(db, case, canonical):
    """Check original and installed definitions with their respective caller spellings."""
    require(db.info.server_version == 160015, db.info.server_version)
    first = _observe(db, case["definition"], case["caller"])
    second = _observe(db, case["installed"], canonical)
    require(first == second, ("different native result after rendering", case, canonical, first, second))
    return first
