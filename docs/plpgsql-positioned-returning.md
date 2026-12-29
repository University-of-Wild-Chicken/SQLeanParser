# PL/pgSQL positioned writes with RETURNING

Given a table `t(i integer)`, this block updates the row just fetched and assigns the returned value to `x`.

```sql
DO $$
DECLARE
    x integer;
    c CURSOR FOR SELECT i FROM t FOR UPDATE;
BEGIN
    OPEN c;
    FETCH c INTO x;
    UPDATE t SET i = 1 WHERE CURRENT OF c RETURNING i INTO STRICT x;
    ASSERT x = 1;
    CLOSE c;
END
$$;
```

The typed tree keeps the cursor, write target, assignments, optional second source, returned expressions, strictness and destination paths. The [specification](../SQLean/PLpgSQL/Spec.lean) requires a matching cursor origin, a checked mutation and a compatible destination. A command without returned columns takes no destination. A returned row must have one. Scalar lists can discard excess columns or receive nulls for missing ones. A field target such as `r.i` retains its path. An unqualified column shared by the write target and the second source is ambiguous even if the cursor reads just one table.

The [PostgreSQL 16.15 comparisons](../scripts/check_plpgsql_positioned_returning_cli.py) exercise DO blocks, functions and procedures, bound and unbound cursors, UPDATE FROM, DELETE USING, aliases, record and scalar destinations, and missing or ambiguous bindings. Each accepted spelling round trips through the public typed parser. The native calls run in transactions that roll back the writes.

## Target scope and destination placement

The write records three target forms. A bare name scans descendants by
default, an explicit `*` requests the same scope and `ONLY` restricts the
operation to the named relation. Parentheses around an ONLY target are
optional. Scope can change which physical row is affected. The declared
columns and the cursor's required relation identity remain the same.

The parser extracts the procedural destination before parsing the SQL.
For example, `UPDATE t SET i = 1 INTO x WHERE CURRENT OF c RETURNING i`
and its spelling with `INTO x` at the end have the same typed tree. The
renderer puts INTO after RETURNING. The [target replay](../scripts/check_plpgsql_cursor_targets_cli.py)
checks both spellings on PostgreSQL 16.15, including STRICT, field targets,
aliases, an extra source, stored routines and failed destination checks.

## Limits

A valid body judgment does not establish routine registration, a live portal, a successful fetch, row counts or runtime assertions. Omitting FETCH can still produce SQLSTATE 24000. A cursor known to read another table stays unsupported. So does an unqualified `RETURNING *` over a target and an additional source in the tested UPDATE shape, even though PostgreSQL can execute it.

## Row locking and SCROLL

PostgreSQL checks the combination when the portal opens. An unused bound cursor can declare both SCROLL and a locking scan. Opening it or iterating it raises `0A000`. The checker uses the [SQL cursor rule](../SQLean/CursorContract/Spec.lean) to distinguish a row mark on a base table from a locking clause in a constant SELECT without a table. It leaves an unresolved lock target open when SCROLL needs that information. The comparisons include the four row lock strengths, explicit NO SCROLL, cursor loops, labeled OPEN and literal EXECUTE.
