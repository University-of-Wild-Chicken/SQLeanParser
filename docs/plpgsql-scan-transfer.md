# PL/pgSQL row scans and variable resolution

A table descriptor can tell the body checker which fields exist. A
concrete invocation can also depend on whether the scan yields a row,
which matching row appears first and which values the caller supplies.
For a [named row function](../SQLean/PLpgSQL/RowCalls.lean), give the
descriptor in `tables` and the visible rows of each query in
`plpgsqlRowSource.scans`. Each row uses the live attribute order, with
dropped attributes omitted.

Consider this installed program.

```sql
CREATE FUNCTION conflict_test() RETURNS SETOF int8_tbl LANGUAGE plpgsql AS $$
#variable_conflict use_variable
DECLARE
    r record;
    q1 bigint := 42;
BEGIN
    FOR r IN SELECT q1,q2 FROM int8_tbl LOOP
        RETURN NEXT r;
    END LOOP;
END;
$$;
```

The caller supplies the following scan.

```json
{
  "tables": [{
    "name": "int8_tbl", "schema": "public", "exposeUnqualified": true,
    "columns": [{"name": "q2", "type": "bigint"}, {"name": "q1", "type": "bigint"}]
  }],
  "plpgsqlRowSource": {"scans": [[[9, 3], [null, 2]]]}
}
```

The first expression reads the local value 42. The second reads column
`q2` from position zero. The returned record binds by position to the
table row type. The `rowInvocation.rows` result is `[[42,9],[42,null]]`,
with output names `["q2","q1"]`. Changing the directive to
`use_column` yields `[[3,9],[2,null]]`.

[Partial scans](plpgsql-scan-planning.md) can also determine a result
or establish validity when a parameter, scan order or row values are
unknown.

## Order of checks

The [scan derivations](../SQLean/PLpgSQL/ScanTransfer.lean) connect
the parsed program, supplied observations and invocation result.

- `ambiguous_iff` characterizes the first lookup failure. With the default
  error policy, a column and local both called `q1` produce `42702`.
  Without the column the local remains visible in all three modes.
  A missing `q2` produces `42703` after the first lookup succeeds.
  These errors also occur with empty scans.
- `mismatch_iff` characterizes a failed RETURN NEXT transfer. With
  at least one row, the projected width and types must agree in order
  with the declared live fields. The first mismatch raises `42804`.
  An empty scan never reaches RETURN NEXT.
- For a non-strict SELECT INTO with an integer key, `exactKey` requires
  the stock equality signature for a smallint, integer or bigint field.
  `excludes` rules out all represented concrete equality operators on
  admitted incompatible key pairs. A missing key field raises `42703`
  and incompatible Boolean, string or array keys raise `42883` before
  scanning. The first matching row wins. A NULL parameter matches
  nothing, including a NULL table key. With no match the row variable
  contains one SQL NULL per live field.
- A record or %ROWTYPE loop copies the visible rows in order. The
  static and dynamic RETURN QUERY pair consumes two separate scans.
  The parser checks both sources even if either scan is empty.

## Input contract

Scalar observations admit smallint, integer, bigint, Boolean, text,
varchar and fixed-width char values. Integer observations must fit
their declared width. Strings use UTF-8 with no embedded NUL and a
1 MiB bound per value. Character limits count code points. Supply
already-padded values for char(n).

Array observations use nested JSON arrays with one-based bounds.
A whole NULL array, an empty array and a present array containing
NULL cells are distinct. `rectangular` requires all sibling slices to
have the same dimensions and all leaves to have the declared scalar
type. The maximum rank is six. A NULL subarray, an empty inner axis,
a ragged matrix or a cell outside the admitted type leaves the
observation unsupported.

Supply complete successful scans from the actual invocation, with
the named function installed and the relation visible under the
provided descriptor. The contract assumes stock PostgreSQL 16.15
operators, casts and PL/pgSQL settings, sufficient resources and no
intervening errors or hooks. System field lookup, whole-row aliases
and independent validation of table contents remain external. The
creation judgment stays separate.

## Native comparison

The [paired driver](../scripts/check_plpgsql_scan_transfer_cli.py) uses
eight original PostgreSQL regression declarations and their canonical
renderings. Every native table has a dropped attribute before its live
fields. The driver checks the scan against the table before invocation
and compares values and SQLSTATEs with both assurance modes.

| Program | Distinct supplied invocations | Valid | Invalid |
| --- | ---: | ---: | ---: |
| Four table scans, including %ROWTYPE and dynamic RETURN QUERY | 156 | 156 | 0 |
| Three variable resolution modes | 453 | 112 | 341 |
| One SELECT INTO with an integer parameter | 92 | 48 | 44 |
| Total | 701 | 316 | 385 |

The previous binary deferred all 701. Failures comprise 137 ambiguous
names, 14 missing names, 40 missing equality operators and 194 row
transfer mismatches. Eighteen malformed inputs remain unsupported.
[Lean tests](../Tests/PLpgSQLScanTransfer.lean) exercise the ordering,
bounds, ranks and empty scans. These supplied observations leave the
fresh-catalog declaration counts unchanged.
