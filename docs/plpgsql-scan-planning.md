# PL/pgSQL scans with unknown values or order

The [scan checker](../SQLean/PLpgSQL/ScanPlanning.lean) can establish
whether a call succeeds when only part of its input is known. The
`scanPlanning` field reports the SQLSTATE, result type and live columns.
On success it includes `rows` when all allowed executions produce the
same rows in the same order. Otherwise it reports
`"rowValues":"undetermined"` and a `rowCount` when the count is known.

These are body judgments for an installed, non-strict declaration with
the supplied readable table. Creation has its own judgment. The rules
assume the same stock operators, casts, language settings and successful
table reads as the [ordered scans](plpgsql-scan-transfer.md).

## An omitted argument

For [getrngfunc9](../fixtures/statement_families/sources/postgres/src/test/regress/sql/rangefuncs.sql#L185),
the following table has no key that can equal any integer argument.

```json
{
  "tables": [{
    "name": "rngfunc", "schema": "public", "exposeUnqualified": true,
    "columns": [
      {"name": "rngfuncid", "type": "bigint"},
      {"name": "label", "type": "text"}
    ]
  }],
  "plpgsqlRowSource": {"scans": [[[2147483648, "a"], [null, "b"]]]}
}
```

The non-strict SELECT INTO assigns NULL to both fields. In a FROM call,
the result is `[[null,null]]`. Replacing 2147483648 with 1 leaves a
successful call with one row whose fields depend on the caller. The
optional `routineInvocationNulls` flag can establish a NULL argument.
The ordinary ordered scan with a concrete `routineInvocationArguments`
value retains its [first-match rule](plpgsql-row-results.md).

## An unordered scan

Replace `scans` with `bags` to give the complete rows of each scan
without fixing their order. Duplicates count. With the descriptor above,
the following input selects the same row in every order.

```json
{
  "routineInvocationArguments": [1],
  "plpgsqlRowSource": {"bags": [[[1,"a"], [2,"b"], [1,"a"]]]}
}
```

Changing the last row to `[1,"c"]` lets either matching row win.
A record loop can also produce a fixed result from different input rows.
The [use_variable example](../fixtures/statement_families/sources/postgres/src/test/regress/sql/plpgsql.sql#L3893)
over two bigint columns named q1 and q2 replaces q1 with 42. Both rows of
`{"bags":[[[1,7],[2,7]]]}` therefore return `[42,7]`.
For the static and dynamic RETURN QUERY pair, supply two bags in query
order. The rules permit independent permutations of each bag.

## Only emptiness is known

Use `"plpgsqlRowSource":{"scanEmpty":[true]}` for an empty table scan
or `[false]` for one or more rows. Give one Boolean per scan. The
variable lookup rules detect ambiguity or a missing column before
fetching any rows. A mismatched record descriptor only fails when a
nonempty scan reaches RETURN NEXT. For SELECT INTO, a key outside the
smallint range cannot match a smallint field even in a nonempty table.
A missing column or an absent equality operator still fails first.

## Verification

`Certificate.sound` quantifies over every completion of the scan
observations and admitted parameter. The proof uses permutation
invariance of equal projections, the [record transfer](../SQLean/PLpgSQL/ScanTransfer.lean)
and the same [SELECT INTO evaluator](../SQLean/PLpgSQL/RowCalls.lean)
as ordered invocations. The [Lean checks](../Tests/PLpgSQLScanPlanning.lean)
include integer boundaries, duplicate keys, variable shadowing and
nested arrays.

The [PostgreSQL 16.15 comparison](../scripts/check_plpgsql_scan_planning_cli.py)
checks the original and canonical SQL through both assurance levels and
the typed CLI. Each distinct declaration and partial context counts
once. All 459 contexts previously deferred.

| Supplied facts | Exact rows or error | Success with variable rows |
| --- | ---: | ---: |
| Ordered scan, omitted integer argument | 66 | 12 |
| Unordered scans | 143 | 56 |
| Emptiness flags | 146 | 36 |
| Total | 355 | 104 |

The eight upstream programs produced 372 successes and 87 errors.
These comprise 46 ambiguous references, 12 missing columns, 17
incompatible RETURN NEXT transfers and 12 missing equality operators.
For each of the 104 variable results, the native test witnesses at
least two different outputs. Sixteen malformed inputs stay deferred.
No table or argument is assumed to exist in the fresh catalog.
