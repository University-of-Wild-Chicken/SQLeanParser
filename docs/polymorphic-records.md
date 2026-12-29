# Calling SQL functions that return anonymous records

A PostgreSQL 16.15 polymorphic SQL function can return `record` or
`SETOF record` without declaring any OUT fields. In a range item, the
caller supplies a row descriptor. In a single SELECT target, the result
stays one record value and the body determines its fields.

Use the installed declaration as the SQL input and pass the caller
through [`routineNamedCall`](polymorphic-nulls.md#named-and-mixed-calls).
This example accepts positional, mixed and named arguments where the
signature permits them.

```sql
CREATE FUNCTION pairs(a anyarray) RETURNS record LANGUAGE sql
AS 'SELECT 1 AS first, $1[1] AS item';
```

```json
{"tables":[],"routineNamedCall":"SELECT * FROM ROWS FROM (public.pairs(a=>ARRAY[2]) AS (k int,v text)) WITH ORDINALITY AS q(a,b,n)"}
```

PostgreSQL first resolves `a` to `integer[]`. The projected integer fields
can be assigned to `(k int,v text)`. The report keeps that descriptor in
`recordCall.columns`. The outer query sees `a`, `b`, and an extra
non-null bigint `n` in `recordCall.visibleColumns`. The alias list and
ordinality never change which fields the function must supply.

Changing the caller to `SELECT public.pairs(ARRAY[2])` instead gives
`recordCall.inferredTypes` equal to `["integer","integer"]`. In this
case, specialization and checking the single quoted query determine
the record fields. The checker certifies the body against this same
row. It leaves the field names and result values to execution.

The [SELECT list contract](polymorphic-projection.md) also checks
named fields, qualified wildcards and whole-row references against
the visible range.

## Scope and proofs

The [call parser](../SQLean/RoutineContract/NamedArguments.lean) checks
the typed AST and PostgreSQL grammar, including argument order, stored
defaults and polymorphic type resolution. It accepts one schema-qualified
call to the sole installed candidate under the stock profile. It can
also read `SELECT * FROM` with a single call, optional `LATERAL`, or
one member inside `ROWS FROM`. The existing type modifier rules handle
descriptors such as `varchar(5)` and `numeric(6,2)`.

The [record checker](../SQLean/RoutineContract/RecordCall.lean) derives
the two range shapes with the table-function scope rules. Its proofs
establish that the descriptor is unique, that aliasing preserves the
types, and that ordinality adds one bigint. The assignment judgment
requires the projected row and the function descriptor to have equal
width. For a SELECT target, the derivation includes a typed specialized
projection, a full routine certificate and uniqueness of the derived row.

Argument errors precede descriptor errors. A required definition list
is checked even for a STRICT call on a typed NULL. A valid descriptor
and a skipped body give `routineBodySkipped`. When the body runs, an
incompatible projection produces SQLSTATE `42P13`. Supplying no
descriptor for an anonymous record in FROM produces `42601`.

[WHERE conditions](polymorphic-filters.md) and [ORDER BY](polymorphic-order.md)
can use these visible columns. DISTINCT also checks for hidden sort keys.
This path excludes explicit VARIADIC calls, other FROM items, further
query clauses, explicit descriptor collations, local types and competing
schema inputs. Existing declarations with OUT fields have their own
result contract. The check assumes installation and leaves privileges,
data-dependent errors and runtime results external.

## Native comparison

[The differential test](../scripts/check_polymorphic_records_cli.py)
uses two pinned declarations from PostgreSQL 16.15
`src/test/regress/sql/rangefuncs.sql` at lines 532 and 550 and four
synthetic declarations with array or defaulted polymorphic arguments.
The 446 cases are distinct declaration and caller pairs, including
170 pairs for the two upstream declarations. They measure invocation
coverage under explicit caller contexts. They add no declarations to
the source corpus.

| Native result | Range calls | SELECT targets |
| --- | ---: | ---: |
| Success | 125 | 28 |
| Incompatible result (42P13) | 77 | 0 |
| Candidate lookup (42883) | 67 | 0 |
| Call or descriptor syntax (42601) | 64 | 0 |
| Indeterminate or conflicting type (42804) | 43 | 0 |
| Duplicate descriptor column (42701) | 38 | 0 |
| Excess aliases (42P10) | 2 | 0 |
| SETOF descriptor column (42P16) | 2 | 0 |

The prior CLI deferred all 446 pairs. The test compares both assurance
levels and both spellings of every declaration with calls in a disposable
16.15 cluster. It checks native column names, types and modifiers for
successful ranges. Of those, 14 skip the STRICT body. For the 26 SELECT
targets that return rows, it checks field OIDs using `record_send`.
The other two targets return zero rows. Twelve additional guards cover
unsupported contexts.

```sh
python3 scripts/check_polymorphic_records_cli.py --binary .lake/build/bin/sqlean --local-bin "$PG_BIN"
```

To check deferrals with the previous executable, pass it to `--binary`
and add `--baseline`.
