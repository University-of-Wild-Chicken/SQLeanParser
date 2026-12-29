# Polymorphic SQL functions in FROM

A caller can place one installed, schema-qualified SQL function in
`SELECT * FROM` or `SELECT * FROM ROWS FROM (...)`. Supply the declaration
as input and the query in `routineNamedCall`. This example uses a
polymorphic range parameter.

```sql
CREATE FUNCTION bounds(x anyrange)
RETURNS TABLE (lo anyelement, hi anyelement)
LANGUAGE sql AS 'SELECT lower(x), upper(x)';
```

```json
{"tables":[],"routineNamedCall":"SELECT * FROM public.bounds(int4range(1,4)) WITH ORDINALITY AS b(first)"}
```

Here `namedCall.inputTypes` is `["int4range"]`. The specialized function
returns integer fields `lo` and `hi`. The query sees `first`, `hi` and the
additional bigint `ordinality`. The `declaredRange` report keeps the
function's `columns` and the query's `visibleColumns` separate. For a
single unnamed scalar a table alias also serves as the default field
name. A named OUT parameter keeps its name unless a column alias
overrides it. An anonymous record has a separate
[caller descriptor contract](polymorphic-records.md).

The [SELECT list contract](polymorphic-projection.md) also checks
named fields, qualified wildcards and whole-row references against
the visible range.

## Checking the call and its row

The [argument checker](../SQLean/RoutineContract/NamedArguments.lean)
binds positional or named expressions and resolves polymorphic arguments.
The [literal rules](../SQLean/RoutineContract/NamedLiterals.lean) include
two-argument int4range and int8range constructors with ordered integer
endpoints, matching nonempty multirange constructors and rectangular
arrays of known nonempty width. A two-dimensional array keeps the array
OID of each row. Every row must have the same element type and width.

The [FROM contract](../SQLean/RoutineContract/DeclaredRange.lean) uses
the resolved types to specialize the declaration and bind its output
through the table-function scope checker. It proves that the binding
is unique, a refusal excludes that binding and ordinality adds one
field. A redundant column definition list raises `42601` and too many
column aliases raise `42P10`. An earlier argument error takes priority.
These checks also apply when a STRICT function skips its body.

With multiple polymorphic OUT fields, the order of named actuals
matters during [PostgreSQL's tuple descriptor lookup](https://github.com/postgres/postgres/blob/f0595c3d839debdb140903621c1b44a4f4d86256/src/backend/utils/fmgr/funcapi.c#L696-L878).
Consider this call from the regression replay.

```sql
CREATE FUNCTION dup(f1 anycompatible, f2 anycompatiblearray,
                    OUT f3 anycompatible, OUT f4 anycompatiblearray)
LANGUAGE sql AS 'SELECT $1, $2';

SELECT * FROM public.dup(f2 => ARRAY[1], f1 => 2);
```

In PostgreSQL 16.15 the query can back a temporary view with `f3 integer[]`
and `f4 integer`. At invocation the function receives declaration order
and emits `integer` then `integer[]`. The checker reports `row-transfer`
with SQLSTATE `42804` after establishing body entry, a checked direct
parameter projection that emits one row and incompatible output types.
A missing array OID during descriptor construction instead fails at
`output-resolution` with `42704`.

The contract assumes the installed declaration is the only candidate,
with the stock PostgreSQL types, casts and range constructors. It leaves
other FROM items, clauses beyond the [supported WHERE conditions](polymorphic-filters.md)
and [ordering and duplicate elimination](polymorphic-order.md), external user types,
ragged arrays and reordered results requiring further coercions or
execution evidence unresolved. It describes the visible row shape.
Result values, permissions and data-dependent failures are external.

## Verification

The [PostgreSQL comparison](../scripts/check_polymorphic_from_cli.py)
starts from 90 pinned SQL declaration occurrences. Deduplication by
canonical declaration and removal of procedures and anonymous records
leave 80 functions. The original and canonical forms of each are
compared to PostgreSQL 16.15 at both assurance levels. Cases with
`42704` or `42804` also compare view creation and the planned fields.
[Lean tests](../Tests/DeclaredRange.lean) exercise argument order,
descriptors, ordinalities, array dimensions and the two failure phases.

| Result | Declaration and caller pairs |
| --- | ---: |
| Accepted | 243 |
| Missing named argument candidate (42883) | 80 |
| Redundant descriptor (42601) | 80 |
| Too many aliases (42P10) | 80 |
| Missing array type (42704) | 2 |
| Row transfer mismatch (42804) | 4 |

The previous CLI deferred all 489 pairs under the same supplied caller
contexts. The 13 additional controls remain deferred. These comparisons
do not change the declaration count under the initial catalog.
