# Polymorphic SQL calls over VALUES

A caller can supply arguments from a single derived VALUES relation.
For example, the upstream function

```sql
CREATE FUNCTION tfp(anyarray, anyelement) RETURNS anyarray
LANGUAGE SQL AS 'SELECT $1 || $2';
```

takes the following caller context.

```json
{"tables":[],"routineNamedCall":"SELECT public.tfp(v.a,b) AS result FROM (VALUES (ARRAY[1],2),(ARRAY[3],4::bigint)) AS v(a,b)"}
```

PostgreSQL first resolves the two VALUES columns to integer[] and bigint.
The function requires its second input to match the array element type
exactly, so the call fails with 42883. Changing the second array to
`ARRAY[3::bigint]` promotes the first column to bigint[] and the call
succeeds. The `namedCall.valuesSource` report describes the relation
before function lookup. The bound `namedCall.inputTypes` are the types
seen inside the body in declaration order.

## Binding and execution

The [column rules](../SQLean/RoutineContract/ValuesArguments.lean)
read every cell, including unused columns. They select a common type
across rows before applying either polymorphic family. An all-NULL
column with no cast becomes text. A NULL written directly in the call
can still acquire its type from another actual. A referenced column containing both NULL and non-NULL cells uses
[row-specific bindings](polymorphic-mixed-values.md).

* `Table.height` and `Column.typed` establish one typed literal per row,
  a conversion to the column type and an indexed NULL flag.
  `Column.uniform` proves that the compact flag agrees with every cell.
  `Column.unique` and `Field.unique` give unique resolution of a field.
* For numeric, text and Boolean inputs and their arrays, a conflict
  between categories gives 42804. Incompatible arrays instead fail
  coercion with 42846. `Mismatch.noColumn` rules out a typed column at
  the offending position. The reported column index starts at zero.
* Argument references resolve from left to right. An absent qualifier
  gives 42P01 and an absent unqualified attribute gives 42703. Their
  indexes refer to written argument positions. The checker defers
  whole-row references and ambiguous functional notation.
* [Argument binding](../SQLean/RoutineContract/NamedArguments.lean)
  preserves the original expression order through `Call.typed`.
  Existing named, positional, default and variadic rules then supply
  the input types and NULL flags to the specialized SQL body. A target
  returning anonymous RECORD obtains its descriptor from the body.

A STRICT call can encounter a planning error before any row reaches the
executor. PostgreSQL 16.15 reports 42883 for both EXPLAIN and execution
of the upstream `sum3(anyelement,anyelement,anyelement)` over

```sql
SELECT public.sum3(x,x,x) FROM (VALUES (NULL::bool),(NULL)) AS v(x);
```

The planner inspects the SQL addition operator while considering scalar
inlining. The report marks this error with `routineBodyPlanning`.
With a single VALUES row or a directly supplied NULL argument the planner
can fold the call to NULL and skip the body. `strictPlan_multirow` proves
that this additional planning check requires multiple rows.

This scope assumes an installed SQL function in the named schema, stock
types, casts and planner behavior, one target, and a complete, unique
list of column aliases. Additional FROM items, filtering, ordering,
paging, nonliteral cells and unresolved conversions remain outside the
rule. The judgment concerns static validity and descriptors. It leaves
data-dependent execution and resource errors external.

## PostgreSQL 16.15 replay

The [native gate](../scripts/check_polymorphic_values_cli.py) pins the
90 upstream SQL occurrences. Four are procedures. The 86 function
occurrences have 82 distinct canonical declarations, including two
anonymous RECORD functions. Each pair below counts once across source
and canonical renderings and both assurance levels. The prior parser
deferred all 217 pairs with the caller supplied.

| Outcome | Pairs |
| --- | ---: |
| Accepted | 181 |
| Missing column or qualifier (42703, 42P01) | 12 |
| VALUES type selection or coercion (42804, 42846) | 12 |
| Routine lookup or SQL body operator (42883) | 12 |
| Total | 217 |

The gate compares relation descriptors, NULL flags, result descriptors,
SQLSTATEs and native observations. Two extra planner controls, one
mixed-NULL control and ten unsupported caller controls are outside these
counts. The
[Lean tests](../Tests/ValuesArguments.lean) cover promotion, reordering,
strict planning, variadic NULLs and error precedence. These results
require supplied callers and leave definition-only coverage unchanged.
