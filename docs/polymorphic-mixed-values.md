# Mixed NULL inputs to polymorphic SQL functions

When a caller reads several VALUES rows, a common type belongs to the
column. A NULL flag belongs to an individual cell. This distinction
matters even for a single SELECT target.

Consider the upstream SQL declaration

```sql
CREATE FUNCTION sum3(anyelement,anyelement,anyelement) RETURNS anyelement
AS 'select $1+$2+$3' LANGUAGE SQL STRICT;
```

and the following caller in the schema input.

```json
{
  "tables": [],
  "routineNamedCall": "SELECT public.sum3(v.a,b,v.a) AS result FROM (VALUES (NULL,1),(2,NULL),(3,4)) AS v(a,b)"
}
```

Both columns have type integer. The body can run only for the last
row. The first row uses the same NULL cell twice. Recording which
columns ever contain NULL would lose this information.

| Row index | Input NULL flags in declaration order | On call | Native result |
| ---: | --- | --- | --- |
| 0 | true, false, true | returnNull | NULL |
| 1 | false, true, false | returnNull | NULL |
| 2 | false, false, false | enterBody | 10 |

The result reports `namedCall.rowBindings` in written VALUES order.
An entry contains the zero-based row index, `nullInputs` in declaration
order and `onCall`. For a strict set-returning function a NULL argument
means `returnEmptySet`. In a variadic call, expanded elements form a
non-NULL array, even when all the elements are NULL. An explicit VARIADIC
array keeps its own NULL flag. The [uniform rule](polymorphic-values.md)
retains one `nullInputs` vector when every referenced column is uniform.

## Derivation

* [Column.atRow](../SQLean/RoutineContract/ValuesArguments.lean) relates
  each flag to the literal at the same position in the input column.
  [Call.typed](../SQLean/RoutineContract/NamedArguments.lean) gives a
  common row index for all argument references in that call.
* [Batch.covers and Batch.once](../SQLean/RoutineContract/MixedValues.lean)
  give one binding attempt for every input row. `Batch.bound` derives the
  same input types and an individual strictness action for each bound
  row. The checker verifies the shared outcome even when lookup fails.
* `Batch.enter_iff` allows a single specialized body check whenever
  at least one row would enter. With all calls skipped, the existing
  scalar planning check still applies. For example, replacing the two
  integer input columns with Boolean columns in
  `(VALUES (NULL,true),(false,NULL)) AS v(a,b)` makes the SELECT
  above fail with 42883 during planning. PostgreSQL inspects the addition
  operator before STRICT can skip either call. A direct NULL argument
  in `public.sum3(v.a,b,NULL)` allows constant folding.

The report describes static validity and strictness if planning succeeds.
Execution errors, planner decisions beyond the modeled stock profile, and
output ordering remain external. The source must be one aliased derived
VALUES relation with complete column names, admitted literal cells and
one SELECT target. An arbitrary expression, join or predicate still
requires separate analysis.

## PostgreSQL 16.15 replay

The [comparison](../scripts/check_polymorphic_mixed_values_cli.py)
uses 193 caller and declaration pairs across 82 distinct upstream SQL
function declarations. It replays both spellings and both assurance
tiers. It checks native relation and result descriptors, per-row flags,
strict dispatch, planner controls and first errors. All 193 calls were
previously deferred.

| Native outcome | Pairs |
| --- | ---: |
| Accepted | 174 |
| Missing column (42703) | 3 |
| Missing qualifier (42P01) | 3 |
| Incompatible column types (42804) | 3 |
| Routine lookup or body operator (42883) | 10 |

The [Lean tests](../Tests/MixedValues.lean) include reordered and repeated
arguments, common-type promotion, scalar and set results, variadic packing
and a missing reference after a mixed column. These are supplied caller
judgments. Definition-only polymorphic inputs still need type bindings.

