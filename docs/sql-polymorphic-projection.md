# Polymorphic SQL bodies over resolved argument frames

A quoted SQL body can have a unique, correctly typed result for every
admissible caller even when the input types of a particular call are
unknown. For example, consider this declaration.

```sql
CREATE FUNCTION sql_if(bool, anyelement, anyelement) RETURNS anyelement
  AS $$ SELECT CASE WHEN $1 THEN $2 ELSE $3 END $$ LANGUAGE sql;
```

The SELECT forwards the second input only when the condition is true.
False and SQL NULL both select the third input. The selected cell can
itself be NULL. Both arms and the result share one declared type.

With `{"tables":[]}` supplied, the body is `valid` at the contract level
and `checked` at the executable level. The `polymorphicProjection` field
contains the following information.

```json
{
  "scope": "all-admissible-frames",
  "inputs": ["boolean", "anyelement", "anyelement"],
  "outputs": ["anyelement"],
  "operations": ["case:1,2,3"],
  "procedure": false,
  "discarded": false,
  "setReturning": false,
  "strict": false
}
```

Positions start at one and count IN, INOUT and packed VARIADIC slots.
The nested `invocationAssurance` preserves the earlier unresolved
caller report and its `staticContract`. No particular call, concrete
result type or registration success follows. The initial database
profile retains its separate creation and invocation reports. Providing
an argument vector still invokes the concrete checker.

## Scope of the proof

The function or procedure must already be installed. Argument evaluation,
common type coercions, default substitution, variadic packing and SQL
handler type checks must succeed. The rule assumes stock literal types
and compatible collations. For example, an untyped NULL alone cannot
determine `anyelement`. PostgreSQL can also reject an anonymous record
array with `42P13` during SQL function initialization. Both failures
precede an admissible body frame.

[The Lean certificate](../SQLean/RoutineContract/SQLPolymorphicProjection.lean)
requires the typed source and a single SELECT without a FROM clause.
It admits direct named and positional reads, a Boolean CASE choosing
two cells of the same type, a typed text literal and an integer NULL.
It also handles INOUT and OUT positions, table results and a procedure
discarding its internal projection. A missing argument with a literal
default has its default value in the frame. Passing NULL explicitly
preserves NULL.

`Witness.project` proves that the entered SELECT has a unique row,
that every cell comes from a typed input or a supported literal, and
that the visible result types agree in order under every substitution
of declared types. This includes repeated reads of the same slot.
`Certificate.projectedShapes` proves that each reported output shape
matches the corresponding visible cell.
`Call.hasNull` connects the input flags with actual NULL cells.
`Witness.functionAction` proves agreement with the strict-call rule.
A strict call with a NULL input returns NULL for a scalar function and
no rows for a set-returning function. `Witness.procedureAction` rules out
that bypass for a procedure. A [separate rule](sql-polymorphic-containers.md)
covers array construction, subscript reads and range operations.

## Comparison with PostgreSQL 16.15

Of the [434 SQL declarations](sql-declaration-exclusions.md) under the
explicit empty table list, 21 previously conditional occurrences now
have a body decision. Sixteen are direct projections. Two use CASE,
two include a text literal and one discards a typed NULL. All 90
polymorphic declarations retain their individual caller obligations,
including 31 covered by the array and range rule, 22 checked under
[stock operator profiles](sql-polymorphic-operators.md) and 16 with
[array edits, text conversions or indexed records](sql-polymorphic-frames.md).

Run the [differential check](../scripts/check_sql_polymorphic_projection_cli.py)
with `--local-bin /path/to/postgresql-16.15/bin`. The `PROJECTED` mapping
gives the zero-based source indices and expected operations. The gate
checks both assurance tiers and both spellings, compares native result
OIDs and cell bytes with direct expressions, and tests 111 successful
calls to the pinned declarations plus eight calls to two strict test
functions per spelling. Three more calls per spelling check binding and
handler refusals. Eleven controls cover missing inputs, incompatible
types, richer catalogs and concrete calls. To check the previous
unsupported responses use `--baseline --binary /path/to/prior`.
