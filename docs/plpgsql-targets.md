# Positional PL/pgSQL functions in a SELECT target

Use the installed declaration as parser input. Supply the calling query in
`routineNamedCall` together with an empty table catalog. For example, this
function assigns two output variables in order.

```sql
CREATE FUNCTION duplic(i anyelement, OUT j anyelement, OUT k anyarray)
LANGUAGE plpgsql AS 'BEGIN j := i; k := ARRAY[j,j]; RETURN; END';
```

```json
{"tables":[],"routineNamedCall":"SELECT public.duplic(NULL::integer) AS item"}
```

The SELECT list has a single column named `item` of type `record`.
Its fields are `j integer` and `k integer[]`. The result contains a
NULL integer and a present array containing two NULLs. Calling the
function [in FROM](plpgsql-range.md) exposes two separate columns.

## Interpreting a result

The caller supplies the only installed candidate in the named schema,
with stock PostgreSQL 16.15 types, casts, operators and constructors.
An unqualified declaration belongs to public. The [body certificate](../SQLean/PLpgSQL/PolymorphicEntry.lean)
checks the declaration and program. This judgment assumes installation
and leaves the creation catalog separate.

1. [Argument binding](../SQLean/RoutineContract/NamedArguments.lean)
   checks a single qualified call with positional literals. Pure OUT
   parameters have no argument positions. A bare NULL alone supplies no
   concrete OID for `anyenum`, so candidate lookup fails with `42883`.
2. [Projection](../SQLean/RoutineContract/TargetCall.lean) records the
   target name, type and fields in `selectedCall`. A scalar result
   requires its OID at parse time. A record can be described before
   its individual fields are known.
3. [PL/pgSQL entry](../SQLean/PLpgSQL/TargetCall.lean) checks the
   input width and nullness bits against the original AST. A STRICT
   function receiving a NULL argument skips its body and contributes
   one NULL target. An array of NULLs still counts as a present argument.
4. The `plpgsql-body` verdict concerns static validity for the chosen
   input types. A missing operator inside an entered program can still
   fail with `42883`. The separate `plpgsqlTarget` evidence records
   `strict-bypass`, `output-resolution`, `body-entry` or a predicted
   `body-execution` failure. Entry alone makes no claim about values or
   successful execution.

For example, passing `NULL::integer[]` to `duplic` would require an array
whose elements are themselves arrays. PostgreSQL describes a record but
fails when it tries to specialize the OUT variables. The checker reports
`fields: null` and `42704` at output resolution. Declaring the function
STRICT instead would return a NULL record without needing those fields.
A present array still reaches the missing field type. This exception to
field specialization applies only to positional record targets.

## Value errors after static checking

[Numeric array assignments](../SQLean/PLpgSQL/Spec.lean) admit all
directions among smallint, integer, bigint, numeric, real and double
precision. Element conversion can fail for an out-of-range value.
For smallint plus an integer constant, PostgreSQL first computes the sum
in integer and then narrows the result. The theorem `smallIntOverflow`
relates these two checks to the effective smallint bound. For paired
sums an overflow in either component produces the same SQLSTATE.

An entered, statically certified target can have a separate execution
failure of `22003` for integer overflow or `22000` for an append or prepend
into a matrix. A conditional append requires the actual first upper
bound to be below the size argument. A NULL size cannot select that arm.
The checker does not simulate arbitrary inputs, privileges, side effects,
custom types or resource exhaustion. Unknown expressions, additional
query clauses and conflicting schema inputs remain deferred.

## PostgreSQL 16.15 comparisons

The [paired test](../scripts/check_plpgsql_targets_cli.py) checks 555
distinct declaration and query pairs on 18 pinned upstream declarations
and five more on a STRICT record function. The previous binary deferred
all 560 calls. Each original and canonical declaration is compared using
both assurance modes. Native Parse and Describe checks the target shape
before a separate execution in a rollback transaction.

| Native observation | Cases | Static judgment |
| --- | ---: | --- |
| Successful execution | 298 | Valid |
| Overflow or matrix push after body checking | 12 | Valid with separate execution error |
| Caller lookup or argument resolution | 211 | Invalid |
| Missing array type during OUT resolution | 6 | Invalid |
| Missing operator in the chosen body | 33 | Invalid |

The test also checks 36 concrete numeric array return declarations.
The previous binary accepted 21 and deferred 15 narrowing assignments.
All 36 are now statically valid. Fifteen other contexts guard the
unsupported boundary. [Lean tests](../Tests/PLpgSQLTarget.lean) check
the projections, strictness, coercion and phase distinctions. These
supplied invocations are separate from the fresh-catalog source counts.
