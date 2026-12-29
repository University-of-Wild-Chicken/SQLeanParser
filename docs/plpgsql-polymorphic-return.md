# PL/pgSQL returns over resolved argument types

A polymorphic function can have a valid body for every allowed argument
type, even when no concrete return type has been chosen. For example,
the following function reads one array slot.

```sql
CREATE FUNCTION pick(x anyarray) RETURNS anyelement
LANGUAGE plpgsql AS $$ BEGIN RETURN x[1]; END $$;
```

| Input | Result of an entered body |
| --- | --- |
| `'[0:1]={3,8}'::integer[]` | `8` |
| `'[2:3]={3,8}'::integer[]` | SQL NULL of type integer |
| `ARRAY[[1,2],[3,4]]` | SQL NULL of type integer |
| `ARRAY[ROW(12,'x')::pair]` | The first composite value of type `pair`, given the two-column type below |
| `NULL::text[]` | SQL NULL of type text |

The composite example uses `CREATE TYPE pair AS (a int, b text)`.
A single scalar index on a multidimensional array returns NULL.
An unindexed return preserves the entire array including dimensions,
lower bounds and NULL cells.

## Scope

With `{"tables":[]}`, the contract reports `valid` for the body above.
The checked tier reports `checked`. Both return `polymorphicReturn` with
`scope` set to `all-resolved-calls`, the symbolic input and result shapes,
the strictness flag and the operation `["index",1,1]`. Its first number
is the one-based argument slot and the second is the written index.
A direct read has operation `["input",k]`. A Boolean literal has operation
`["boolean",value]`.

The judgment concerns an installed function after successful argument
evaluation, selection of the two polymorphic families, any compatible
type coercions and successful PL/pgSQL argument compilation. The
handler can reject anonymous `record[]` inputs with `0A000` before the
program starts. For example, reading the first of two `anycompatible`
arguments supplied as integer and bigint yields bigint. Some combinations
cannot select the function. An `int4range` with a numeric array fails
resolution for the upstream range example with `42883`. That call never
enters the function. A strict function with a SQL NULL argument skips
the body and returns NULL. A present composite whose fields are all NULL
still counts as present.

Registration retains its own `plpgsql-creation` judgment. The symbolic
body result supplies no concrete descriptor, execution receipt or
claim that a particular call exists. Supplying an invocation uses the
existing concrete checks. The proof assumes stock unshadowed PostgreSQL
16.15 types and array subscripting, ordinary values and sufficient
resources. It excludes custom subscripting handlers, additional
statements, casts in the return expression, and arithmetic.

## Proof and replay

The [Lean checker](../SQLean/PLpgSQL/PolymorphicReturn.lean) retains the
[polymorphic signature witness](../SQLean/PLpgSQL/PolymorphicEntry.lean)
and requires one scalar RETURN. `Read.typed` proves the selected expression
has the declared shape under every represented type binding. A read
selects the declared slot by name or position, and a subscript preserves
the family of its input. `Witness.valid` combines type preservation with
total evaluation for each typed frame. `Witness.exact` distinguishes
strict bypass from an entered return. The array lemmas prove the
one-dimensional offset rule and the NULL outcome at all other ranks.

Four of the original 18 upstream polymorphic PL/pgSQL declarations now
have this proof. They are the indexed return at `plpgsql.sql` line 1584,
the array and compatible range identities at lines 1595 and 1647, and
the strict Boolean constant at `updatable_views.sql` line 1202.
Seven further definitions have [constructor proofs](plpgsql-polymorphic-construction.md).
One notice and two ordinary-array constructors have separate
[proofs with explicit scope](plpgsql-polymorphic-projection.md).
Four definitions still require caller evidence for a body decision.
The original concrete comparison checks all 18 declarations, and the additional replay
still checks 39 wider or mixed argument vectors.

The [native comparison](../scripts/check_plpgsql_polymorphic_return_cli.py)
checks both spellings of these four declarations and six additional
definitions. It compares 178 successful calls with direct expressions
using PostgreSQL's result type and textual value, and checks two rejected
calls at resolution. Inputs include ranks zero through six, nondefault
lower bounds, composites, domains, enums, vector types, mixed numeric
widths and NULL values. Six further controls check that a different
body, family or index expression cannot inherit the proof.
