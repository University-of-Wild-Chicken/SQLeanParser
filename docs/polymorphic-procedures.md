# Positional CALL for PostgreSQL 16 SQL procedures

Use the installed procedure declaration as the SQL input. Supply a
schema-qualified CALL in the `routineNamedCall` field.

```sql
CREATE PROCEDURE ptest6b(a anyelement, OUT b anyelement, OUT c anyarray)
LANGUAGE SQL AS $$ SELECT $1, ARRAY[$1] $$;
```

```json
{"tables":[],"routineNamedCall":"CALL public.ptest6b(NULL, NULL, ARRAY[2])"}
```

The typed array in the last placeholder determines the integer type
of the first two arguments. PostgreSQL sends only the first NULL to
the body as `$1`. The other two positions identify the result columns.
The additional `procedureCall` evidence for this binding is

```json
{
  "slotTypes": ["integer", "integer", "integer[]"],
  "slotNulls": [true, true, false],
  "bodyPositions": [0],
  "resultPositions": [1, 2],
  "fields": [{"name":"b","type":"integer"},{"name":"c","type":"integer[]"}]
}
```

## Binding and body checks

The [caller parser](../SQLean/RoutineContract/NamedArguments.lean)
checks a single ordinary CALL. It considers all written argument types
at lookup, including typed NULLs in OUT positions. Omitted inputs
use declaration defaults after candidate selection. A bare string
needs a resolved text or unmodified varchar target at its own declaration
position, even when that position is a pure OUT placeholder.

The [slot certificate](../SQLean/RoutineContract/ProcedureSlots.lean)
proves that completed positions retain their declaration indices and
modes in order, with each position used once. IN parameters feed only
the body. OUT parameters contribute only to the result. INOUT parameters
occur in both projections. Empty output lists are valid. For a variadic
procedure without pure OUT parameters, the checker can take an explicit
VARIADIC array or pack a nonempty positional tail. A packed tail of NULL
elements is a non-NULL array. The reported indices refer to declaration
slots after packing and default insertion.

The `namedCall` field records the binding stage, the input types and
the input NULL flags. A successful binding determines a unique output
descriptor. The SQL body can still fail after binding. For example,
`SELECT $1, 1` cannot return two Boolean INOUT values because the
integer literal cannot be assigned to the second output. This yields
`42P13` with the resolved descriptor. Lookup and argument failures
carry no procedure descriptor.

This contract assumes a single installed procedure in its schema,
defaulting to public for an unqualified declaration. It uses stock
PostgreSQL 16.15 types, casts and range constructors. Competing
overloads, unverified input conversions, user-defined types, and
variadic signatures with pure OUT slots need additional evidence.
Invocation checks concern static binding and the specialized SQL
body. Privileges, data-dependent execution errors and returned values
remain external.

## Native comparisons

The [PostgreSQL 16.15 replay](../scripts/check_polymorphic_procedures_cli.py)
pins the declaration and call pairs and the server observations. Each
pair uses the original and canonical declaration in separate transactions
and compares both assurance tiers. A pair counts once. The previous
checker deferred all 1,741 pairs in this supplied-call context.

| SQLSTATE | Four upstream procedures | Twelve additional procedures |
| --- | ---: | ---: |
| 00000 | 467 | 277 |
| 42883 | 295 | 488 |
| 42804 | 6 | 34 |
| 42704 | 5 | 19 |
| 42P13 | 149 | 0 |
| 54023 | 1 | 0 |
| Total | 923 | 818 |

The [Lean examples](../Tests/ProcedureSlots.lean) include leading OUT
parameters, inferred NULLs, conflicting defaults, and explicit and
expanded variadic inputs. These invocation results leave the status of
a declaration with no supplied call unchanged.
