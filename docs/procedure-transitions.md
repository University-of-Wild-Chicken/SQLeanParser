# Procedure calls, SQL bodies and routine removal

The [Lean checker](../SQLean/CallContract/Transitions.lean) supplies conditional
decisions for routine statements when the caller supplies `{"tables":[]}`,
optionally with `"rawModeVariables":[]`. The `procedureTransition` field
records the selected signatures, slots or deletion graph. `externalConditions`
states the catalog, authority and execution assumptions. The earlier
`staticContract` still identifies the required inputs. A nonempty table
list, explicit registry or additional catalog fields disable this projection.
Omitting the snapshot uses the separate initial-catalog rules.

## CALL

```sql
CALL ptest10(b => 8, c => 2, a => 0);
CALL ptest6b(1.1, NULL, NULL);
CALL ptest9(1/0);
CALL ptest9(1./0.);
```

The first call assumes `public.ptest10(OUT a integer, IN b integer, IN c integer)`.
Its zero-based slot list is `[1,2,0]`. The result has one nullable integer
column named `a`. The second call binds `anyelement` to `numeric` and
returns `numeric` and `numeric[]` in declaration order.

The last two calls assume a single integer OUT parameter. PostgreSQL
type-checks the expression even though it does not evaluate that OUT
argument. Integer division binds successfully. Numeric division has no
implicit conversion to integer, so lookup fails with `42883`.

The declaration inventory records parameter names, modes, integer defaults,
and procedure, function or aggregate kind. The search path is stock
`pg_catalog` followed by `public`. A procedure must be the sole candidate,
and a stock function or aggregate must match its exact signature.
`Call.slots` proves that all supplied positions exist, all omitted positions
have defaults, and only variadic positions may repeat. The absent
`nonexistent()` witness produces `42883`. The function calls `random()`
and `version()` and the aggregate `sum(integer)` produce `42809`.

This projection covers the displayed interfaces and a limited expression
grammar. It leaves competing overloads, other type conversions, unresolved
polymorphism and arbitrary declarations to the explicit registry or a
future extension. It makes no prediction about procedure execution.

## Quoted SQL bodies

A procedure body can name an argument or refer to it by ordinal. The
existing SQL body checker receives a checked registry with the chosen
callee. For `ptest3(y text)`, both `CALL ptest1(y)` and `CALL ptest1($1)`
refer to slot 1. In `ptest4b(INOUT b int, INOUT a int)`, `CALL ptest4a(a,b)`
uses slots 2 and 1. Its callee has output parameters, which PostgreSQL
prohibits in a SQL routine's CALL with `0A000`. These decisions assume
`check_function_bodies` is enabled and a namespace available for creation.

## DROP

The compact removal projection resolves argument OIDs, distinguishes
ordinary functions and procedures, checks ownership, then follows the
dependency graph. Application OIDs are local identifiers. Named domain
witnesses use integer as their base, and `hstore[]` resolves through the
extension type's implicit array. The temporary namespace stands for the
actor's own temporary schema. The witnessed routine has no dependents or
extension membership. A matching `IF EXISTS` absence witness leaves the
catalog unchanged. `Drop.survives` characterizes exactly which projected
objects remain after either outcome.

## PostgreSQL 16.15 replay

The [replay gate](../scripts/check_procedure_transitions_cli.py) pins the
source and canonical SQL, typed trees, previous reports and native observations.
It uses a private cluster and rolls back every spelling. It compares live
`pg_proc` signatures and Parse/Describe output, creates the two SQL bodies
with validation enabled, and verifies `pg_depend` and deletion effects.
The tested CALL statements and the routine fixtures are never invoked.

| Previously unsupported upstream inputs | Valid | Invalid |
| --- | ---: | ---: |
| 41 calls | 36 | 5 |
| 2 quoted SQL procedure bodies | 1 | 1 |
| 48 routine removals, including 3 guarded skips | 48 | 0 |
| **91 total** | **85** | **6** |

The gate also exercises five new argument combinations, explicit registries
and richer snapshot boundaries. Run it against a local PostgreSQL 16.15
installation with the hstore extension available.

```sh
python3 scripts/check_procedure_transitions_cli.py --local-bin /usr/lib/postgresql/16/bin
```
