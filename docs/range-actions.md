# Conditional analysis of functions in FROM

The `sqlean-pg16-range-actions-v0.1` profile checks functions that supply
rows to a SELECT. For example, a function that accepts two integers and
returns rows with `i integer` and `s bigint` can take an argument from a
preceding VALUES source.

```sql
SELECT * FROM (VALUES (3),(4)) AS u(v),
    LATERAL rngfunc_sql(v+2,9) AS f(x,y);
```

Under that declaration the result columns are `v`, `x` and `y` with types
`int32`, `int32` and `bigint`. PostgreSQL needs the declaration to analyze
this query. The compact input `{"tables":[]}` by itself supplies no such
function. The report gives the declaration in `staticContract.bindings`
and retains the earlier [application obligation](select-obligations.md)
in `application`.

## Scope and evidence

The [Lean checker](../SQLean/SelectContract/RangeActions.lean) runs only
after an unresolved `table_function_descriptor` and the earlier
[range projection](range-projection.md). An optional empty
`rawModeVariables` list is allowed. Any other catalog input, including
a supplied `tableFunctions` inventory, takes precedence.

* `inputs` lists the required formal argument types. `effectiveInputs`
  describes the argument types used by the descriptor checker after
  validating the call's input actions. The two can differ for conversions,
  omitted defaults and polymorphic parameters. Effective inputs are
  specific to the call site.
* Fixed declarations include scalar results, named row layouts, OUT
  names and anonymous RECORD. The latter needs a column definition list.
  The checker follows individual ROWS FROM members, WITH ORDINALITY,
  aliases, joins and lateral arguments through the SELECT judgment.
* The rules link arrays to elements and PostgreSQL's built-in ranges to
  subtypes and multiranges. Compatible numeric inputs cover integer,
  bigint and numeric. The older polymorphic family requires exact type
  identity between an element and the element of its array.
* Extension calls include `hstore` inputs and hexadecimal `pg_lsn`
  literals. For `regclass`, the named relation in the binding must be
  visible. The native check supplies visible sequences and keeps the
  ordinary table inventory empty. Omitting the sequence can change a
  successful analysis to `42P01`. Whether a sequence is a usable target
  during execution is outside this contract.

`Success.transfer` transports the checked descriptor to a projection
containing all required bindings. `Success.excludesMissing` rules out
that projection if an action is absent. When the candidate inventory is
closed as stipulated, `Rejection.excludes` shows that a failed type,
arity or RECORD requirement contradicts the modeled admissibility
condition. The report gives the failed candidate and constraint. For
example, `SELECT * FROM array_to_set(ARRAY[7,8])` requires a column
definition list under the declaration `array_to_set(anyarray) RETURNS
SETOF record`.

The conditions apply separately to each statement. The regression
sources can redefine a function between identical queries. The gate
chooses one explicit declaration for each such comparison, including
the `anyctest`, `dfunc` and `duplic` variants. Other declarations can
change the result. The checker assumes the stated PostgreSQL 16.15
bindings, type relationships, casts and search path. Execution, routine
bodies, privileges, remote SQL and returned rows are outside this check.

## Native replay

The [gate](../scripts/check_range_actions_cli.py) pins both SQL spellings,
typed trees and prior reports for all 222 compact SELECT statements
deferred at this diagnostic after the original projections.

| Outcome under the stated declarations | Statements |
| --- | ---: |
| Valid, with a checked output descriptor | 177 |
| Incompatible arguments or arity, `42883` | 9 |
| Missing RECORD column definition list, `42601` | 2 |
| Earlier obligation retained | 34 |

Before installation all 188 newly decided queries fail PostgreSQL Parse
with `42883`. The second replay installs eight extensions and independent
declarations with inert bodies for regression routines. The gate checks
both spellings against PostgreSQL 16.15 using Parse and Describe. Temporary
view metadata verifies function identities, output names, types, type
modifiers and collations without reading any rows. Successful cases use
107 distinct declared signatures. The Lean nullable flags are pinned in
the reports. PostgreSQL Describe supplies no nullability verdict.
The 22 additional controls include alternative aliases, malformed inputs,
incompatible descriptors and supplied catalog overrides.

Remaining cases include a second nested dblink source, nonstandard
record types, additional polymorphic inputs, grouping and expressions
outside the supported projection rules.

```sh
python3 scripts/check_range_actions_cli.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" \
  --report-json .lake/range-actions.json
```

Use `--baseline` with the preceding parser to reproduce the 222 prior
reports against the same native checks.
