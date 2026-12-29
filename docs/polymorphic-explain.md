# Planning polymorphic SQL table functions in PostgreSQL 16.15

The same statement occurs at [line 545](../fixtures/statement_families/sources/postgres/src/test/regress/sql/rangefuncs.sql#L545)
and [line 558](../fixtures/statement_families/sources/postgres/src/test/regress/sql/rangefuncs.sql#L558)
of `rangefuncs.sql`.

```sql
explain (verbose, costs off)
  select * from array_to_set(array['one', 'two']) as t(f1 numeric(4,2),f2 text);
```

The first definition of `array_to_set` is strict and immutable. The
replacement is immutable and accepts null inputs. Both produce a
`QUERY PLAN` column of type `text`. PostgreSQL keeps a function scan in
the first case and considers the SQL body for inlining in the second.
Changing `numeric(4,2)` to `point` exposes the difference. The strict
plan succeeds. The non-strict plan fails with `42P13` because the
integer subscript cannot supply a point field. Adding `WITH ORDINALITY`
to a single-member `ROWS FROM` blocks that inline check.

## Using the contract

Pass the installed SQL function definition as the input to `--assurance
contract`, `--assurance checked` or `--postgres-typed`. For example, use
the [replacement definition](../fixtures/statement_families/sources/postgres/src/test/regress/sql/rangefuncs.sql#L550)
with the following `--schema` file.

```json
{
  "tables": [],
  "routineNamedCall": "EXPLAIN (VERBOSE, COSTS OFF) SELECT * FROM array_to_set(ARRAY['one','two']) AS t(f1 numeric(4,2),f2 text)",
  "routineRegistry": {
    "searchPath": ["public"],
    "definitions": [
      "CREATE OR REPLACE FUNCTION public.array_to_set(anyarray) RETURNS SETOF record AS $$ SELECT i AS \"index\", $1[i] AS \"value\" FROM generate_subscripts($1, 1) i $$ LANGUAGE SQL IMMUTABLE"
    ]
  }
}
```

For a schema-qualified call the registry can be omitted under the
existing single-candidate assumption. For unqualified calls the registry
must be complete, contain the same public definition and avoid stock
name collisions. PostgreSQL's stock `pg_catalog` precedes `public`.

[PolymorphicExplain.lean](../SQLean/RoutineContract/PolymorphicExplain.lean)
checks the outer statement and round-trips the child query through the
typed parser. It records the following stages in order.

1. Resolve arguments and input conversions, then bind the range
   descriptor. `recordCall` separates the supplied record from columns
   visible after aliases and ordinality. `declaredRange` derives the
   visible columns for scalar or declared table results.
2. Derive the ordered `explainChild.columns` in that namespace, including
   wildcard expansion. An unknown target can fail before invalid
   instrumentation options are considered.
3. Decode EXPLAIN options and check dependencies. For example,
   `TIMING` with analysis disabled precedes any inline result error.
4. Check whether the planner can inspect the SQL body. A strict,
   volatile, security-definer or locally configured function, or an
   ordinal scan, bypasses this check. A checked body must specialize at
   the selected input types. A refutation carries the typed projection
   and failed record assignment or an incompatible field witness.
5. On success `routineExplain.columns` contains one non-null
   `QUERY PLAN` column. Its type is `json` for JSON, `xml` for XML and
   `text` for text or YAML. `inlineCheck` reports whether the body type
   check was reached. It makes no promise about the final physical plan.

The model covers a simple projected SELECT over one SQL set-returning
function with supported literal arguments, arrays and stock constructors.
Each argument has a literal derivation. Defaults, variadic expansion,
volatile argument expressions, subplans, joins, filters, aggregates and
successful ANALYZE requests are outside this profile. Errors established
before execution may still be reported. The contract assumes permission
to execute, the stock planner without hooks and the stock type and cast
catalog. It checks static validity only. Constant-folding failures,
resource limits and run-time row conversion are outside its claims.

## Matched native replay

```sh
python3 scripts/check_polymorphic_explain_cli.py --binary .lake/build/bin/sqlean --local-bin "$PG_BIN"
```

Use the same command with `--baseline` and the preceding binary for the
paired unsupported check. The script starts a private PostgreSQL 16.15
cluster. It prepares and describes the child through libpq before
planning, preserving names and type modifiers. It then independently
runs EXPLAIN, compares both source and canonical definitions in rolled-back
transactions and checks both assurance tiers. The two original calls
also check the native scan target. Timing and other variable plan
measurements are excluded from the observation digest.

The replay covers 211 definition/caller pairs across seven upstream SQL
definitions and 136 distinct caller texts. Two pairs use the unchanged
upstream EXPLAIN statements. The remaining 209 are probes, including
calls on `unnest1`, `unnest2`, `double_append`, `mr_table_succeed` and
`table_succeed`. All 211 pairs were unsupported in the preceding binary.

| PostgreSQL outcome | Pairs |
| --- | ---: |
| Child analysis rejected | 61 |
| Option validation rejected | 32 |
| Inline result assignment rejected | 21 |
| Plan accepted | 97 |

The 97 plans expose 62 text, 24 JSON and 11 XML descriptors. Eleven
additional controls must stay unsupported. These counts measure the
specified caller cohort under isolated installations.
