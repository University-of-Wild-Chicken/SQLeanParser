# Conditional descriptors for functions in FROM

A function in FROM can supply one column, a fixed row or a record with
a layout specified by the caller. Consider this query.

```sql
SELECT * FROM public.test_regex('a','a','') WITH ORDINALITY AS z(m,k);
```

With `{"tables":[]}`, the public parser returns the required binding
under `staticContract.binding`. It fits directly in the `tableFunctions`
array of a supplied catalog.

```json
{
  "schema": "public",
  "exposeUnqualified": true,
  "name": "test_regex",
  "inputs": ["TEXT", "TEXT", "TEXT"],
  "result": {"kind": "scalar", "type": "TEXT[]"}
}
```

The result has a nullable `text[]` column named `m` with the default
collation and a non-null `bigint` column named `k`. The contract names
the provider and records that the function returns a set. The earlier
[application requirements](select-obligations.md) remain available in
`application`. In a fresh PostgreSQL database the same query fails
with `42883` because the test module is absent.

## What the certificate covers

The [Lean rule](../SQLean/SelectContract/RangeProjection.lean) applies
after a `table_function_descriptor` deferral. It requires an explicit
empty table list, optionally accompanied by an empty `rawModeVariables`
list. Supplying an actual function inventory disables the rule.

For a single positional call in FROM, including a single member of
ROWS FROM, the rule checks the arguments and filters the visible
declarations by name and compatible input types. It requires exactly
one candidate. The ordinary SELECT descriptor checker then validates
the whole query using that declaration. This checks the call site's
record layout, ordinality, aliases, column references and final output.
For example, the following record declaration supplies both column
types and an explicit collation.

```sql
SELECT * FROM dblink('a', false) AS d(n integer, s text COLLATE "C");
```

`Certificate.transfer` preserves the output judgment for the projected
inventory of any catalog that supplies the same unique candidate.
`Certificate.excludesMissing` rules out that premise when the declaration
is absent. The `sqlean-pg16-range-projection-v0.1` contract requires the
reported function, result shape and set property, unshadowed resolution,
and stock PostgreSQL 16.15 dependencies. Permissions, contents of
embedded strings, external connections and execution remain open.

## Native comparison

The [differential check](../scripts/check_range_projection_cli.py)
covers all 1,199 previously deferred SELECTs in this group, in original
and canonical form. It compares 980 against installed declarations in
PostgreSQL 16.15. Parse and Describe establish column names. Temporary
views in rolled-back transactions provide type OIDs, modifiers,
collations and dependencies on the selected functions. The check
never reads the views or runs the corpus queries.

| Provider | Conditional results |
| --- | ---: |
| test_regex | 659 |
| check_estimated_rows from stats_ext.sql | 155 |
| test_predtest | 74 |
| tablefunc | 37 |
| dblink | 28 |
| pg_buffercache | 6 |
| pageinspect | 5 |
| postgres_fdw | 5 |
| pgstattuple | 5 |
| xml2 | 3 |

All 977 results agree with an independent replay using a supplied
inventory reconstructed from the live catalog. The original rule deferred
three of the 980 comparisons and left 219 other statements outside that
comparison. The [range actions](range-actions.md) gate now checks 188
of these 222 cases, including the two `name` to `text` conversions.
The projection gate verifies those decisions before reconstructing the
earlier reports. The remaining 34 cases retain their prior obligations.
The original corpus exercises 32 of the 36 registered signatures. Fifteen
additional controls cover the remaining four signatures and rejection
cases. A supplied declaration with a different result type takes
precedence over the conditional rule.

```sh
python3 scripts/check_range_projection_cli.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" \
  --report-json .lake/range-projection.json
```

Pass `--baseline` with the previous parser to reproduce the earlier
application obligations with the same native observations. For the
checkpoint with the 977 projections already available, use
`--before-actions` instead.
