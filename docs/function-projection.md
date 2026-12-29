# Scalar calls to PostgreSQL extensions

A query can have a known result shape once its extension bindings are
specified. Consider this expression.

```sql
SELECT earth_distance(ll_to_earth(0,0), ll_to_earth(0,1))::numeric(20,5);
```

A fresh database rejects the statement with `42883`. With `cube` and
`earthdistance` installed in `public`, PostgreSQL selects two calls to
`ll_to_earth(float8, float8)` and then `earth_distance(earth, earth)`.
The integer inputs coerce to double precision. The two inner calls
return the `earth` domain and the outer call returns double precision.
The cast gives the output column its `numeric(20,5)` modifier and keeps
its label `earth_distance`.

## Scope of the conditional result

With `{"tables":[]}` and optionally an empty `rawModeVariables` list, the
`sqlean-pg16-function-projection-v0.1` profile can derive a conditional
descriptor for a closed SELECT list. The original diagnostic must be
`function_signature`. The checker requires an extension call in every
projected expression. A FROM clause, additional catalog fields, named
arguments, subqueries and explicit function qualification are outside
this rule.

The `staticContract.bindings` array lists children before parents. Each
entry records the provider, function or operator name, actual input
types, selected argument types and result using native `pg_type` names.
For example, `_text` denotes `text[]`. The output lists SQL type
names, aliases or inferred labels and collations in projection order.
An `earth` result retains its domain identity in a view even though
the wire protocol reports its base type `cube`. Nullable flags are
conservative. The earlier application obligations remain available in
`application` when present.

The search path must resolve the listed signatures and dependencies in
stock PostgreSQL 16.15 with `pg_catalog` followed by `public`. In
particular, a different function with the same name can change the
descriptor. The checker tests each input conversion in its modeled
subset. For example, it distinguishes a text argument from a string
literal that can be converted to an `ltree` path, a point or an array.
Unmodeled conversions defer. Execution, privileges and function effects
remain external, including any SQL inside a string argument to `dblink`.

## Lean evidence

The [projection contract](../SQLean/SelectContract/FunctionProjection.lean)
selects one signature from the supported candidates at each site.
`Use.registered` proves membership, kind, arity and compatibility at
every argument position. `Use.deterministic` proves agreement on the
selected signature for identical requests. `reference_matches` provides
a resolver that satisfies every recorded use. For a concrete resolution,
`analysis_iff` characterizes the exact result and the required bindings.
`agreement` transports the result between resolvers that agree at those
sites. `excludes` proves that a mismatched binding precludes this
derivation. Other profiles can still analyze a different overload.

## PostgreSQL comparison

The [native replay](../scripts/check_function_projection_cli.py) covers
345 previously deferred statements in source and canonical form.
All 345 fail at lookup in a fresh cluster and succeed at analysis with
eleven extensions installed. The gate checks 389 columns and 698
function or operator occurrences covering 78 distinct signatures.
It compares Parse and Describe metadata with temporary view attributes
and checks expression OIDs in the view rules against `pg_proc`,
`pg_operator` and extension membership. Neither spelling of the input
SELECT is executed. Controls include a shadowing overload that changes
`soundex(text)` from text to integer, invalid inputs, wrong arity,
a domain result and opt-outs for additional catalog fields.

```sh
python3 scripts/check_function_projection_cli.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" \
  --report-json .lake/function-projection.json
```

Use `--baseline` with the prior executable to replay its original
deferrals against the same PostgreSQL observations.
