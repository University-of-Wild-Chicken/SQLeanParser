# SELECTs around named casts

Consider a query with a typed record argument.

```sql
SELECT ia
FROM json_populate_record(
  NULL::jsrec,
  '{"ia":[[1],[2,3]]}'
) AS p;
```

A fresh database reports `42704` if `jsrec` is absent. Under the
[reference declarations](../scripts/check_cast_actions_cli.py), the
function returns that record type and `ia` projects as `integer[]`.
The mismatched array lengths matter when the function converts JSON
to a record during execution. They do not prevent PostgreSQL from
describing the output. If an earlier schema supplies a `jsrec` with
an `ia text` field, the same query projects `text`.

## Contract

For the compact `{"tables":[]}` schema, the
[Lean checker](../SQLean/SelectContract/CastActions.lean) handles
single-expression and function-table SELECTs that still defer with
`cast_type` after the earlier checks. It leaves explicit catalog
fields and nonempty table inventories alone. An empty raw-variable
list is harmless.

A `sqlean-pg16-cast-actions-v0.1` report is conditional on the following
bindings. They are recorded in `staticContract`.

- `requires` lists the extension versions, named composite fields,
  domain bases and constraints, committed enum labels, routine names
  or XML mode used by the projection. The composite declarations include
  nested record and domain dependencies.
- `binding` describes the selected operator or routine where applicable.
  It lists the declared parameter and result types, including polymorphic
  parameters and defaulted arguments. For example, PostgreSQL declares
  three inputs to `json_populate_record` even when only two appear in SQL.
- `descriptor` records names, PostgreSQL types, modifiers and collations
  after substitution and field projection. A `char(10)[]` attribute has
  PostgreSQL type `_bpchar` and modifier 14. The output label and SQL
  spelling are also available in `outputColumns`. A nullable flag allows
  the possibility of a null result.
- `returnsSet` identifies a set-returning function in the projection
  or its source. It does not predict how many rows will be produced.

The environment uses PostgreSQL 16.15 stock resolution, UTF8, default
collation, C monetary settings, ISO dates, UTC and a path of
`pg_catalog, public`. XML requires CONTENT mode. The checker distinguishes
analysis-time input of an unknown literal from execution of a cast on
a typed expression. It checks record arity and positional inputs,
validates the JSON literal and resolves projected fields. Runtime
record comparisons, domain constraint evaluation, regex evaluation,
routine results and cursor availability are outside this contract.

`Certificate.precise` establishes equivalence between the modeled
analysis and the displayed descriptor under matching bindings.
`Certificate.witness` constructs a reference derivation.
`Certificate.shadowed` and `Certificate.overload` exclude the same
derivation when a required object changes or the selected overload
is lost. A different catalog may support a different analysis.

## PostgreSQL comparison

The [replay](../scripts/check_cast_actions_cli.py) pins all 431 upstream
SELECTs with this first diagnostic after the
[earlier extension checks](extension-projection.md). It compares both
spellings through the public typed CLI and checks every new decision
against a disposable PostgreSQL 16.15 cluster.

| Reviewed source group | Newly conditional |
| --- | ---: |
| citext | 119 |
| JSON record functions | 90 |
| Record comparisons | 49 |
| hstore | 45 |
| Enums | 19 |
| XML and cursor XML | 19 |
| Routine identity lookups | 18 |
| ltree | 12 |
| Total | 371 |

Before setup, 334 queries report a missing type, 18 a missing routine
and 19 analyze successfully. After setup all 371 analyze successfully.
For the identity lookups, inert declarations supply the required names
and signatures. No upstream function body is needed.

The replay stores each reviewed query as a temporary view in a
rolled-back transaction. It reads actual signatures from `pg_rewrite`
and fields from `pg_attribute`, including typmods and collation. It
does not execute the SELECTs. Separate controls change the visible
record layout and introduce an ambiguous routine name.

The other 60 reports remain deferred. These include unrelated custom
types and routines, queries with additional relation dependencies,
and more complex ranges and set operations.

```sh
python3 scripts/check_cast_actions_cli.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" \
  --report-json .lake/cast-actions.json
```

Use `--baseline` with the preceding executable to replay the original
431 deferrals. The older extension replay accepts
`--before-cast-actions` for that checkpoint.
