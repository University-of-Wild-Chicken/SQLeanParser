# Named literal casts

The public parser checks a single literal cast in a SELECT with no other
clauses under the compact `{"tables":[]}` schema. A direct unqualified
cast with no type modifiers is eligible when the existing checker would
first defer with `type_catalog_missing`. An empty raw-variable list
does not affect the result. Explicit catalog fields and nonempty table
inventories retain their existing behavior.

```sql
SELECT '(1,2),(3,4)'::cube AS box;
SELECT '(1,2),(3)'::cube AS box;
```

Under the stock cube binding, the first SELECT yields a non-nullable
`cube` column named `box`. The second fails analysis with `22P02`
because the endpoints have different dimensions. Without the type,
PostgreSQL gives `42704` for both. A shadowing domain over text can
accept both literals.

## Conditions and checks

The `sqlean-pg16-type-projection-v0.1` profile records the source type,
target type, schema, extension, input procedure and optional SQLSTATE
in `staticContract`. Each decision depends on the stated PostgreSQL
16.15 binding under UTF8 and a search path of `pg_catalog, public`.
These are prerequisites for the result. Empty tables convey no evidence
that an extension is installed.

The [Lean checker](../SQLean/SelectContract/TypeProjection.lean) uses
separate input rules for each family.

- Cube coordinates admit bounded decimals, infinity and NaN. The
  checker compares dimensions and enforces the limit of 100.
- Segment endpoints support scientific notation, boundary markers,
  open ends and a centered interval. Exact decimal order implies
  nondecreasing order after rounding. The checker only refutes a
  reversed pair when both integers are small enough to be exact.
- Ltree labels, lquery repetition bounds and ltxtquery terms have
  separate limits. The intarray query grammar tracks operand positions,
  parentheses and an upper bound on pending operators.
- Hstore input supports a subset of quoted, unquoted and escaped
  key-value pairs. Ambiguous separators can cause deferral.
- ISN input assumes strict check-digit mode. The checker verifies
  supported check digits and EAN prefixes. It distinguishes invalid
  text from an absent cast from bigint.
- The named range binding requires
  `CREATE TYPE public.textrange AS RANGE (subtype=text, collation="C")`
  with the generated `public.textmultirange`. Bound comparison uses
  printable ASCII in C collation. An omitted bound and a quoted empty
  string have different meanings. Neither range type is collatable.

`analysis_iff` relates the evaluator to acceptance and rejection rules.
`Plan.inhabited` constructs the derivation under the reference binding.
`Plan.transfer` proves uniqueness under a matching binding and
`Plan.refutation` rules out a column for every certified rejection.
`Plan.missing` excludes both derivations if the binding is absent.
These theorems concern the modeled input languages. The server comparison
checks the correspondence to PostgreSQL for the reviewed statements.

## PostgreSQL replay

The [differential check](../scripts/check_type_projection_cli.py)
pins all 449 accepted upstream SELECTs with this prior first diagnostic.
It checks both input spellings, the typed trees and the retained static
reports. In a fresh database all 368 selected casts lack the required
type. After installation, the test compares SQLSTATE and the result
descriptor using Parse and Describe without executing the SELECT.
It checks type ownership, input functions, collation and range metadata
against the server catalogs.

| Binding | Valid | Invalid |
| --- | ---: | ---: |
| cube 1.5 | 28 | 30 |
| seg 1.4 | 68 | 9 |
| hstore 1.8 | 38 | 2 |
| ltree 1.2 | 36 | 16 |
| intarray 1.5 | 37 | 0 |
| isn 1.2 | 0 | 29 |
| Named text ranges | 51 | 24 |
| Total | 258 | 110 |

The remaining 81 reports stay deferred. They include multiple outputs,
indirect casts, domain and composite inputs, XML and other unmodeled
types. Positive ISN controls are separate from the upstream counts.

```sh
python3 scripts/check_type_projection_cli.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" \
  --report-json .lake/type-projection.json
```

Use `--baseline` with the prior executable to reproduce the original
449 deferrals and the same native observations.
