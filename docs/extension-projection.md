# Literal projections with PostgreSQL extensions

Consider the difference between these two comparisons.

```sql
SELECT 'x'::citext = 'X'::citext AS ok;
SELECT 'x'::citext = 'X'::text AS ok;
```

Both projections produce a boolean column named `ok`. The first selects
`=(citext,citext)`. The second selects `=(text,text)`, after implicit
conversion of the first operand. Comparing only the output descriptor
would miss this distinction.

With `{"tables":[]}`, the [Lean checker](../SQLean/SelectContract/ExtensionProjection.lean)
returns a conditional `select-extension-projection` for supported
single-expression SELECTs with no FROM or other clauses. The
`sqlean-pg16-extension-projection-v0.1` profile records the required
extension, the application's name and kind, the source types in order,
the selected argument types after conversion and the result type.
`outer` describes a further comparison or null test when present.
`outputColumns` and `outputCollations` describe the final projection.
For example, a missing key in a scalar hstore lookup can yield NULL.

## Binding assumptions

The named stock extension must be installed in `public` on PostgreSQL
16.15 with UTF8 encoding and the default collation. The search path
resolves `pg_catalog` before `public`. The listed signatures, type names
and conversions must resolve without shadowing or competing overloads.
An explicit table inventory with entries or additional catalog fields
prevents this compact rule from running. A fresh database can reject
the examples with `42704` because the type is missing.

The checker first restricts inputs to a conservative subset of each
type's literal language. Examples include matching coordinate counts
for a cube, ordered segment endpoints and bounded repetition counts in
an lquery. Unknown literals are checked at their selected formal type.
For example, the right operand of `'a.b.c'::ltree ~ 'a.*{1,3}'` is
an lquery. The checker defers unsupported literals and overloads.
It does not evaluate regular expressions, run the selected functions
or certify execution privileges.

`Plan.arguments` establishes positional conversion of every argument.
`Plan.inhabited` constructs the analysis in the reference signature
environment. `Plan.transfer` proves the output is unique and unchanged
in an environment providing those bindings. `Plan.missing` excludes
that analysis when the required extension is absent.

## PostgreSQL comparison

The [differential check](../scripts/check_extension_projection_cli.py)
retains all 991 accepted upstream SELECTs that previously deferred with
`cast_type` as the first diagnostic in this context. It checks every
new projection in source and canonical form in a disposable database,
first without the extensions and then with them installed.

| Extension | Version | Operator projections | Function projections |
| --- | --- | ---: | ---: |
| citext | 1.6 | 32 | 124 |
| cube | 1.5 | 63 | 74 |
| ltree | 1.2 | 129 | 0 |
| seg | 1.4 | 77 | 0 |
| hstore | 1.8 | 44 | 17 |

All 560 applications fail with a missing type before installation.
After installation, the test stores each SELECT in a temporary view
inside a rolled-back transaction. It compares the actual operator and
routine identities from `pg_rewrite`, the final name, type, modifier
and collation from `pg_attribute`, and both spellings. It checks the
remaining 431 reports against the earlier parser. Separate controls
cover malformed inputs and a domain hiding the cube type.

```sh
python3 scripts/check_extension_projection_cli.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" \
  --report-json .lake/extension-projection.json
```

Pass `--baseline` with the prior executable to replay the original
deferrals against the same PostgreSQL observations.
