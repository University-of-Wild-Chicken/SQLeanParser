# Whole-row function lookup in PostgreSQL 16.15

SQLean resolves **43,589 previously unsupported static checks** on
already typed SQL. PostgreSQL accepts 834 and rejects 42,755. The
[earlier field notation audit](../2026-12-29-expression-lookup/row-notation.json)
contributes 5,388 of these decisions. All 5,388 now agree with the server.

## Which field does PostgreSQL read?

Consider an ordinary table `public.measurements(i integer, flag boolean,
label text, n smallint)` and this query.

```sql
SELECT lower(m.to_json::text) AS v FROM measurements AS m;
```

The table has no column called `to_json`. PostgreSQL can use the function
`pg_catalog.to_json(m)` instead. The outer call receives text after the
cast. Adding a column alias list changes the meaning of the same expression.

```sql
SELECT lower(m.to_json::text) AS v FROM measurements AS m(to_json);
```

Here `m.to_json` is the integer column `i`. Both queries return text, so
comparing the final type alone would miss an incorrect binding. The
[field tests](visible-row-fields.json) and [body tests](visible-row-bodies.json)
check the column, selected routine and enclosing expression separately.

The [binding rule](../../../../SQLean/VisibleScalar/RowField.lean) checks
the visible relation, exposed column names, system attributes and
application signatures before consulting the [stock table](../../../../SQLean/VisibleScalar/RowStock.lean).
For example, `public.abs(integer)` cannot take a row. A missing
`m.abs` therefore gives `42703` in this registry. A matching window
function such as `m.lag` gives `42809`. An ordinary aggregate such as
`m.count` can appear in a projection, but fails in `WHERE` with `42803`.

The CLI reports selected whole-row declarations in `visibleRowFields`.
The [result rule](../../../../SQLean/VisibleScalar/RowResult.lean)
preserves `cstring`, named table row types and their array types on direct
projections. For instance, `m.array_agg` returns `"public"."measurements"[]`
with a structured `typeIdentity` on the table and `record[]` on a literal
`VALUES` source. The [result tests](visible-row-results.json) check
PostgreSQL's result type identifiers and inspect temporary view definitions
to distinguish row arguments from ordinary columns.

## What the counts measure

The [inventory](population.json) covers 19,183 SQL strings and 21,877
combinations of source, table metadata and application declarations. Each
combination runs twice. The path `["public"]` implicitly puts `pg_catalog`
first, while `["public", "pg_catalog"]` puts the application first. A
canonical rendering, a repeated run and a second assurance level do not
add cases.

| Population | Contexts | Newly valid | Newly rejected | Retained |
| --- | ---: | ---: | ---: | ---: |
| [Earlier field notation audit](row-notation.json) | 5,388 | 62 | 5,326 | 0 |
| [Other projections and system columns](row-projections.json) | 16,200 | 210 | 15,990 | 0 |
| [Earlier table examples](visible-table-expressions.json) | 116 | 2 | 2 | 112 |
| [Column precedence and expression placement](visible-row-fields.json) | 164 | 96 | 24 | 44 |
| [Direct result types](visible-row-results.json) | 200 | 131 | 60 | 9 |
| [SQL](row-all-sql.json) and [focused routine bodies](visible-row-bodies.json) combined | 21,686 | 333 | 21,353 | 0 |
| **Total** | **43,754** | **834** | **42,755** | **165** |

Missing fields account for 42,516 rejections (`42703`). Another 218
refer to routines of the wrong kind (`42809`), 12 violate grouping rules
(`42803`) and nine have an incompatible expression type (`42804`).
The high proportion of missing fields follows from testing every stock
routine name as a column. These proportions describe this test population.

The [catalog check](row-stock.json) compares the generated inventory with
3,286 installed declarations under 2,694 names. Of the 1,292 signatures
callable with one argument, 40 names can take the whole row. The projection
accepts 24 ordinary functions and seven aggregates. Four window functions,
one ordered-set aggregate and four hypothetical-set aggregates require
other syntax. No matching declaration exists for the other 2,654 names.
The projection replay also checks six system attributes on a physical
table and on a literal `VALUES` source.

## Routine bodies

The [body checker](../../../../SQLean/VisibleScalar/Body.lean) connects
the query to its enclosing SQL or PL/pgSQL definition. The full SQL
replay puts each name in a quoted function, a quoted procedure, an
atomic function and an atomic procedure. The focused replay also checks
direct and atomic `RETURN`, PL/pgSQL `RETURN` and terminal `PERFORM`
in procedures and `DO` blocks.

The two runs contain 21,552 and 268 contexts with 134 in common. Their
union has 21,620 SQL registrations, 44 PL/pgSQL routines checked at first
use and 22 inline blocks. PostgreSQL validated the SQL definitions during
creation without invoking them. The selected PL/pgSQL routines ran on
an empty test table, with registration recorded separately. Tests used
isolated databases and rolled back the definitions. Static evidence
does not guarantee runtime cardinality, permissions or side effects.

## Catalog assumptions and remaining cases

This check assumes an ordinary public table without inheritance or custom
casts, or a literal `VALUES` source. The supplied application registry must
describe all installed signatures and the path. Some tests explicitly
supply an empty list. Omitting the registry entirely preserves eight
valid decisions and 92 deferrals in 100 separate controls.

The [application overload audit](nominal-rows.json) installs one function
at a time with the exact argument type `public.measurements`. For example,
`public.to_json(public.measurements) RETURNS integer` can take priority
over the polymorphic stock function. PostgreSQL accepts all 352
contexts and selects the application function. SQLean matches 44 bare
fields with the implicit system path. It still defers 308 cases covering
the other path, casts and enclosing calls. These cases are outside the
table above.

## Reproduction and regressions

Use a Python 3.10 or newer environment with `psycopg[binary]==3.2.13`,
as in the [CI workflow](../../../../.github/workflows/ci.yml). Run the
[inventory check](../../../../scripts/check_visible_row_population.py)
from the repository root to reconstruct the SQL inputs and verify the
overlap from the saved reports. This imports the integration drivers
without starting a database.

```sh
python3 scripts/check_visible_row_population.py \
  --reports docs/corpus/typed-coverage-v0.37/2026-12-29-row-lookup
```

For live tests, build the project with `lake build` and point `PG_BIN`
at PostgreSQL 16.15. Set `PRIOR` to the previous executable identified
by `priorBinarySha256` in the [verification record](verification.json).
The projection audit uses it to check the original deferrals directly.

```sh
work=$(mktemp -d)
python3 scripts/generate_postgresql_row_stock.py --check --local-bin "$PG_BIN" --report-json "$work/row-stock.json"
for test in visible_row_fields visible_row_bodies visible_row_results visible_table_expressions; do
  report=$(printf '%s' "$test" | tr _ -)
  python3 "scripts/check_${test}_cli.py" --local-bin "$PG_BIN" --report-json "$work/$report.json"
done
python3 scripts/audit_visible_row_notation.py --local-bin "$PG_BIN" --report-json "$work/row-notation.json"
python3 scripts/audit_visible_row_projections.py --prior-binary "$PRIOR" --local-bin "$PG_BIN" --report-json "$work/row-projections.json"
python3 scripts/check_visible_row_bodies_cli.py --all-sql --local-bin "$PG_BIN" --report-json "$work/row-all-sql.json"
python3 scripts/audit_visible_nominal_rows.py --local-bin "$PG_BIN" --report-json "$work/nominal-rows.json"
python3 scripts/check_visible_row_population.py --reports "$work" --report-json "$work/population.json"
```

The [nested call](trees-all.json) and [implicit cast](all-implicit.json)
replays retain 202,630 and 63,856 decisions respectively. The
[supplied empty table list](supplied-statements.json) retains 15,881
valid and 21,504 invalid decisions on the 37,385 PostgreSQL-accepted
upstream statements. The separate initial catalog retains 9,570 valid
and 27,815 invalid decisions on the same SQL.
