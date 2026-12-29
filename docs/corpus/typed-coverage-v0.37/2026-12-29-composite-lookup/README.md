# Application functions with a table row argument

SQLean now decides **22,441 previously unsupported contexts** on
already typed PostgreSQL 16.15 inputs. The server accepted 22,271
and rejected 170. The [original 308 deferrals](../2026-12-29-row-lookup/nominal-rows.json)
are included. A [fresh replay](nominal-rows.json) agrees with PostgreSQL
on all 352 original cases and preserves all 44 earlier decisions.

## Table identity affects the result

The [field tests](visible-nominal-fields.json) give `measurements` and
`readings` the same columns. These two functions can still return
different types.

```sql
CREATE FUNCTION public.weight(public.measurements) RETURNS bigint
  LANGUAGE SQL AS $$SELECT NULL::bigint$$;
CREATE FUNCTION public.weight(public.readings) RETURNS text
  LANGUAGE SQL AS $$SELECT NULL::text$$;

SELECT m.weight FROM measurements AS m;
SELECT m.weight FROM readings AS m;
```

The first result is `bigint`, the second is `text`. Both queries use the
alias `m`. The checker takes the row type from the source table and
checks exposed column names before attempting function lookup. Renaming
a column can therefore change which expression PostgreSQL analyzes.

In the [name replay](composite-names.json), the application supplies
`public.count(public.measurements) RETURNS integer`. In
`SELECT m."count"::text AS v FROM public.measurements AS m`, the exact
argument type wins over the stock aggregate even when `pg_catalog`
comes first. PostgreSQL's stored view expression identifies the selected
function and the whole-row argument. The final text type alone would not
distinguish the two interpretations.

## What the checker establishes

The [registry decoder](../../../../SQLean/VisibleScalar/Lookup.lean)
keeps each explicitly qualified composite input tied to a unique
catalog table. For a missing field, the [binding rules](../../../../SQLean/VisibleScalar/RowField.lean)
check the first schema with an exact effective argument. Within that
schema a fixed input has priority over variadic expansion. Trailing
defaults can make two declarations equally good. In that case field
notation produces the missing-column diagnostic `42703`. The Lean
lemmas about `Choice` establish priority, membership of the matching
set, uniqueness of a sole candidate and determinism for the supplied
inventory.

The [expression checker](../../../../SQLean/VisibleScalar/Composition.lean)
uses the selected result in predicates, sort keys and outer calls.
The CLI exposes the schema, search path, declared inputs and result
in `visibleRowFields`. A user declaration has no stock OID. Ordinary
outer overload selections have their own entries in `visibleRoutines`.

These judgments assume a complete registry of installed signatures,
the supplied effective search path, accurate table metadata, ordinary
tables without inheritance or custom casts and the stock PostgreSQL
16.15 catalog. The new input form accepts an explicitly qualified
table type in the first argument position, including its variadic array
form, followed by supported scalar inputs. It does not establish general
conversion between anonymous records and arbitrary application types.

## Counts and overlap

The [inventory](population.json) reconstructs 9,874 distinct SQL strings,
13,499 combinations of SQL, table metadata and application definitions,
and 27,082 distinct contexts after adding the effective search path.
Canonical SQL, additional assurance levels and repeated executions do
not add contexts. Most inputs use the implicit system-first path
`["public"]` and the explicit application-first path
`["public", "pg_catalog"]`. The precedence tests use three paths
that vary the order and visibility of `east` and `west`.

| Test population | Contexts | Newly valid | Newly rejected | Corrected rejections | Retained decisions |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Application signatures under stock routine names](composite-names.json) | 21,560 | 18,865 | 0 | 0 | 2,695 |
| [Fields, aliases and nested calls](visible-nominal-fields.json) | 66 | 52 | 14 | 0 | 0 |
| [Defaults, variadic inputs and search paths](composite-precedence.json) | 252 | 150 | 102 | 0 | 0 |
| [SQL, PL/pgSQL and inline bodies](nominal-all.json) | 3,312 | 3,204 | 54 | 0 | 54 |
| [Type-name and real-column controls](visible-row-coercions.json) | 1,892 | 0 | 0 | 12 | 1,880 |
| **Total** | **27,082** | **22,271** | **170** | **12** | **4,629** |

The name sweep tests all 2,694 stock routine names plus a fresh
application name. Each runs as a bare field, a text cast and two
enclosing calls with different registries. The 352 original contexts
are a subset. The 170 new rejections comprise 75 missing fields
(`42703`), 73 wrong routine kinds (`42809`), 20 type mismatches
(`42804`) and two unavailable qualifiers (`42P01`).

The [360 focused body checks](visible-nominal-bodies.json) are a
subset of the 3,312 body contexts. The 3,258 new decisions cover
2,172 SQL definitions at registration, 724 PL/pgSQL routines at
first use and 362 inline blocks. The SQL cases cover both functions
and procedures, quoted bodies, atomic blocks and direct returns.
The PL/pgSQL examples use scalar returns and terminal `PERFORM`.
PostgreSQL created the SQL routines without invoking them. The
PL/pgSQL routines ran on an empty table with constant application
functions inside rollback-only transactions. Their installation
judgment remains separate from their body judgment.

## Corrected record projections

```sql
SELECT m.record AS v FROM (VALUES (1, 'a')) AS m(i, label);
```

On a literal `VALUES` source with the stock `record` type visible,
this expression is an identity coercion to `record` (OID 2249).
The [result rule](../../../../SQLean/VisibleScalar/RowResult.lean)
records it as `visibleRowCoercions`. A real column exposed under the
name `record` takes priority. A table named `public.record` can hide
the built-in type when `public` comes first. The controls check all
[465 stock type names](type-names.json) on physical and anonymous rows.
They correct 12 false rejections and four executable-only failures on
real column casts. The latter four already had valid declarative results
and count as retained decisions.

## Remaining explicit calls

The [explicit-call audit](composite-calls.json) changes the original
field expressions to `f(m)`, `public.f(m)`, `f(m.*)` and
`public.f(m.*)`. For the same 44 functions and two search paths,
PostgreSQL selects the same application declarations in all 1,408
cases. SQLean still defers these calls. They are outside the totals above.

## Reproducing the evidence

Use Python 3.10 or later with `psycopg[binary]==3.2.13`. The
[offline checker](../../../../scripts/check_visible_composite_population.py)
reconstructs the source sets and verifies the recorded overlap.

```sh
python3 scripts/check_visible_composite_population.py \
  --reports docs/corpus/typed-coverage-v0.37/2026-12-29-composite-lookup
```

For native comparisons, run `lake build` and set `PG_BIN` to the
PostgreSQL 16.15 binaries. Set `PRIOR` to the preceding executable
identified by `priorBinarySha256` in the [verification record](verification.json).
The three integration tests can also use their pinned predecessor
reports when the earlier executable is unavailable.

```sh
work=$(mktemp -d)
for test in nominal_fields nominal_bodies row_coercions; do
  report=$(printf '%s' "$test" | tr _ -)
  python3 "scripts/check_visible_${test}_cli.py" --local-bin "$PG_BIN" \
    --prior-binary "$PRIOR" --report-json "$work/visible-$report.json"
done
python3 scripts/check_visible_nominal_bodies_cli.py --all --local-bin "$PG_BIN" \
  --prior-binary "$PRIOR" --report-json "$work/nominal-all.json"
for test in names precedence; do
  python3 "scripts/audit_visible_composite_${test}.py" --local-bin "$PG_BIN" \
    --prior-binary "$PRIOR" --report-json "$work/composite-$test.json"
done
python3 scripts/audit_visible_nominal_rows.py --local-bin "$PG_BIN" --report-json "$work/nominal-rows.json"
python3 scripts/audit_visible_composite_calls.py --local-bin "$PG_BIN" --report-json "$work/composite-calls.json"
cp docs/corpus/typed-coverage-v0.37/2026-12-29-composite-lookup/type-names.json "$work/"
python3 scripts/check_visible_composite_population.py --reports "$work" --report-json "$work/population.json"
```

The [upstream replay with an explicit empty table list](supplied-statements.json)
retains 15,881 valid and 21,504 invalid decisions across 37,385
PostgreSQL-accepted statements. The [nested call](trees-all.json)
and [implicit cast](all-implicit.json) populations are separate regression
checks.
