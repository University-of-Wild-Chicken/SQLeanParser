# Explicit functions of a table row

The previous checker deferred [1,408 calls](../2026-12-29-composite-lookup/composite-calls.json)
such as `f(m)` and `public.f(m.*)`. The current checker resolves every
one of those calls. They are included in the first row of the table.

| PostgreSQL 16.15 population | Contexts | Newly valid | Newly invalid | Retained | Deferred |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Application functions with stock names and one control name](row-call-after.json) | 86,240 | 86,240 | 0 | 0 | 0 |
| [Query controls](visible-row-calls.json) | 82 | 61 | 11 | 2 | 8 |
| [Body controls](visible-row-call-bodies.json) | 360 | 216 | 144 | 0 | 0 |
| **Total** | **86,682** | **86,517** | **155** | **2** | **8** |

A [context](population.json) consists of a statement, a table catalog,
a set of installed application signatures and an effective search path.
The replay uses 32,561 distinct SQL texts and 43,341 combinations of
text, tables and signatures. Each combination has two paths.
Source and canonical spellings are checked separately and counted once.
The new decisions concern static validation of already typed syntax.

## Resolving a call

Consider these declarations in a fresh database.

```sql
CREATE TABLE public.measurements (i integer, flag boolean);
CREATE FUNCTION public.score(public.measurements) RETURNS integer
  LANGUAGE SQL AS $$ SELECT 1 $$;

SELECT public.score(m) FROM public.measurements AS m;
SELECT public.score(m.*) FROM public.measurements AS m(m, flag);
```

In the first query, `m` is a whole-row argument. In the second query
the alias list renames `i` to `m`. The star selects the row even though
a bare `m` would now refer to the integer column. The function still
takes the composite type `public.measurements`.

The [lookup certificate](../../../../SQLean/VisibleScalar/RowField.lean)
records the expression, source, table identity, argument spelling and
selected level of overloads. `Named.bareRow` requires an unclaimed name.
`Choice.onPath` and `Named.qualified` constrain the selected schema,
including every candidate in a tie. Identical effective signatures are
ranked by path and then by variadic expansion. Explicit qualification
can reach an installed declaration outside the search path.

A tie in `f(m)` produces SQLSTATE `42725`. In field notation `m.f`,
an exposed column takes precedence, and an ambiguous fallback gives
`42703`. The [expression checker](../../../../SQLean/VisibleScalar/Composition.lean)
also tracks references outside aggregates and preserves the output label
when a call written as `count(m)` selects an ordinary application function.
The rule requires an undecorated call. The public `visibleRowFields`
evidence records `argument` as `row` or `star`, `callSchema` for the
callee, and `sourceSchema` when the row itself is schema-qualified.

## Native comparisons

The [before](row-call-before.json) and [after](row-call-after.json)
runs use all 2,694 distinct stock routine names plus `app_name`. For
each name the test installs an exact application overload on one table
type. It checks four call spellings, four enclosing expressions and two
paths. The enclosing expressions include a cast and nested calls to
`lower` with and without a competing declaration. Temporary views expose
the function OIDs, whole-row argument, output type and collation without
running the target functions. The 44-name subset reproduces the syntax
and native observation hashes of the earlier pilot.

The query and body controls also compare both assurance tiers. Across
the nine body forms, 240 cases exercise SQL registration, 80 exercise
PL/pgSQL functions or procedures at first use, and 40 exercise inline
`DO` blocks. A PL/pgSQL registration can succeed even if analysis of
the embedded call fails at first use.

The eight deferred controls are four queries on each of two paths.
They cover a missing qualified overload, a different named row type,
a derived record needing field coercion and a system column shadowing
the range variable. These tests assume the supplied registry is complete,
with ordinary tables, stock casts and no inheritance. Privileges,
application function effects and unlisted signatures are outside the check.

A separate [stock-only audit](stock-call-boundary.json) removes all the
application signatures. It tests 40 names with and without `pg_catalog`
qualification, with `m` or `m.*`, and with or without a cast to `text`.
This checker deferred all 320 contexts. PostgreSQL accepted 248 and
rejected 72 with SQLSTATE `42809`. The audit checked both spellings
through the typed parser and native preparation, then checked 496
successful query rewrites. These cases are separate from the table above.

The [upstream replay](supplied-statements.json) uses a separate empty
table list. All 37,385 earlier decisions were preserved, including
15,881 valid and 21,504 invalid statements.

## Reproduction

Run the offline [population check](../../../../scripts/check_visible_row_call_population.py)
from the repository root.

```sh
python3 scripts/check_visible_row_call_population.py \
  --reports docs/corpus/typed-coverage-v0.37/2026-12-29-composite-calls
```

For a live run, build with Lake, use PostgreSQL 16.15 and install
`psycopg[binary]==3.2.13`. Set `PG_BIN` to the server binaries and
`PRIOR` to the earlier executable identified in the
[verification record](verification.json). The query and body drivers
can also check their pinned predecessor receipts without `--prior-binary`.

```sh
work=$(mktemp -d)
python3 scripts/audit_visible_row_call_names.py --prior --binary "$PRIOR" \
  --local-bin "$PG_BIN" --report-json "$work/row-call-before.json"
python3 scripts/audit_visible_row_call_names.py \
  --local-bin "$PG_BIN" --report-json "$work/row-call-after.json"
for test in visible_row_calls visible_row_call_bodies; do
  python3 "scripts/check_${test}_cli.py" --prior-binary "$PRIOR" \
    --local-bin "$PG_BIN" --report-json "$work/$(echo "$test" | tr _ -).json"
done
python3 scripts/check_visible_row_call_population.py --reports "$work"
python3 scripts/audit_visible_stock_row_calls.py --local-bin "$PG_BIN" \
  --report-json "$work/stock-call-boundary.json"
```
