# PostgreSQL built-ins called with a table row

PostgreSQL resolves `array_agg(m)` using the physical type of the table
behind `m`. The result is an array of that type, even when the query
renames the table and all its columns. In a fresh database with this
table and no application routines,

```sql
CREATE TABLE public.measurements (i integer, flag boolean, label text, n smallint);
SELECT pg_catalog.array_agg(m.*) FROM public.measurements AS m;
```

the result has type `public.measurements[]`. In the public parser,
`outputColumns` gives the array's schema and table in `typeIdentity`.
The declared input and result OIDs in `visibleRowFields` still describe
the selected polymorphic signature.

## What changed

The [preceding pass](../2026-12-29-composite-calls/README.md) used
application declarations whose argument types exactly matched the
source table. Its [stock-only audit](../2026-12-29-composite-calls/stock-call-boundary.json)
removed those declarations and found 320 deferred calls. These are
the first row below. In this pass each case uses a complete supplied
registry, ordinarily empty, with PostgreSQL 16.15 built-ins visible.

| Static checks | Contexts | Newly valid | Newly invalid | Retained valid | Deferred |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Stock row candidates](visible-stock-row-calls.json) | 320 | 248 | 72 | 0 | 0 |
| [Other stock names](visible-stock-row-misses.json) | 10,616 | 0 | 10,616 | 0 | 0 |
| [Application and grouping controls](visible-stock-row-calls.json) | 12 | 6 | 2 | 3 | 1 |
| [Column projection controls](visible-stock-row-misses.json) | 4 | 0 | 2 | 0 | 2 |
| [SQL, PL/pgSQL and DO](visible-stock-row-call-bodies.json) | 1,440 | 1,116 | 324 | 0 | 0 |
| **Total** | **12,392** | **1,370** | **11,016** | **3** | **3** |

The [inventory](population.json) has 12,389 distinct source texts. Three
queries also run with two application overloads installed. A context
counts a source and its catalog once, including both original and
canonical spellings. These tests measure static decisions on typed syntax.
They do not estimate the fraction of all PostgreSQL programs supported.

The [two-pass count](../../../../scripts/check_visible_stock_row_population.py)
also checks the preceding application replay. The two passes share 5,309
source texts and no identical contexts. Together they cover 39,641 distinct
texts and 99,074 contexts. They resolve 99,058 earlier deferrals, with
87,887 valid results and 11,171 expected errors. Five previously valid
contracts remain valid and eleven controls are still deferred.

## Resolving the row argument

* A bare `m` can refer to a column. In `f(m.*)` the star selects the
  row even when the table exposes a column named `m`. The stock
  [binding certificate](../../../../SQLean/VisibleScalar/RowField.lean)
  checks the argument, table and function namespace. Explicit
  `pg_catalog` qualification bypasses same-named application routines.
* The [catalog](../../../../SQLean/VisibleScalar/RowStock.lean) has 40
  names with possible unary bindings for a physical composite. Each
  is checked with both argument spellings, bare and qualified calls,
  and direct and text-cast results. Window and ordered-set calls that
  need additional syntax fail with `42809`. Aggregate placement and
  grouping errors use `42803`.
* The remaining 2,654 names are checked without a result cast. Each
  fails with `42883` on this table. The negative certificate requires
  an audited name, excludes applicable application overloads and
  checks for a possible identity cast or column projection. The
  `visibleMissing` evidence identifies the table argument.
* Renaming `i` to `abs` makes `abs(m)` and `abs(m.*)` valid field
  projections, which remain deferred. Both qualified `pg_catalog.abs`
  calls still fail. A missing explicitly qualified `public.count` also
  remains deferred. The three retained results refer to the declarative
  contract. For a bare `count(m)` on an integer column named `m`,
  the existing executable tier still returns `expanded.rejected`.

## Comparing PostgreSQL and SQLean

The query drivers use native preparation and description, without
executing tested expressions. Stored views expose the selected routine,
row type and collation. Each body case casts the result to text.
For each of the 40 candidate names, four call spellings appear in
six SQL forms, a PL/pgSQL function, a PL/pgSQL procedure and a
`DO` block. SQL checks occur on creation. PL/pgSQL definitions also
reach first use on an empty table. A rejection at first use can
follow a successful registration. Each native case rolls back.

All cases go through the typed parser twice. Both direct assurance
tiers are checked on every candidate, all 1,440 bodies, and a sample
of the names without unary candidates. The
[upstream comparison](supplied-statements.json) preserved all 37,385
decisions with an empty table list. The [verification record](verification.json)
identifies local binaries, source files and test runs.

## Reproduction

To check the recorded totals without starting PostgreSQL, run this
from the repository root with the Python test dependencies installed.

```sh
python3 scripts/check_visible_stock_row_population.py \
  --reports docs/corpus/typed-coverage-v0.37/2026-12-29-stock-row-calls
```

Use PostgreSQL 16.15 with `PG_BIN` set to its binary directory,
`psycopg[binary]==3.2.13` and the built SQLean CLI. The drivers use
pinned predecessor evidence. To replay the predecessor too, supply
`--prior-binary` with the matching executable.

```sh
work=$(mktemp -d)
for test in calls misses call_bodies; do
  python3 "scripts/check_visible_stock_row_${test}_cli.py" --local-bin "$PG_BIN" \
    --report-json "$work/visible-stock-row-$(echo "$test" | tr _ -).json"
done
```
