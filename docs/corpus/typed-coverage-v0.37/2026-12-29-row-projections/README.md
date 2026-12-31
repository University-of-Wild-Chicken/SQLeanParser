# Row projections, anonymous records and system columns

The PostgreSQL 16.15 comparison resolves **10,547 previously unsupported
contexts**. PostgreSQL accepts 5,448 of them and rejects 5,099. The
[eleven cases left open in the previous two passes](earlier-controls.json)
now agree at both assurance tiers. A twelfth case, an aggregate over a
shadowing column, keeps its prior valid contract and gains executable
acceptance.

| Inputs | Contexts | Newly valid | Newly invalid | Unchanged decisions | Deferred |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Column projections](visible-row-projections.json) | 5,423 | 5,396 | 20 | 7 | 0 |
| [Anonymous record arguments](visible-derived-row-calls.json) | 158 | 52 | 106 | 0 | 0 |
| [System column arguments](visible-system-row-calls.json) | 16,164 | 0 | 4,966 | 0 | 11,198 |
| Earlier controls outside these three sets | 7 | 0 | 7 | 0 | 0 |
| **Total** | **21,752** | **5,448** | **5,099** | **7** | **11,198** |

The [inventory](population.json) counts 21,668 SQL texts. A context combines
the original text, supplied tables, installed signatures and effective
search path. The original and canonical spellings count together.
Two projected fields and two record conversions already appear in the
earlier controls. The other seven cases are six errors across the two
[application paths](visible-row-calls.json) and a missing
[qualified overload](visible-stock-row-calls.json).
The [stock name checks](visible-stock-row-misses.json) also verify that
qualifying the callee disables field projection.

Across this replay and the preceding [application](../2026-12-29-composite-calls/README.md)
and [stock](../2026-12-29-stock-row-calls/README.md) replays, 61,302 texts
give 120,815 distinct contexts. Of these, 109,605 were newly decided,
12 preserve a previous decision and 11,198 remain open. These are
finite tests under specified catalogs. They give no percentage for
PostgreSQL syntax as a whole. The separate [empty-catalog replay](supplied-statements.json)
preserved all 37,385 upstream decisions.

## What determines the result

* In `SELECT abs(m) FROM public.measurements AS m(abs)`, an unqualified
  call can select the first column. The [field certificate](../../../../SQLean/VisibleScalar/RowField.lean)
  excludes competing routines and row identity casts before checking
  for one exposed field. Duplicate fields give `42702`. The typed report
  records the column position in `visibleRowProjections`. A qualified
  routine call searches only its schema. An object in that schema
  must witness its existence before a missing application overload
  can be reported as `42883`.
* In `SELECT public.score(v) FROM (VALUES (1)) AS v(i)`, the argument is
  an anonymous record. The [conversion check](../../../../SQLean/VisibleScalar/RowConversion.lean)
  first selects the nominal row input from the installed signatures.
  The test's four-column table cannot accept this one-column record,
  giving `42846`. The evidence preserves the actual record input types.
  Distinct candidate table identities can make an explicit call ambiguous
  before field conversion. The driver tests defaults, variadics,
  procedure and window calls, and both orders of the application schemas.
* In `SELECT abs(ctid) FROM public.measurements AS ctid`, the argument is
  the system column of type `tid`. The whole row remains available as
  `ctid.*`. The checker excludes a compatible overload only with a
  complete unary signature inventory and no applicable implicit cast.
  It does not assume the same for `tableoid`, whose type has outgoing
  implicit casts.
* In `SELECT count(m) FROM public.measurements AS m(m,flag,label,n)`,
  PostgreSQL stores an aggregate over the first integer column.
  The executable tier checks that column with the aggregate certificate
  and guards against competing application signatures.

The rules assume ordinary tables without inheritance or custom casts,
a complete application routine registry, and stock PostgreSQL types,
operators and collations. Anonymous input rows are restricted to literal
`VALUES` sources. Privileges, function execution and side effects are
outside these static judgments.

## Native checks and remaining cases

The drivers parse and describe each query in both spellings and inspect
stored views for the projected column or selected routine. They avoid
executing the stock routine inventory. The projection and record tests
include 126 body contexts across SQL functions and procedures, PL/pgSQL
functions and procedures, and inline blocks. The drivers check SQL
registration separately from PL/pgSQL first use on an empty test table.
Transactions roll back after the native observations.

The system matrix uses 2,694 routine names, three system attributes
(`ctid`, `xmin`, `cmin`) and two ways to qualify each routine.
Of the 828 names with a complete concrete inventory, `age(xmin)` has an
exact overload and remains open in both spellings. The 11,198 open
contexts include 216 native successes, 54 errors with `42809` and
10,928 with `42883`. Nineteen additional system controls test alias
precedence, type names, application overloads, and other attributes.
Their results are separate from the matrix and the totals above.

## Reproduction

The [local verification record](verification.json) identifies the
executables, Lean trust inputs, source and report hashes. The checks
used PostgreSQL 16.15. Set `PG_BIN` to the matching server binary directory
and run the following from the repository root with psycopg available.
The last three drivers also accept `--prior-binary` for direct replay
against the preceding stock row checkpoint. The first three drivers
use their respective original historical baselines.

```bash
lake -KwarningAsError=true build sqlean
reports=$(mktemp -d)
for name in visible_row_calls visible_stock_row_calls visible_stock_row_misses \
            visible_row_projections visible_derived_row_calls visible_system_row_calls
do
  python3 "scripts/check_${name}_cli.py" --local-bin "$PG_BIN" \
    --report-json "$reports/${name//_/-}.json"
done
python3 scripts/check_visible_row_projection_population.py --reports "$reports" \
  --report-json "$reports/population.json"
```
