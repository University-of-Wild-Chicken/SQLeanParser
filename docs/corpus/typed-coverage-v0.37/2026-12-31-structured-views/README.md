# A view over a registered composite type

Two adjacent statements in
[create_view.sql](../../../../fixtures/statement_families/sources/postgres/src/test/regress/sql/create_view.sql)
at lines 665 and 666 illustrate a dependency between catalog states.

```sql
CREATE TYPE nestedcomposite AS (x int8_tbl);
CREATE VIEW tt15v AS
  SELECT ROW(i)::nestedcomposite FROM int8_tbl i;
```

The [type declaration](../2026-12-31-supplied-table-creation/README.md)
can use the ordinary table inventory. The view needs the type that
PostgreSQL registers. On a fresh database the view alone fails with
`42704`. After registration PostgreSQL stores a view with one nullable
column named `row` of type `public.nestedcomposite`. The [native and CLI
report](supplied-structured-view.json) records the definition, column
identity and values extracted through the nested row.

## How the catalog changes the decision

The [Lean certificate](../../../../SQLean/SuppliedStructuredView.lean)
checks the view against `tables` and `structuredTypeState` from the
same catalog. The existing [composite cast rule](../../../../SQLean/SuppliedCompositeCasts.lean)
uses the registered type and physical attribute order. A second table
with the same columns has a different row identity. It cannot replace
`int8_tbl` in this derivation.

The certificate checks creation in public and requires evidence for
the destination relation, row type and ordinary array name. The stored
descriptor applies any supplied aliases in order, retaining the
nominal type of each expression. Duplicate names give `42701`. Too
many aliases give `42601`. The report describes the new view without
allocating an OID. Gaps in the namespace inventory, missing type usage
and unverified layouts leave the request deferred.

## Checks against PostgreSQL 16.15

The [driver](../../../../scripts/check_supplied_structured_view_cli.py)
runs the original and canonical statements under rollback. It reads
the registered type, its attributes, the stored view definition and
the rewrite dependency on `public.int8_tbl`. The nested projection
returns five rows, including a duplicate pair and a pair of nulls.
A second registration allocates different OIDs and yields the same
public type identity and view judgment.

| 48 statement and catalog combinations | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| Previous checkpoint | 6 | 1 | 41 |
| With registered view support | 16 | 5 | 27 |

The 14 new decisions include ten positive cases and four alias
errors. The other 34 reports are unchanged. The driver checks 20
fixture statements, 96 typed reports, 192 direct assurance reports
and 46 native observations. The [Lean guards](../../../../Tests/SuppliedStructuredView.lean)
cover successful declarations, alias failures and missing evidence.

The [572-statement comparison](nonselect.json) retains 468 decisions
with nine tables and 511 with an explicitly empty public routine
registry. Each input in that comparison starts independently.
Position 75 stays deferred in both snapshots. The [empty table
replay](supplied-statements.json) covers another 37,385 inputs.
The [verification record](verification.json) identifies the local
executables, tests and results after cleanup.
