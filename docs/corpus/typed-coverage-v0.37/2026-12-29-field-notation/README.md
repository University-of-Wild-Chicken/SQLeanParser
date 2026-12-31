# Derived fields, duplicate column labels and grouping

PostgreSQL 16.15 confirms **3,192 new static decisions**. The parser
accepts 947 previously unsupported contexts and rejects 2,245 with
matching SQLSTATEs. Each context pairs one SQL source with a supplied
catalog and routine search path. The 5,478 contexts contain 2,658
distinct sources.

| Replay | Contexts | New valid | New invalid | Retained |
| --- | ---: | ---: | ---: | ---: |
| [Earlier field probe](visible-system-field-notation.json) | 1,536 | 83 | 193 | 1,260 |
| [Duplicate labels](visible-system-duplicate-fields.json) | 2,592 | 216 | 1,350 | 1,026 |
| [SQL and PL/pgSQL bodies](visible-system-field-notation-bodies.json) | 1,350 | 648 | 702 | 0 |
| **Total** | **5,478** | **947** | **2,245** | **2,286** |

The new rejections include 1,423 ambiguous columns (`42702`),
216 missing columns (`42703`), 360 missing relations (`42P01`)
and 246 missing routines (`42883`). A further 227 earlier rejections
now carry precise SQLSTATEs. They remain in the retained count.

## How an alias list changes lookup

In a catalog with `public.sys_score(anyelement) RETURNS boolean`
visible, compare two partial alias lists.

```sql
SELECT sys_score(d.ctid) AS v
FROM (SELECT 11 AS k, 12 AS ctid) AS d(ctid), (SELECT 3 AS i) AS s;

SELECT sys_score(d.ctid) AS v
FROM (SELECT 11 AS ctid, 12 AS ctid) AS d(other), (SELECT 3 AS i) AS s;
```

In the first query the alias list changes the first label to `ctid`.
The second label is already `ctid`. PostgreSQL reports `42702`
before selecting a routine. In the second query the alias list changes
the first label to `other`, leaving the second column as the unique
integer argument.

Now change the argument to `s.ctid`.

```sql
SELECT sys_score(s.ctid) AS v
FROM (SELECT 11 AS k, 12 AS ctid) AS d(ctid), (SELECT 3 AS i) AS s;
```

The relation `s` has no field named `ctid`. With a visible
`public.ctid(anyelement) RETURNS boolean`, PostgreSQL can apply
that function to the whole row and pass its result to `sys_score`.
Without that function, PostgreSQL looks for a hint about the missing
column. During that search it encounters two fields named `ctid`
in `d` and raises `42702`. Repeating an unrelated label in `d`
leaves the missing-column error `42703` intact.

The [join plan](../../../../SQLean/VisibleScalar/JoinPlan.lean)
tracks duplicate labels separately for each input relation. The
[correlated lookup rules](../../../../SQLean/VisibleScalar/Correlated.lean)
apply the hint search only after checking column and whole-row
references. They search the current query and its ancestors. The tests
exercise all six system-column names, including when a literal subquery
supplies an ordinary column with that name.

## Binding before grouping

```sql
SELECT src.ctid AS tag, pg_catalog.count(d.ctid) AS v
FROM public.measurements AS src CROSS JOIN (SELECT 1 AS ctid) AS d;
```

Here `src.ctid` is a physical column and `d.ctid` is an integer.
The aggregate groups the input, so the ungrouped `src.ctid` makes
the query invalid (`42803`). If `d` has two columns named `ctid`,
the argument lookup fails first (`42702`). The
[mixed projection rule](../../../../SQLean/VisibleScalar/JoinFields.lean)
preserves that order. It also retains the native types of physical
fields in successful projections.

The [supplemental probe](system-field-groups.json) compares output
names and type OIDs for successful queries and diagnostics for failures.
It covers sort expressions, filters, join conditions, nested predicates
and mixed target lists. PostgreSQL confirms 667 acceptances and 853
rejections. Of the 1,520 contexts, 998 were previously unsupported and
522 retained a decision. Thirty retained predicate diagnostics use
`predicate_type` with the boolean requirement corresponding to `42804`.
The probe shares 40 contexts with the first row of the table. Its
counts are excluded from the inventory.

## Scope and evidence

- The [previous audit](../2026-12-29-correlated-calls/system-field-notation.json)
  left 276 cases open. All 276 now have decisions, including 181 cases
  with duplicate labels, 93 ordinary projections and two calls to
  `count` on computed fields.
- The body driver checks 150 query and catalog combinations in nine
  forms. These include quoted SQL functions and procedures, atomic
  blocks, SQL returns, PL/pgSQL functions and procedures, and anonymous
  blocks. The report separates creation from PL/pgSQL first use and
  immediate `DO` execution. The 150 underlying queries are separate
  controls and do not contribute to the 1,350 body decisions.
- The [inventory](population.json) checks disjointness against the
  [previous inventory](../2026-12-29-correlated-calls/population.json).
  The main replays compare both original and printed SQL with PostgreSQL.
  They use stored views and row values to distinguish columns, records,
  computed fields and selected overloads.
- The [upstream comparison](supplied-statements.json) uses an explicit
  empty table catalog for the same 37,385 PostgreSQL-accepted statements.
  The [local verification record](verification.json) identifies the
  parser, test drivers, source hashes and checks repeated after cleanup.
  These results apply to the supplied contexts. They leave other
  subqueries, aggregate forms and application catalogs open.

## Open polymorphic callers from PostgreSQL

The [upstream caller audit](polymorphic-target-callers.json) checks
six definition and query pairs separately from the field inventory.
Each query calls one function twice, once with integer input and once
with numeric input, or with arrays of those types. PostgreSQL accepts
all six queries after installing the corresponding definition.
It returns the same column types and values for both SQL spellings.

| Source | Standalone SELECT with registry | Invocation checked with declaration |
| --- | --- | --- |
| [SQL functions](../../../../fixtures/statement_families/sources/postgres/src/test/regress/sql/polymorphism.sql#L6) | 3 deferred | 3 valid |
| [PL/pgSQL functions](../../../../fixtures/statement_families/sources/postgres/src/test/regress/sql/plpgsql.sql#L1575) | 3 deferred | 3 bodies deferred after valid creation |

The standalone parser receives a registry with one schema-qualified
definition in `public`. Its contract reports `function_signature` for
all six queries. The executable checker also stops at its supported
fragment. These are gaps in coverage, and PostgreSQL accepts the queries.

The declaration replay supplies the same registry and the full
`routineNamedCall`. SQL functions use the existing
[target-list contract](../../../polymorphic-target-list.md).
With the validator catalog supplied, the PL/pgSQL registration checks
pass. The body still requests positional input types. For example,
the same call text on lines 1589 and 1600 of `plpgsql.sql` yields scalar
columns in one installation and array columns in the other. A checker
must specialize each call using the actual installed signature.

## Reproduction

Use the checkout's Lean toolchain and psycopg. Set `PG_BIN` to
the PostgreSQL 16.15 server executable directory. Each replay accepts
an optional `--prior-binary` to compare directly with the earlier CLI.

```bash
lake -KwarningAsError=true build sqlean
reports=$(mktemp -d)
for name in field_notation duplicate_fields field_notation_bodies
do
  python3 "scripts/check_visible_system_${name}_cli.py" --local-bin "$PG_BIN" \
    --report-json "$reports/visible-system-${name//_/-}.json"
done
python3 scripts/check_visible_system_field_notation_population.py --reports "$reports" \
  --binary .lake/build/bin/sqlean --report-json "$reports/population.json"
python3 scripts/audit_visible_system_field_groups.py --local-bin "$PG_BIN" \
  --report-json "$reports/system-field-groups.json"
python3 scripts/audit_polymorphic_target_callers.py --local-bin "$PG_BIN" \
  --report-json "$reports/polymorphic-target-callers.json"
```
