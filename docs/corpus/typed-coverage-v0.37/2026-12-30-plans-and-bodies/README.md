# Plans, cursors and embedded bodies on PostgreSQL 16.15

The [nine-table inventory](../2026-12-29-installed-targets/pending-tables.json)
lists ordinary relations from the PostgreSQL regression tests. A
case-insensitive search for those names, including occurrences in
comments and strings, selects 572 accepted non-SELECT inputs with
571 distinct printed forms. The [inventory of outcomes](nonselect.json)
records both runs on that population. It includes the SQL hashes and
source locations of the cases that still defer.

The EXPLAIN and cursor checks below use subsets of these statements.
Each configuration reuses the same inputs. Counts across configurations
overlap. The body and composite tests use separate populations.

## EXPLAIN

The [plan comparison](regression-explain.json) checks all 327 EXPLAIN
inputs in that search. PostgreSQL Parse and Describe were run on both
spellings of each statement. No explained query was executed.

| Supplied catalog | Previously deferred | Newly valid | Newly invalid | Total valid | Total invalid | Still deferred |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Nine tables | 83 | 40 | 1 | 260 | 25 | 42 |
| Same tables and an empty user routine registry | 83 | 40 | 22 | 260 | 46 | 21 |

Both runs retained 242 earlier decisions and corrected two false
rejections at `join.sql:1480` and `subselect.sql:913`. Those two
corrections are included in the valid totals and excluded from the
newly valid column. The first query joins ordinary tables to
`information_schema.column_udt_usage`. The second joins `pg_class`
and `pg_attribute` with a cast to `information_schema.sql_identifier`.
The checker preserves domain identities and the types PostgreSQL
reports to a client.

The [Lean rule](../../../../SQLean/SuppliedExplain.lean) checks the
options and requires a derivation for the query. It passes through the
child error or returns a single `QUERY PLAN` column in the requested
format. This rule excludes ANALYZE. The [50 controls](supplied-plans.json)
cover all four formats, errors, and limits of the supported fragment.
Of the 21 cases still deferred with the empty user routine registry,
PostgreSQL describes 18 and reports `42883` for three.

The table groups the remaining cases by the first deferred check.
Indices refer to the 572-input inventory and start at zero. The last
row lists the three calls that PostgreSQL could not resolve.

| First deferred check | Indices |
| --- | --- |
| LATERAL source | 110, 112, 113, 117, 171, 261 |
| Correlated subquery | 115, 244, 484 |
| Joined sources | 239, 240 |
| Destination namespace or materialization | 566, 568, 569 |
| Record comparison, grouping, window or function signature | 71, 245, 479, 485 |
| Composite field, function signature or grouping key | 189, 318, 452 |

## Cursor state

The [cursor comparison](regression-cursors.json) checks 55 declarations
with an initially empty portal list. The native checks use transaction
boundaries to keep the two states independent.

| Transaction | User routine inventory | Valid | Invalid | Deferred |
| --- | --- | ---: | ---: | ---: |
| Active | Omitted | 53 | 1 | 1 |
| Idle | Omitted | 3 | 51 | 1 |
| Active | Explicitly empty | 53 | 2 | 0 |
| Idle | Explicitly empty | 3 | 52 | 0 |

With an empty user routine registry, the statement at `portals.sql:563`
fails on `nochange(3)` with `42883` even when idle. PostgreSQL analyzes
the call before reporting a missing transaction. The other 54 results
in each state are unchanged. The driver checks 220 native declarations,
880 direct assurance results and 224 CLOSE checks using the emitted
state. Omitting session state still leaves 54 cursor declarations
deferred in the shared inventory.

## Named row types

The [composite comparison](supplied-composite-casts.json) checks 54
query and catalog pairs. It accepts 28 previously deferred casts and
retains four rejections and 22 deferrals. Ten further controls cover
missing or inconsistent catalog information.

For the query below the [earlier SELECT replay](../2026-12-29-regression-scopes/README.md)
lacks a definition for `nestedcomposite`. The same input becomes valid
when a structured type snapshot supplies that type with an attribute
of type `int8_tbl`. An explicitly closed type catalog without the type
yields `42704`. Neither of the original two configurations supplies this
additional information, so their totals remain unchanged.

```sql
SELECT row(i.*::int8_tbl)::nestedcomposite FROM int8_tbl i;
```

## Embedded bodies

The [body comparison](plpgsql-body-context.json) covers 585 PL/pgSQL
occurrences with exactly `{"tables":[],"rawModeVariables":[]}`.
The checker preserves 388 prior decisions. For the other 197 occurrences
(195 distinct definitions), it reuses the decision with an empty table
list only if the registration agrees. That gives 124 additional valid
and 73 additional invalid body results, bringing the totals to 340 and
245. The test checks both spellings at both assurance levels for every
new decision, plus 35 controls with additional context. Some judgments
state conditions on invocation, row types or trigger context. These
counts describe first use separately from successful creation.

The [SQL family check](../../../../scripts/check_sql_polymorphic_families_cli.py)
also verifies `SELECT coalesce($1,$2)` in an SQL function with two
`anyelement` arguments. Both spellings have seven equal-type stock
bindings. An explicit pair of `jsonb` arguments with values NULL and
42 gives a separate successful invocation with result 42.

## Local verification

The [verification record](verification.json) identifies the previous
and current binaries, source inputs, integration drivers and native
server. The [empty-table replay](supplied-statements.json) compares
all 37,385 accepted inputs under that separate assumption. Its judgments
are unchanged. The 572-input inventory has 186 deferrals with tables
alone and 170 with an empty routine registry. Only EXPLAIN results
changed in that shared inventory. The counts for other statement kinds
describe parser output and do not imply new native checks for every
kind.
