# PostgreSQL 16 typed coverage

SQLean targets PostgreSQL 16.15 at commit `f0595c3d839debdb140903621c1b44a4f4d86256`.
The raw grammar has 125 outer statement families. The family gate checks
each registered example twice. The raw parser must reduce its expected family,
and the public typed parser must construct an independent certificate under the
expected statement-specific profile. The report lists all remaining families
without a registered derivation. The current checkpoint has 124 positive families and the unconditional CREATE ASSERTION rejection. A family with a witness can still have many
uncovered alternatives. [Family gate](../scripts/check_postgresql_typed_families.py)

For Lean callers, `SQLean.StatementContract.parsePostgreSQL ctx sql` returns
the pinned grammar derivation, a proof that the registered raw actions accepted it,
the typed parser result on the same source string, and the statement-specific certificate. Its result type retains
the exact input context, including the supplied table and session state.
`StatementContract.parse` also supports the SQL template parameter notation.
[Public API](../SQLean/StatementContract.lean)

## January 2 SELECT and EXPLAIN coverage with supplied objects

The four replays below start from 27 distinct SELECTs and six
EXPLAINs in the PostgreSQL regression suite. They settle 114
previously unsupported cases with the required objects installed.
A case counts one query in one supplied context. Different stored
definitions and sequence states count separately, as do the SELECT
children checked independently of their EXPLAINs. Reprinting the
caller and checking both assurance levels do not multiply the count.
The 14 standalone generic-plan corrections are separate.

## January 2 installed aggregate calls

The [aggregate replay](corpus/typed-coverage-v0.37/2027-01-02-installed-aggregates/README.md)
checks six SELECTs with two renderings of the aggregate definitions.
The 12 earlier deferrals gain descriptors and the 35 controls keep
their earlier judgments. The aggregate's own signature determines
the output. For example, `newsum(four)` returns int4.

## January 2 temporary sequence references

The [sequence replay](corpus/typed-coverage-v0.37/2027-01-02-temporary-sequences/README.md)
resolves `nextval` in a SELECT target or a predicate using a supplied
temporary namespace, sequence inventory and empty public routine
registry. The five upstream statements receive descriptors with both
fresh and exhausted counters. Execution can still raise `2200H`.
All 33 controls retain their prior results.

## January 2 installed plan filters and generic plans

The [filter replay](corpus/typed-coverage-v0.37/2027-01-02-explain-filters/README.md)
covers 18 upstream SELECTs in 72 installed contexts. Each caller
gets a descriptor, including a call whose dynamic command fails
at execution with `22023`. In a separate standalone EXPLAIN replay,
the checker now infers int4 for `$1` in 14 cases previously rejected
for lacking a parameter binding. The two replays preserve 46 and
42 controls respectively.

## January 2 parallel declarations on PL/pgSQL functions

The [parallel function replay](corpus/typed-coverage-v0.37/2027-01-02-parallel-functions/README.md)
covers four distinct plans at five source locations. The same DISTINCT
query runs under two different safety declarations. Checking each
plan and its SELECT with two renderings of the installed definition
resolves 20 previously open contexts. The 43 controls retain their
prior judgments, including an ambiguous ORDER BY.

## January 2 lateral calls over whole rows

The [caller replay](corpus/typed-coverage-v0.37/2027-01-02-lateral-projections/README.md)
checks three SELECTs and three non-executing EXPLAINs from `rangefuncs.sql`.
Each receives a decision with its required helpers installed, with
all three functions installed, and with the same registry reversed.
Six additional variations bring the total to 24 new decisions.
The 27 controls keep their earlier results, including those with
no supplied definitions.

## January 2 PL/pgSQL assignments from bigint

The [assignment comparison](corpus/typed-coverage-v0.37/2027-01-02-query-assignments/README.md)
checks 15 upstream programs and 25 controls in two supplied catalogs.
Ten control bodies gain decisions. The 15 upstream body judgments
and all 40 registration judgments are unchanged. The remaining
control assigns a possibly missing row to a NOT NULL destination.
It raises `22004` on the empty test table.

## January 2 trigger images and nested handlers

The [first-use comparison](corpus/typed-coverage-v0.37/2027-01-02-trigger-rows/README.md)
settles six handler cases and nine INSERT trigger cases. All 69
generated programs register. Under the stated first-use conditions,
27 succeed and 42 fail. The fresh INSERT supplies `NEW.i = 2`.
A separate test fires one trigger over different supplied records.
When the branch runs, PostgreSQL cannot append an entire `probe`
row to a text array. When the branch is skipped, the trigger can
return the input row. Missing images still leave the firing open.

## January 2 SQL wrapper failures and PL/pgSQL exits

The [failure comparison](corpus/typed-coverage-v0.37/2027-01-02-body-failures/README.md)
checks two upstream SQL definitions against two incompatible helpers.
When the row types differ, PostgreSQL cannot find a matching overload
(`42883`). When lookup succeeds but the helper returns text instead
of the required bigint, the SQL validator rejects the wrapper (`42P13`).
Five generated failures also gain decisions.

The PL/pgSQL checker follows the first reachable return or error
through the protected block and the selected handler. Ten further
first uses gain decisions. Across 69 generated controls this gives
23 successes, 31 failures and 15 deferred first uses. All 69 still
register successfully.

## January 2 membership after a PL/pgSQL call

The [membership comparison](corpus/typed-coverage-v0.37/2027-01-02-identity-membership/README.md)
checks the two STABLE identity definitions from `expressions.sql`.
With the helpers installed, 15 calls in IN and NOT IN expressions
gain exact results. Four return TRUE, three return FALSE and eight
return NULL. The bare table list and empty registry retain their
earlier judgments. Text comparison requires a deterministic collation.

## January 2 routine removal by exact input types

The [DROP comparison](corpus/typed-coverage-v0.37/2027-01-02-stock-routine-drops/README.md)
checks the stored input types for 64 additional function and procedure
signatures. With an explicitly empty public registry, these give
`42883` and their generated IF EXISTS variants skip the deletion.
The comparison retains all 290 other upstream judgments in each
registry context. Of 354 routine drops, 342 now have decisions with
an empty table list and 343 with the nine supplied tables.

The remaining cases depend on which types and schemas exist. The
separate closed-name test provides those facts in two databases.
For ten of the same statements the error changes from a missing type
to a missing function when the corresponding type is installed.

## January 2 grouped rows from nested joins

The [whole-row comparison](corpus/typed-coverage-v0.37/2027-01-02-joined-records/README.md)
checks an aliased inner join on the right of INNER or RIGHT JOIN.
It derives the anonymous record's fields, the nullability of the
group key and the bigint result of COUNT. Eighteen generated query
and catalog pairs gain decisions. The original two LEFT JOIN queries
still defer. PostgreSQL 16.15 raises `XX000` for both during Parse.
The 557-query upstream counts are unchanged.

## January 2 SQL wrapper calls and PL/pgSQL first failures

The [body comparison](corpus/typed-coverage-v0.37/2027-01-02-routine-bodies/README.md)
certifies both `extractq2` wrappers in `rangefuncs.sql` when the
helper's SQL definition and input row type are supplied. The
registered helper is checked for a direct projection, with the same
nominal input type and integer result required by the wrapper.

On a separate set of 69 PL/pgSQL controls, 33 first-use decisions
are new. Eleven trigger paths succeed and eleven fail with `42883`.
Five protected calls propagate `42883` and six raise `22012` in a
selected exception handler. All 69 registration judgments stay
unchanged. Twenty-five first uses still defer.

## January 2 populated CHECK validation

The [validation replay](corpus/typed-coverage-v0.37/2027-01-02-check-validation/README.md)
checks 14 populated validations against PostgreSQL 16.15. Nine
succeed and five fail with `23514`. The provider supplies the bound
int4 comparison and complete column values. The same 14 statements
in their earlier catalog states without the expressions still defer.
The cases include the same upstream statement before and after a
DELETE. They count statement and catalog pairs.

## January 2 installed helpers in EXPLAIN and DECLARE

The [installed helper comparison](corpus/typed-coverage-v0.37/2027-01-02-installed-helpers/README.md)
adds plan descriptors for ten upstream joins over an immutable
PL/pgSQL integer identity. It also checks the upstream cursor with
`LIMIT nochange(3)` against the stable SQL helper defined immediately
before it. That declaration and four variants have a conditional
opening with their respective helper installed. Neither the table-only
snapshot nor the empty public routine registry supplies those definitions.

## January 2 read-only declarations

The [read-only replay](corpus/typed-coverage-v0.37/2027-01-02-read-only-cursors/README.md)
adds two concrete openings in an active read-only session. One
query uses FETCH WITH TIES and one uses JOIN USING. With the nine
tables and an empty public routine registry the checker opens 52
of 55 declarations and rejects three, matching PostgreSQL 16.15.
The two new cases already had conditional contracts without session
state, so the shared-snapshot counts below stay unchanged.

## January 2 conditional cursor openings

The [cursor replay](corpus/typed-coverage-v0.37/2027-01-02-cursor-openings/README.md)
checks 55 vendored DECLARE statements against the nine-table snapshot.
For 53, a [Lean certificate](cursor-contract.md#conditional-declarations)
now relates the query descriptor and remaining session requirements
to the exact effect of opening the cursor. One SELECT INTO is invalid.
The remaining LIMIT call needs routine information. Closing the public
routine registry with no definitions excludes that call.

| Shared snapshot, no cursor state | Positive | Invalid | Unsupported | Total |
| --- | ---: | ---: | ---: | ---: |
| Nine tables | 432 | 89 | 51 | 572 |
| Nine tables with empty public routine registry | 445 | 120 | 7 | 572 |

Both positive counts include the 53 conditional openings. The
population consists of native-accepted non-SELECT statements matching
a table name in the source text. It is separate from the initial
catalog replay and the concrete cursor comparisons.

## January 1 constraint-owned indexes

Two upstream [DROP INDEX statements](../fixtures/statement_families/sources/postgres/src/test/regress/sql/alter_table.sql#L293)
now have a static rejection before and after the UNIQUE constraint
changes name. The [ownership check](relation-alter-prerequisites.md#dropping-the-index-of-a-unique-constraint)
uses the preceding ALTER output. The [comparison](corpus/typed-coverage-v0.37/2027-01-01-constraint-index-drop/README.md)
includes five more rejections and 24 unchanged cases. The independent
nine-table replay supplies no such links.

## December 31 constraint renames

The [relation alteration catalog](relation-alter-prerequisites.md#carrying-a-constraint-through-rename)
can now carry a named CHECK or UNIQUE key through ADD, RENAME and DROP.
The same public Lean parser successor results from renaming the key or
its index. The [native comparison](corpus/typed-coverage-v0.37/2026-12-31-constraint-renames/README.md)
checks projections, PostgreSQL addresses and SQLSTATEs. It adds 12
successful transitions and nine rejections across 58 statement and
catalog pairs. The compact replay below still starts each statement
independently, without those heap and dependency facts.

## December 31 cursor LIMIT lookup

The [cursor replay](corpus/typed-coverage-v0.37/2026-12-31-cursor-limits/README.md) rules out a
declaration whose LIMIT expression calls a missing routine in an
explicitly empty public registry. This raises static decisions to
512 of 572 with nine tables and that registry. The tables-only
count stays at 468. A [Lean exclusion](../SQLean/SuppliedCursorCall.lean)
rules out opening the cursor in any state. The actual first error
can still depend on the transaction state.

Of the 60 deferred statements with the empty registry, 53 have
conditional cursor opening requirements. The replay matches each
to an explicit active and idle session by SQL digest and source
location. All 53 open in an active read-write transaction with an
empty portal list. Only three open in an idle session.

## December 31 views over registered composite types

The [registered view replay](corpus/typed-coverage-v0.37/2026-12-31-structured-views/README.md) connects
`CREATE TYPE nestedcomposite AS (x int8_tbl)` to the following
`CREATE VIEW tt15v AS SELECT ROW(i)::nestedcomposite FROM int8_tbl i`.
The [certificate](../SQLean/SuppliedStructuredView.lean) requires
`structuredTypeState` from the catalog after registration. It reuses
the composite cast derivation, checks the new view and array names and
derives the stored attributes after applying column aliases.

Across 48 combinations of SQL and catalog inputs the checker adds
ten valid definitions and four alias errors. The separate nine-table
comparisons remain at 468 and 511 decisions out of 572. Those
snapshots do not establish the presence of the standalone type.

## December 31 single-table maintenance

The [maintenance replay](corpus/typed-coverage-v0.37/2026-12-31-maintenance/README.md) decides ten
more VACUUM and ANALYZE statements in each nine-table catalog. Of
572 non-SELECT inputs, 379 are valid, 89 invalid and 104 deferred.
With the explicitly empty public routine registry, 392 are valid,
119 invalid and 61 deferred.

For a top-level command on a single visible ordinary public table,
the [Lean certificate](../SQLean/SuppliedMaintenance.lean) records
both possible plans. The role either performs the work or gets
warning `01000` and skips the table. For any compatible privilege
inventory, the two-branch report agrees with the full scheduler.
Explicit transaction states retain their existing checks.

## December 31 supplied index definitions

The [index replay](corpus/typed-coverage-v0.37/2026-12-31-index-definitions/README.md) adds 16 valid
definitions under each nine-table snapshot. Of 572 non-SELECT
statements, 369 are valid, 89 invalid and 114 deferred. With an
explicitly empty public routine registry, 382 are valid, 119 invalid
and 71 deferred.

The [Lean certificate](../SQLean/SuppliedIndexDefinition.lean) covers
fresh named indexes on ordinary public tables under the stated owner
and namespace assumptions. The entry remains valid across legal
database layouts using the default tablespace. The CLI exposes the
keys, predicate and creation guard. Explicit index inventories still
determine whether `IF NOT EXISTS` skips creation.

## December 31 table and composite creation

The [creation replay](corpus/typed-coverage-v0.37/2026-12-31-supplied-table-creation/README.md)
resolves four more statements in each of two catalog settings. With nine
tables, 353 statements are valid, 89 invalid and 130 deferred. Adding an
explicitly empty public routine registry gives 366 valid, 119 invalid
and 87 deferred. Each replay starts from the same snapshot for every
one of the 572 non-SELECT inputs.

[Temporary tables](../SQLean/SuppliedTempTable.lean) resolve a bare
`LIKE` source before registration and check visibility afterward. A
new temporary table can hide a public namesake. The
[composite checker](../SQLean/SuppliedCompositeCreation.lean) binds
attributes to a supplied row type or its array, preserving the number
of written dimensions. Both rules require ordinary public tables and
a fresh session namespace. The profile lists the privilege and search
path assumptions for each decision.

## December 31 PL/pgSQL registration with supplied tables

The [registration replay](corpus/typed-coverage-v0.37/2026-12-31-plpgsql-registration/README.md)
decides 15 additional CREATE FUNCTION statements with nine tables and
a complete, empty public routine registry. Of 572 non-SELECT statements,
362 are valid, 119 invalid and 91 deferred. The tables-only count stays
at 438 decisions. Three installed functions fail on their first call.
The checker keeps registration separate from the static body judgment
and from execution, including for SETOF results with a supplied row type.

## December 31 missing routine, rule and policy targets

The [target replay](corpus/typed-coverage-v0.37/2026-12-31-closed-targets/README.md)
covers 572 upstream non-SELECT statements. With nine supplied tables
and a complete, empty public routine registry, 349 are valid, 117 are
invalid and 106 remain deferred. Two new rejections come from a
[composite routine signature](routine-drop-prerequisites.md#composite-input-types-with-an-empty-public-registry)
and a [missing rule target](rule-policy-targets.md#supplied-tables-with-an-empty-public-routine-registry).
All 438 decisions with tables alone are unchanged. The focused tests
also check row policies, guarded routine drops and argument limits.

## December 31 named UNIQUE constraints

The [UNIQUE replay](corpus/typed-coverage-v0.37/2026-12-31-unique-constraints/README.md)
decides 11 previously deferred additions on detailed table snapshots.
Eight other cases use new
[index links](relation-alter-prerequisites.md#named-integer-unique-constraints)
to track a backing B-tree and its dependencies. The test runs an
intervening index rename in PostgreSQL and checks DROP against the
renamed catalog. A separate 375-case comparison tests NULL handling
and duplicate detection on nullable and non-nullable columns.

## December 31 named CHECK constraints

The [integer CHECK replay](corpus/typed-coverage-v0.37/2026-12-31-alter-checks/README.md)
decides 12 previously deferred cases with explicit relation state.
A further 13 cases exercise the new optional
[column values](relation-alter-prerequisites.md#named-integer-check-constraints)
on populated heaps. The compact replay still defers the original
`ALTER TABLE onek` statement because it lacks those table facts.

## December 31 ALTER TABLE parallel worker settings

The [worker option replay](corpus/typed-coverage-v0.37/2026-12-31-parallel-workers/README.md)
adds seven valid judgments among 572 upstream non-SELECT inputs
mentioning the nine supplied tables. With those tables, 349 are valid,
89 are invalid and 134 remain deferred. With an explicitly empty
public routine registry, 349 are valid, 115 are invalid and 108 remain
deferred.

The [option rule](relation-alter-prerequisites.md#parallel-worker-option)
checks SET and RESET on ordinary public heaps and proves that applying
the edit preserves all unrelated options.

## December 31 SQL and PL/pgSQL bodies with supplied tables

The [routine and block replay](corpus/typed-coverage-v0.37/2026-12-31-utility-bodies/README.md)
adds a named composite procedure result, a quoted SQL table creation
function and an anonymous block with literal dynamic commands. The
[routine contracts](routine-body-contract.md#supplied-table-bodies)
distinguish declaration errors from failures at invocation.

Of 572 upstream non-SELECT inputs mentioning the nine supplied tables,
342 are valid, 89 are invalid and 141 remain deferred. With an explicitly
empty public routine registry, 342 are valid, 115 are invalid and 115
remain deferred. The three new judgments are valid in both snapshots.

## December 31 table and materialized view creation

The [table creation replay](corpus/typed-coverage-v0.37/2026-12-31-table-as/README.md)
decides all 15 previously deferred `CreateTableAsStmt` inputs in the
572-statement non-SELECT population. PostgreSQL accepts 13 creations
and reports `42P07` for two existing targets. The nine-table snapshot
then decided 428 statements. With an empty public routine registry, 339
are valid, 115 are invalid and 118 remain deferred.

The [descriptor rule](materialization-ddl.md#supplied-table-descriptors)
handles temporary targets, ordinary tables and materialized views.
The tests cover grouping, implicit conversion for point coordinates,
collation, aliases and the live statistics views.

## December 31 composite rows and temporary views

The [view replay](corpus/typed-coverage-v0.37/2026-12-31-composite-views/README.md)
adds three positive judgments on the same 572 upstream non-SELECT
inputs. The nine-table snapshot decides 413. Adding an explicit empty
public routine registry decides 439, with 326 valid, 113 invalid and
133 deferred. Earlier decisions stay unchanged in both snapshots.

A lateral `VALUES` projection preserves the named row type through
renaming. A correlated `IN` can compare that type against a single
matching row column. Explicit star expansion and a column shadowing
the alias have separate tests. The temporary aggregate view rule
checks the existing descriptor, effective ownership and temporary
namespace when supplied. Its native replay preserves the view and row
type identities across two replacements. One view still needs a type
inventory in the snapshot with the empty routine registry.

## December 31 SQL wrappers and aggregate views

The [view and wrapper replay](corpus/typed-coverage-v0.37/2026-12-31-missing-routine-calls/README.md)
checks an ordered aggregate view and three missing routine calls. Of
572 upstream non-SELECT inputs, 410 have decisions with nine supplied
tables. An explicitly empty public routine registry brings that count
to 436, leaving 136 deferred.

## December 31 parameter inference and composite arguments

The [prepared statement replay](corpus/typed-coverage-v0.37/2026-12-31-parameter-inference/README.md)
resolves five PREPARE statements on nine supplied tables. With an
empty public routine registry, two SQL functions that read composite
arguments also gain decisions. This brings the totals to 409 and 432
decisions, respectively, on the same 572 non-SELECT inputs.

The public Lean API returns a session certificate for a prepared
command. The original AST retains the written parameters. The
`checked` field of the session certificate carries the resolved
transition and resulting registry. The driver compares both source
and printed SQL with the native PostgreSQL descriptors.

## December 31 SQL row results and PL/pgSQL FETCH

The [routine replay](corpus/typed-coverage-v0.37/2026-12-31-row-and-cursor-bodies/README.md)
preserves named table row proofs with compatible routine and namespace
metadata. On 572 non-SELECT statements with nine tables and an empty
user routine registry, it resolves two SQL functions, leaving 147
deferrals. The PL/pgSQL cursor rule checks single-column bigint to
integer assignments and covers two more upstream bodies. Registration,
static assignment eligibility and execution-time overflow are recorded
separately.

## December 31 indexes and maintenance

The [index and maintenance replay](corpus/typed-coverage-v0.37/2026-12-31-indexes-and-maintenance/README.md)
checks 16 regression indexes against a fresh index inventory and a live
tablespace layout. The hash contract adds the sixteenth decision.
In a separate matrix of 840 scalar keys and stock operator classes,
52 definitions pass and 788 fail with SQLSTATE `42804`.

With complete maintenance access and privilege facts, the checker
distinguishes an owner's work from PostgreSQL's warning and skip for a
non-owner. This resolves the four remaining VACUUM ANALYZE commands in
the ten-statement maintenance replay for the non-owner.

## December 31 plan inputs and FETCH WITH TIES

The [updated plan replay](corpus/typed-coverage-v0.37/2026-12-31-plan-inputs/README.md)
resolves 18 more EXPLAIN inputs with the nine tables. The checker now
decides 303 of 327 with those tables alone. An explicitly empty user
routine registry also rules out three additional calls, bringing the
second configuration to 278 valid and 49 invalid. These totals cover
a fixed source cohort and depend on the supplied catalog.

For an ordered query with FETCH WITH TIES, the query and set-operand
derivations exclude a bare NULL count. The static checker reports
SQLSTATE `2201W` for the regression view at `limit.sql:194`. Explicit
casts of NULL to integer or bigint still pass analysis.

## December 30 plans, cursors and routine bodies

The [plan replay](corpus/typed-coverage-v0.37/2026-12-30-plans-and-bodies/README.md)
checks 327 EXPLAIN inputs against PostgreSQL 16.15. It resolves 41 of
83 deferrals with nine supplied tables and 62 of 83 when the caller
also supplies an empty user routine registry. Both configurations fix
two false rejections involving a system view and a domain. The derived
plan descriptor requires valid options and a certificate for the child
query. The new rule excludes EXPLAIN ANALYZE.

With explicit transaction state and no existing portals, 54 of 55
cursor declarations receive decisions with tables alone. The empty
routine registry resolves the last one. A separate structured type
inventory lets the checker verify a cast to a composite containing
a table row. The earlier two table configurations still lack that type.

For an empty table list and an explicitly empty raw variable list,
all 585 PL/pgSQL body occurrences now receive a first-use decision.
The checker keeps the earlier registration judgments. These results
depend on the supplied environment and can include conditional
judgments about invocation, trigger or row context.

## December 29 regression queries with supplied tables

The [nested scope replay](corpus/typed-coverage-v0.37/2026-12-29-regression-scopes/README.md)
retains every decision in the [earlier table replay](corpus/typed-coverage-v0.37/2026-12-29-regression-tables/README.md).
Of 557 PostgreSQL 16.15 SELECTs, 462 are valid, 44 invalid and 51
unsupported with the nine table descriptors. Supplying an explicit
empty user routine registry gives 462 valid, 92 invalid and three
unsupported on the same SQL. The remaining queries require a separate
type inventory or trigger PostgreSQL internal errors.

The new rules bind correlated references across nested SELECTs and
CTEs, check whole-row aggregates and preserve named table row types.
Grouped SELECT INTO uses the certified output to construct the new
table. A closed routine registry can exclude competing overloads for
stock calls that require a relation as input.

A join alias hides its children after the output of USING is formed.
Ordered set-returning projections retain their original output when
sorting on an input column. Grouping and aggregate derivations track
which query owns a reference. Function absence requires checking the
routine inventory, type conversions and applicable row attributes.
The new integration gate compares source and rendered SQL against
PostgreSQL Parse and Describe and checks both public assurance tiers
for every newly decided input.

## December 29 installed functions in SELECT lists and EXPLAIN

The [target replay](corpus/typed-coverage-v0.37/2026-12-29-installed-targets/README.md)
checks 3,814 distinct pairs of a query and a supplied registry against
PostgreSQL 16.15. It resolves 2,360 previously unsupported inputs,
accepting 1,588 and rejecting 772. It corrects the first error in
14 EXPLAIN queries and retains 1,440 classifications. The replay
includes 37 newly decided original PostgreSQL calls. It records
24 execution errors separately from static rejection.

A call over VALUES binds to common column types while each row can
enter or skip a strict body separately. SQL inlining can require
planning checks even when every row would skip execution. Unqualified
calls use the supplied search path. For the supported competing
signatures, the checker records the selected schema or a failed lookup.
[Rules and limits](polymorphic-target-list.md#standalone-targets-over-installed-functions)

The [cumulative inventory](corpus/typed-coverage-v0.37/2026-12-29-installed-targets/installed-target-population.json)
covers 23,221 standalone query and registry pairs over 19,598 SQL texts.
It excludes the separate invocation API that submits a caller with a
declaration. Other catalogs and function signatures remain open.

## December 29 queries over installed functions

The [standalone SELECT replay](corpus/typed-coverage-v0.37/2026-12-29-installed-queries/README.md)
checks 16,940 combinations of a query and a supplied routine registry.
The previous checker decided 3,046. The new checker preserves those
reports and decides the other 13,894. PostgreSQL 16.15 accepts 4,771
of the new cases and reports errors in 8,690 during analysis, 112 during
planning and 321 during execution. The last two groups depend on the
concrete call, including whether the body runs.

The [clause checker](../SQLean/RoutineContract/RangeClauses.lean)
is shared with calls submitted alongside a declaration. It checks the
projected columns, aliases, ordinality, predicates, grouped and aggregate
targets, sorting, DISTINCT ON and page bounds for the supported single
function ranges. Competing definitions and joins between ranges still
fall outside this rule. The [combined inventory](corpus/typed-coverage-v0.37/2026-12-29-installed-queries/installed-query-population.json)
counts 19,407 distinct standalone inputs across the two registry replays
and keeps the declaration checks separate.

## December 29 installed polymorphic functions and procedures

The [registered caller replay](corpus/typed-coverage-v0.37/2026-12-29-polymorphic-callers/README.md)
resolves 2,467 standalone inputs with an explicit routine registry,
including calls in SELECT lists, record projections, functions in
FROM and CALL. Each input pairs the submitted text with its registry.
The checker accepts 1,383 and rejects 1,084. Two accepted calls
overflow only when executed.

The [target list rules](polymorphic-target-list.md) also check the
invocation supplied with a SQL or PL/pgSQL declaration. When a language
snapshot is supplied, the checker compares the registered rows for the
submitted and stored definitions before attaching a body judgment.
Successful creation alone leaves the invocation open.

## December 29 duplicate labels and direct projections

The [field replay](corpus/typed-coverage-v0.37/2026-12-29-field-notation/README.md)
resolves all 276 deferrals from the previous field-notation probe.
A second sample of duplicate labels adds 1,566 decisions and nine
SQL and PL/pgSQL body forms add 1,350. Of 2,286 retained decisions,
227 earlier rejections now report a precise SQLSTATE.

An alias list replaces the first names of the derived output.
For example, `(SELECT 11 AS k, 12 AS ctid) AS d(ctid)` introduces
two fields named `ctid`. Reading `d.ctid` fails with `42702` before
routine lookup. The [join rules](../SQLean/VisibleScalar/JoinPlan.lean)
also track repeated labels in each source for the diagnostic search
that PostgreSQL performs when it cannot find a column. In a correlated
query this search can encounter a duplicate in a parent query.

The [projection rules](../SQLean/VisibleScalar/JoinFields.lean)
retain the first binding error in a mixed target list. If binding
succeeds and a projected `count` groups the input, an ungrouped
physical column raises `42803`. The
[supplemental grouping probe](corpus/typed-coverage-v0.37/2026-12-29-field-notation/system-field-groups.json)
checks grouping, sorting, join conditions and error order separately.
It overlaps the field replay and is excluded from its totals.

## December 29 correlated calls and field notation

The [call replay](corpus/typed-coverage-v0.37/2026-12-29-correlated-calls/README.md)
resolves the previous survey's 566 deferred calls, 42 field references
and 432 SQL and PL/pgSQL bodies. Across the 5,856 tested combinations
of statement and catalog, PostgreSQL 16.15 confirms 398 new valid
judgments, 642 new rejections and 4,816 retained outcomes.

The [scope checker](../SQLean/VisibleScalar/Correlated.lean) proves
that a resolved argument's scope and clause belong to the query at
the reported depth. This distinction affects `count` inside `EXISTS`.
If its argument belongs to a query filtering rows, PostgreSQL rejects
the aggregate there (`42803`). If the outer query owns the argument
and projects the `EXISTS` result, its aggregate can reach the inner
predicate check. A `bigint` cannot serve as that predicate (`42804`).

The [argument checker](../SQLean/VisibleScalar/DerivedArgument.lean)
records ordinary fields, whole rows and computed fields in
`visibleArgumentCalls`. For the supported catalog entries, it proves
that a routine reference and argument type determine one lookup result.
An unqualified column at any visible level takes precedence over a
whole-row name. A qualified field first looks for a column on that
specific relation. A visible function can supply a missing field on
a derived row.

## December 29 correlated system columns

The [correlated query replay](corpus/typed-coverage-v0.37/2026-12-29-correlated-system/README.md)
checks 1,596 SQL sources under two routine search paths. Against PostgreSQL
16.15, it adds 1,188 valid decisions and 1,980 rejections with matching
SQLSTATEs. The remaining 24 decisions were already available. These
counts include SQL and PL/pgSQL bodies in the supplied catalogs.

For an `EXISTS` or `NOT EXISTS` predicate, the
[scope checker](../SQLean/VisibleScalar/Correlated.lean) searches from
the innermost query out. A matching qualifier fixes the relation.
An unqualified name can reach an outer column even when a local table
alias has that name. The checker proves the owner is unique for a
successful lookup and bounds its depth by the number of query levels.
The public report records `relationAlias` and `correlationDepth` on
the call or missing routine. Zero means the argument belongs to the
query containing the call.

The inner query selects an integer literal and may read a single
table or an independent literal subquery. The innermost predicate calls
a scalar routine on one of six physical system columns. This replay
excludes the 48 field-notation controls. The correlated call replay
above counts them separately.

## December 29 comma-separated FROM items

The [list replay](corpus/typed-coverage-v0.37/2026-12-29-join-lists/README.md)
covers 780 SQL sources under two search paths. The checker resolves
1,512 previously unsupported contexts and preserves 48 decisions.
PostgreSQL 16.15 agrees on 366 new acceptances and 1,146 new rejections.
This includes all 144 deferrals in the
[earlier survey](corpus/typed-coverage-v0.37/2026-12-29-system-joins/system-join-lists.json).

The PostgreSQL parser records a comma as `JoinCondition.comma`. Explicit
`CROSS JOIN` keeps `JoinCondition.none`. The
[scope checker](../SQLean/VisibleScalar/JoinPlan.lean) looks up bare
system columns among exposed tables and ordinary fields of each list
item. Each explicit join has its own input scope for `ON`. Correlated
`EXISTS` with a literal target and no local source can see the outer list.
The printed SQL now preserves the first native SQLSTATE in all 1,560 cases.
The previous printer changed it in 1,140 cases.

## December 29 system columns in joined scopes

The [join replay](corpus/typed-coverage-v0.37/2026-12-29-system-joins/README.md)
resolves all 1,920 contexts from the
[previous survey](corpus/typed-coverage-v0.37/2026-12-29-system-windows/system-joins.json)
plus 2,592 SQL and PL/pgSQL bodies, 720 boundary cases and 384 queries
mixing physical fields with routine results. PostgreSQL 16.15 agrees on
2,814 acceptances and 2,802 rejections.

The [join checker](../SQLean/VisibleScalar/Join.lean) resolves each
`ON` clause against its two inputs. An unqualified `ctid` can be
ambiguous there, but the final joined row omits that column. A qualified
reference such as `b.ctid` still names the original table unless a join
alias hides it. The [field checker](../SQLean/VisibleScalar/JoinFields.lean)
tracks nullability on the unmatched side of an outer join. The six comma-list
controls are included in the subsequent list replay. All six report
`42702` in both spellings.

## December 29 windows and aggregate filters

The [window replay](corpus/typed-coverage-v0.37/2026-12-29-system-windows/README.md)
resolves all 1,862 cases left open in the
[previous survey](corpus/typed-coverage-v0.37/2026-12-29-grouping-sets/system-windows.json)
and preserves the 58 earlier missing-routine decisions. The same rules
decide another 2,592 embedded bodies and 744 window boundary cases.
PostgreSQL 16.15 agrees on 2,626 new acceptances and 2,572 new rejections.

The [window checker](../SQLean/VisibleScalar/Window.lean) records the
resolved calls in each clause. It checks placement before resolving a
named reference and checks each frame bound before reading the next.
A window aggregate still needs its arguments available after grouping.
An ordinary aggregate consumes those arguments before grouping. The
[separate controls](corpus/typed-coverage-v0.37/2026-12-29-system-windows/visible-system-window-controls.json)
include five cases where a missing column precedes an inheritance error.
All five now report PostgreSQL's first error, `42703`.

## December 29 grouping sets and DISTINCT

The [grouping sets replay](corpus/typed-coverage-v0.37/2026-12-29-grouping-sets/README.md)
resolves 6,108 previously unsupported contexts, including 2,592 routine
bodies and inline blocks. It preserves 580 earlier missing-routine errors.
The checker resolves grouping expressions before it intersects grouping
sets. A `GROUPING` argument must match a grouping expression even when
the primary key would permit the same reference outside `GROUPING`.
The [key metadata rules](../SQLean/VisibleScalar/KeyMetadata.lean) use
the optional table field `primaryKeyDeferrable` when every grouping set
contains all the key columns. The six original controls still lack that
information. For `DISTINCT ON`, the leading sort keys must match the
selected target entries, including their positions for repeated expressions.

## December 29 grouping with application routines

The [grouping replay](corpus/typed-coverage-v0.37/2026-12-29-system-grouping/README.md)
resolves 7,680 previously deferred checks on PostgreSQL 16.15. It
includes 2,268 SQL and PL/pgSQL bodies. For a single base table, the
[grouping checker](../SQLean/VisibleScalar/Grouping.lean) compares the
selected routine and input attribute across targets, `HAVING`, sorts
and grouping keys. It checks output labels and integer positions in
their respective namespaces before testing for ungrouped columns.

The [earlier survey](corpus/typed-coverage-v0.37/2026-12-29-system-grouping/system-grouping-sets.json)
of grouping sets, `GROUPING` and `DISTINCT` left 1,100 of 1,680 contexts
open. The grouping sets replay above resolves all 1,100. These contexts
are separate from the 7,680 decisions here.

## December 29 competing routines on system columns

The [application overload replay](corpus/typed-coverage-v0.37/2026-12-29-system-applications/README.md)
resolves 16,190 previously unsupported checks. PostgreSQL 16.15 accepts
11,321 and rejects 4,869. The replay includes the 1,792 calls and 14
controls deferred by the previous survey, plus 1,260 routine bodies.

For `age(m.xmin)`, an application signature declared as
`age(xid, integer DEFAULT 1)` can hide the built-in `age(xid)` when
the application schema comes first. The [resolution rule](../SQLean/VisibleScalar/SystemCall.lean)
compares search path positions for identical effective input types.
It then checks exact signatures, visible casts written as calls and
implicit conversions in PostgreSQL order. The grouping replay resolves
the 18 separate controls for calls used as grouping keys.

## December 29 system columns as routine arguments

The [system column replay](corpus/typed-coverage-v0.37/2026-12-29-system-arguments/README.md)
resolves 30,178 previously unsupported static checks. PostgreSQL 16.15
accepts 1,622 and rejects 28,556. The cases include every combination
of six system columns, 3,104 stock routine or type names and two forms
of callee qualification. The replay also checks 1,044 routine bodies,
12 collation controls and 150 surrounding expressions.

In `SELECT age(xmin) FROM public.measurements AS xmin`, the argument
denotes the transaction ID column. The [binding proof](../SQLean/VisibleScalar/SystemCall.lean)
checks column precedence, competing application signatures,
the selected catalog entry and its result type. It distinguishes implicit
OID conversions from casts written as calls. The later overload replay
resolves the 14 additional cases involving application routines and
shadowed types.

## December 29 row projections and anonymous records

The [projection and record replay](corpus/typed-coverage-v0.37/2026-12-29-row-projections/README.md)
adds 5,448 valid decisions and 5,099 rejections confirmed on PostgreSQL
16.15. The tests include 126 embedded body contexts and resolve all
eleven previously deferred row call controls. They also check the
executable result for `count(m)` when a column named `m` shadows a table
alias.

After routine lookup fails, an unqualified call can select a field.
For an anonymous `VALUES` row, overload selection precedes checking the
number and types of fields against the target composite. System columns
such as `ctid` have their own scalar types. The later system column
replay resolves the 11,198 calls left open here, including 216 native
successes.

## December 29 built-in functions of a row

The [stock row call replay](corpus/typed-coverage-v0.37/2026-12-29-stock-row-calls/README.md)
checks 12,392 contexts on 12,389 source texts. Of 12,386 new decisions,
1,370 are valid and 11,016 are errors confirmed by PostgreSQL 16.15.
The tests include 960 SQL definitions, 320 PL/pgSQL definitions checked
at first use and 160 inline blocks. Three valid contracts are unchanged.

Calls on a physical row have to account for named types, field notation
and the effective routine path. For example, if `m` exposes a column
named `abs`, PostgreSQL can interpret `abs(m)` and `abs(m.*)` as column
projections. This checkpoint deferred these two cases and the explicitly
qualified call to an absent `public.count` overload. The projection replay
above resolves all three.

## December 29 explicit row arguments

The [explicit row call replay](corpus/typed-coverage-v0.37/2026-12-29-composite-calls/README.md)
checks 86,682 combinations of a statement, supplied tables, application
signatures and search path. PostgreSQL 16.15 agrees on 86,517 new
positive judgments and 155 new rejections. This includes 360 SQL,
PL/pgSQL and `DO` body checks. Two earlier scalar decisions are unchanged.
Eight controls were deferred at this checkpoint.

An exact argument match requires the physical table identity. A column
named `m` shadows a bare argument `m`, while `m.*` selects the whole row.
An explicit function schema restricts the search to that schema. Tied
effective signatures in `f(m)` raise `42725` even when the table has an
exposed column named `f`.

## December 29 application functions taking table rows

The [composite argument replay](corpus/typed-coverage-v0.37/2026-12-29-composite-lookup/README.md)
resolves 22,441 static checks on previously typed syntax. PostgreSQL
16.15 accepts 22,271 and rejects 170. These include 2,172 SQL
registrations, 724 PL/pgSQL first uses and 362 inline blocks.
The [type-name controls](corpus/typed-coverage-v0.37/2026-12-29-composite-lookup/visible-row-coercions.json)
also correct 12 mistaken rejections of `m.record` on anonymous rows.

When there is no exposed field, an application function with the exact
row type precedes the stock polymorphic or record overload. The checker
uses the relation's physical identity even when its columns have been
renamed. [Precedence tests](corpus/typed-coverage-v0.37/2026-12-29-composite-lookup/composite-precedence.json)
cover defaulted arguments, variadic expansion and competing schemas.
An ambiguous application of `m.f` yields the missing-field error
`42703`. [Explicit calls](corpus/typed-coverage-v0.37/2026-12-29-composite-lookup/composite-calls.json)
such as `f(m)` and `public.f(m.*)` were deferred in 1,408 separate
contexts at that checkpoint. The explicit row call replay includes all of them.

## December 29 whole-row function lookup

PostgreSQL can interpret a missing qualified field as a call on a
complete row. Given a table alias `m`, `m.to_json` first looks for
an exposed column of that name. If there is none, the checker looks
for a routine that accepts the row. With the stock catalog and a
complete application registry containing only scalar declarations,
`m.to_json` can return JSON, `m.abs` gives `42703`, and `m.lag`
gives `42809` because field notation cannot supply an `OVER` clause.

The [whole-row replay](corpus/typed-coverage-v0.37/2026-12-29-row-lookup/README.md)
resolves 43,589 previously unsupported contexts across two search
paths. They include 21,620 SQL definitions, 44 PL/pgSQL routines
at first use and 22 inline blocks. The [input inventory](corpus/typed-coverage-v0.37/2026-12-29-row-lookup/population.json)
separates 165 retained decisions and removes overlaps between body tests.
A [separate test](corpus/typed-coverage-v0.37/2026-12-29-row-lookup/nominal-rows.json)
left 308 cases open at that checkpoint when an application function
accepted the table's own composite type. These figures measure static coverage of typed SQL
with specific catalogs.

## December 29 nested calls and table columns

The [expression tests](corpus/typed-coverage-v0.37/2026-12-29-expression-lookup/README.md)
resolve 203,072 deferrals on already typed inputs. The three new CI
tests account for 287 valid judgments and 155 PostgreSQL errors across
two search paths. These include 138 SQL, 46 PL/pgSQL and 23 inline
body decisions. A [generated replay](corpus/typed-coverage-v0.37/2026-12-29-expression-lookup/trees-all.json)
adds 101,315 valid queries per path. Each query supplies the competing
application signatures and checks the binding of every nested call.

With an application function returning boolean for `abs(integer)`,
`SELECT abs(i) AS v FROM measurements WHERE abs(i) ORDER BY v`
works when `public` comes first. With `pg_catalog` first the filter gets an integer and
PostgreSQL reports `42804`. For a missing qualified column, PostgreSQL
can also try applying a function to the entire row. The
[field notation replay](corpus/typed-coverage-v0.37/2026-12-29-expression-lookup/row-notation.json)
recorded 5,388 deferrals that the subsequent whole-row replay resolves.

## December 29 implicit casts and multiple calls

The [four new tests](corpus/typed-coverage-v0.37/2026-12-29-implicit-lookup/README.md)
cover 9,076 cases under two routine search paths. PostgreSQL and SQLean
agree on 8,876 new valid judgments and 192 new rejections. Eight earlier
decisions remain unchanged. An [additional replay](corpus/typed-coverage-v0.37/2026-12-29-implicit-lookup/all-implicit.json)
covers all 31,928 generated unmarked implicit-cast queries on each path.
After [deduplication](corpus/typed-coverage-v0.37/2026-12-29-implicit-lookup/deduplicated.json)
the tests and replay together resolve 69,318 deferrals, with 68,938 valid
judgments and 380 errors. The new body cases include 120 SQL definitions,
60 PL/pgSQL routines and 30 inline blocks. These are judgments at the
tested stage, with a complete application signature registry.

When `public.abs(integer)` returns boolean and precedes the system
schema, `abs(1) + abs(2)` fails with `42883`. The bare string in
`abs('1')` selects the preferred double precision overload on both paths.
The [binding reports](corpus/typed-coverage-v0.37/2026-12-29-implicit-lookup/boundaries.json)
show each of the seven earlier examples before and after this change.
General polymorphic inference, named arguments and expressions with
caller variables remain outside these rules.

## December 29 variadic arguments, defaults and untyped NULL

The [variadic lookup replay](corpus/typed-coverage-v0.37/2026-12-29-variadic-lookup/README.md)
resolves 67 queries, 52 SQL bodies, 26 PL/pgSQL routine bodies and 13
inline blocks across the existing array and JSON overload tests.
The earlier 151 decisions in those tests remain unchanged. PL/pgSQL
installation still requires separate catalog evidence.

For positional calls with concrete argument types, the parser compares
the supplied and stock signatures after accounting for trailing defaults
and variadic expansion. Within the first schema with an exact match,
a non-expanded declaration has priority. Two equally ranked signatures
produce `42725`. A [three-schema replay](corpus/typed-coverage-v0.37/2026-12-29-variadic-lookup/visible-variadic.json)
checks 216 successful bindings and 16 such errors against PostgreSQL.
A [separate catalog test](corpus/typed-coverage-v0.37/2026-12-29-variadic-lookup/visible-additional.json)
resolves 662 previous deferrals and corrects 47 return types and 18 false
rejections in 776 contexts using 175 function names.

The [bare NULL audit](corpus/typed-coverage-v0.37/2026-12-29-variadic-lookup/visible-unknown.json)
replays 7,138 queries with one to seven untyped arguments on two search
paths. Each path yields 6,944 successful bindings and 194 ambiguities.
A further 80 cases check competing application signatures in SELECT,
SQL, PL/pgSQL and DO. The rule requires at least one candidate that
matches every known argument exactly and a closed set of alternatives
at the requested arity.

## December 29 scalar calls with a supplied search path

For an unqualified call, an exact argument type match can beat an
earlier coercible declaration. When two schemas provide the same input
types, the earlier schema wins. With an explicit empty table list and
a complete routine registry, the parser now reports the selected
signature, schema and result in `visibleRoutine`. The [Lean lookup
proof](../SQLean/VisibleScalar/Lookup.lean) establishes precedence and
uniqueness for this exact match.

The [search path replay](corpus/typed-coverage-v0.37/2026-12-29-visible-overloads/README.md)
resolves all 716 earlier deferrals among 1,765 overload cases. The new
decisions cover 422 queries, 168 SQL bodies, 84 PL/pgSQL routine bodies
and 42 inline blocks. PL/pgSQL registration still requires separate
catalog evidence. A second replay checks 989 signatures in two path
orders, including 17 corrected output types with `public` first.
Neither replay covers general ranking among implicit conversions
with competing application declarations.

## December 29 catalog overload resolution

The [catalog replay](corpus/typed-coverage-v0.37/2026-12-28-catalog-coercions/README.md)
compares **84,354 distinct source programs** in two stock catalog
profiles. Including SQL definitions and separate PL/pgSQL body checks,
69,470 previously unsupported cases now have decisions in a fresh
database and 67,328 with an explicit empty table list. These counts
include 538 new ambiguity diagnoses per profile.

For concrete inputs, the driver enumerates all reachable argument
combinations for 893 fixed signatures across 760 names. It checks
ordinary calls and calls with an explicit VARIADIC marker. PostgreSQL
16.15 accepts 29,662 and reports SQLSTATE `42725` for ten. The parser
matches those outcomes and the successful result descriptors in both
profiles. Another 36,732 definitions exercise six SQL and PL/pgSQL
forms without invoking any generated routine.

The [untyped NULL inventory](corpus/typed-coverage-v0.37/2026-12-28-catalog-coercions/catalog-nulls.tsv)
tracks all 6,878 combinations that replace a nonempty subset of
declared argument types with bare NULL. The
[mixed input replay](corpus/typed-coverage-v0.37/2026-12-28-catalog-coercions/catalog-mixed-nulls.json)
adds 11,072 calls that also require implicit casts or additional
catalog signatures. All 17,950 decisions match PostgreSQL, including
510 ambiguities. Two `convert_from` results now have the correct `C`
collation. The [later search path replay](corpus/typed-coverage-v0.37/2026-12-29-visible-overloads/catalog-cast-overloads.json)
resolves the 176 deferrals for visible application competitors from this test.

## December 28 implicit scalar casts

The [coercion replay](corpus/typed-coverage-v0.37/2026-12-28-scalar-coercions/README.md)
covers 5,244 distinct programs. The fresh catalog resolves 3,530
deferrals and the explicit empty table list resolves 2,943. The first
3,856 programs exercise routine calls in eight statement and body forms.
Under each stock profile, 1,743 statement checks and 616 PL/pgSQL body
checks changed from deferred to decided. The checker distinguishes
overload ambiguity from a missing signature and validates unknown
literals after selecting an input type.

A separate 1,314 projections exercise all implicit source combinations
for 37 fixed signatures. In the fresh catalog, 1,113 deferrals became
valid. With an explicit empty table list, 526 became valid and the 598
queries that reference catalog fields still lack a relation binding.

The last 74 cases check qualified casts, COLLATE and result descriptors.
They resolve 58 deferrals and correct five false acceptances in both
profiles. Five collation lookups remain open.
The [broader survey](corpus/typed-coverage-v0.37/2026-12-28-scalar-coercions/catalog-screen.json)
recorded the 6,122 cases across 607 names now covered by the catalog replay.

## December 28 fixed scalar calls

The [paired replay](corpus/typed-coverage-v0.37/2026-12-28-scalar-variadic/README.md)
covers 13,967 distinct programs. In both the fresh catalog and the
explicit empty schema, 8,433 statements and 3,260 PL/pgSQL bodies
gained decisions. The parser now accounts for the two network overloads
of `trunc` and detects ambiguous unknown literals before conversion.
All 37,385 PostgreSQL-accepted upstream slices retained their verdicts.

A separate [coercion screen](corpus/typed-coverage-v0.37/2026-12-28-scalar-variadic/coercion-screen.json)
originally found 160 deferrals among 192 PostgreSQL-accepted programs, including
`sin(VARIADIC 1)` and ordinary calls embedded in routine bodies.

## December 28 JSON keys, VARIADIC and array result types

The [paired replay](corpus/typed-coverage-v0.37/2026-12-28-json-variadic/README.md)
compares 5,544 distinct source programs and their canonical forms.
The fresh catalog resolves 2,572 deferred statements and 864 PL/pgSQL
bodies. With an explicit empty schema, the parser resolves 2,570
statements and the same 864 bodies. PostgreSQL 16.15 rejects 999 of
the newly decided programs in each profile. The parser also corrects
two `array_prepend` result types involving text and varchar.

The [JSON utility screen](corpus/typed-coverage-v0.37/2026-12-28-json-variadic/json-key-calls.json)
now has decisions for all 552 programs. PostgreSQL accepts 30 of the
previously open `jsonb_delete` calls and rejects eight. A separate
[fixed scalar screen](corpus/typed-coverage-v0.37/2026-12-28-json-variadic/fixed-scalar-screen.json)
identified 192 explicit VARIADIC cases resolved in the fixed scalar replay.
Visible caller-defined overloads can also require additional context.

## December 28 array transformations and JSON calls

The [paired comparison](corpus/typed-coverage-v0.37/2026-12-28-array-json/README.md)
covers `array_cat`, `array_replace`, `to_json`, `to_jsonb`, `jsonb_insert`
and `jsonb_set_lax` in queries, SQL and PL/pgSQL routines and DO.
The parser now decides 2,247 previously deferred checks among 2,824
distinct programs in each profile. PostgreSQL 16.15 accepts 1,716
and rejects 531 at the corresponding stage. In 614 cases the change
is confined to a PL/pgSQL body after successful registration.

All 154 deferrals in the earlier 424-program sample are resolved.
Two JSON projections over VALUES now report conservative nullability.
Unqualified calls can still need overload resolution against supplied
definitions. A [separate screen](corpus/typed-coverage-v0.37/2026-12-28-array-json/json-utilities.json)
identified 38 then-open checks involving `jsonb_delete`, including the
distinction between an ordinary array and an explicit VARIADIC argument.

## December 28 array dimensions, integer widths and scalar inputs

The [comparison](corpus/typed-coverage-v0.37/2026-12-28-scalar-inputs/README.md)
checks 25,323 distinct programs with the fresh catalog and an explicit
empty schema. In each profile PostgreSQL 16.15 accepts 6,389 previously
deferred cases and rejects 16,021 with matching SQLSTATEs. Another 86
results changed. Of the 2,827 other cases, 21 now use direct signature
evidence and 2,806 retain their previous reports.

[Array signatures](../SQLean/SelectContract/ScalarSignatures.lean)
resolve dimension queries on known array types, including calls within
SQL and PL/pgSQL routines. A [separate cast test](corpus/typed-coverage-v0.37/2026-12-28-scalar-inputs/stock-cast-aliases.json)
checks integer widths in the executable checker. [FloatInput](../SQLean/SelectContract/FloatInput.lean)
compares literal values with exact binary32 and binary64 rounding
thresholds. [TemporalBound](../SQLean/SelectContract/TemporalBound.lean)
uses PostgreSQL's Julian arithmetic for ordinal dates and preserves
session conditions when an unknown offset can change the outcome.

## December 28 numeric and temporal range formats

The [input comparison](corpus/typed-coverage-v0.37/2026-12-28-range-formats/README.md)
checks 30,441 distinct programs against PostgreSQL 16.15. Under each
catalog profile, 984 previously unsupported cases are valid and 3,044
are invalid with matching SQLSTATEs. Four numeric diagnostics changed
and 26,409 previous reports stayed identical. This includes all 28,363
inputs from the earlier range audit.

[Numeric conversion](../SQLean/SelectContract/NumericInput.lean)
supports digit separators, radix-prefixed integers, special values and
storage limits. [Temporal bounds](../SQLean/SelectContract/TemporalBound.lean)
use the [date and timestamp scanner](../SQLean/SelectContract/DateTimeFields.lean)
and preserve PostgreSQL's order of field and calendar checks. A finite
timestamptz bound without a known offset can still require session state.

The [182 routine programs](corpus/typed-coverage-v0.37/2026-12-28-range-formats/range-literal-bodies.json)
include SQL functions and procedures, PL/pgSQL functions and procedures,
and anonymous blocks. All 52 PL/pgSQL declarations register. Their bodies
succeed in 22 calls and fail in 30 when the expression is first prepared.
Those 52 body judgments are included in the totals above.

## December 28 range and text-search literals

The [range input rules](../SQLean/SelectContract/RangeLiteral.lean)
distinguish unbounded endpoints from quoted empty strings. PostgreSQL first
compares the bounds, then canonicalizes a nonempty discrete interval. For
example, the upper endpoint of `[1,2147483647]` overflows during conversion
to a half-open `int4range`. The interval `(2147483647,2147483647]` is
already empty, so its conversion succeeds.

The [text-search rules](../SQLean/SelectContract/TsQueryInput.lean)
check lexeme syntax, weights, positions, query operators and phrase
distances. [Search object lookup](../SQLean/InitialCatalog/SearchNames.lean)
resolves quoted names against the stock configuration and dictionary lists.
Application catalogs can have different definitions.

The [paired comparison](corpus/typed-coverage-v0.37/2026-12-28-literal-inputs/README.md)
covers 6,564 distinct source queries. The two stock profiles each resolve
6,236 prior deferrals and preserve 328 decisions. The [original range audit](corpus/typed-coverage-v0.37/2026-12-28-literal-inputs/range-formats.json)
records the 1,997 examples resolved in the next pass. These
counts measure input conversion and catalog resolution for the sampled
queries. Grammar coverage and routine execution have separate checks.

## December 28 array predicates and PL/pgSQL registration

The [parameter analysis](../SQLean/InitialCatalog/SessionParameters.lean)
resolves a quantified comparison against the array element type. For
`SELECT $1 = ANY($2)`, PostgreSQL and SQLean infer `text` and `text[]`.
Reusing `$1` on both sides yields `42P08`. The same analysis handles
supported arrays and session calls that appear only in clauses outside
the SELECT list.

The [comparison with PostgreSQL 16.15](corpus/typed-coverage-v0.37/2026-12-28-declared-arrays/README.md)
covers 4,274 generated queries in both stock profiles. In each profile,
679 previously unsupported queries now have decisions and 3,573
missing-binding diagnostics give way to inferred types or more specific
errors. Thirteen of the rejections still have generic diagnostics.
In a [separate test of 369 declared vectors](corpus/typed-coverage-v0.37/2026-12-28-declared-arrays/declared-predicates.json),
both assurance modes match PostgreSQL on acceptance. These tests include
the stock `oid` and `pg_catalog.oid` spellings.

The [PL/pgSQL registration proof](../SQLean/RoutineContract/RegistryTargets.lean)
links a compiled definition to the unique visible target in a supplied
routine registry. All eight [registration cases](corpus/typed-coverage-v0.37/2026-12-28-declared-arrays/visible-invocation.json)
succeed, including three whose callers fail. The [main replay](corpus/typed-coverage-v0.37/2026-12-28-declared-arrays/open-statements.json)
still has 78 occurrences requiring caller inputs. None of these counts
measures arbitrary routine execution or all PostgreSQL programs.

## December 28 session arrays and calls in SELECT lists

The [session replay](corpus/typed-coverage-v0.37/2026-12-28-session-arrays/README.md)
checks how session functions constrain parameter types. For example,
`SELECT current_schemas($1) @> ARRAY['pg_catalog'::name] AS v` now
infers a Boolean input and a Boolean result. The [array rules](../SQLean/InitialCatalog/SessionArrays.lean)
separate the common element type for a constructor from the requirement
that both arguments of an `anyarray` operator have the same array type.
The [session contract](../SQLean/InitialCatalog/SessionParameters.lean)
handles nested constructors, casts and nine array operators for six
stock element types. The [nested call rules](../SQLean/InitialCatalog/SessionQueries.lean)
also resolve the previously open query with three `pg_collation_for` calls.

Across 8,998 distinct generated queries, each starting catalog gives
1,414 matching result descriptions and 7,584 rejections. Of those,
7,448 match PostgreSQL's SQLSTATE and 136 retain a more general diagnostic.
The separate checker still rejects containment with explicitly supplied
parameter types in the fixed controls.

The [SELECT list rule](../SQLean/RoutineContract/TargetList.lean)
decides the last 17 of 85 supplied routine contexts from the previous
sample. These include packed variadic arguments, mixed named and
positional calls, two PL/pgSQL cases and repeated failures on the same
missing relation. Registration remains a separate check. The main
statement replay still records 146 conditional invocation judgments
across 78 occurrences without caller inputs.

## December 28 catalog parameters and supplied routines

The [catalog replay](corpus/typed-coverage-v0.37/2026-12-28-catalog-parameters/README.md)
decides the two open queries from the 37-statement session sample.
The [parameter rule](../SQLean/InitialCatalog/SessionParameters.lean)
infers a Boolean argument for `current_schemas($1)`. The
[metadata rule](../SQLean/InitialCatalog/DomainMetadata.lean)
reports the undefined column `s` in the literal template `t.typname=%s`.
PostgreSQL also describes the query with a domain name substituted.
Of 1,518 parameterized queries checked through Parse and Describe,
1,468 gain decisions in each starting catalog. A further 21 move from
a missing binding to a descriptor or a specific PostgreSQL error.

The [composite registration rule](../SQLean/PLpgSQL/CompositeRegistration.lean)
validates all 852 registrations with the supplied layouts and preserves
every prior invocation result. With explicit registries, the
[caller replay](corpus/typed-coverage-v0.37/2026-12-28-catalog-parameters/visible-invocation.json)
resolves 68 of 85 contexts. Seventeen still need support for variadics,
PL/pgSQL target lists, multiple failures or mixed notation.
The main replay retains 78 occurrences that need caller information.
A separate [scan](corpus/typed-coverage-v0.37/2026-12-28-catalog-parameters/parameter-open.json)
finds one open collation query among 18 new statements.
A [targeted follow-up](corpus/typed-coverage-v0.37/2026-12-28-catalog-parameters/session-boundaries.json)
also finds 58 unsupported queries and 84 missing binding errors among
189 distinct session queries. PostgreSQL can infer a valid signature
for 48 of those 84, including an array containment fixture.

## December 28 session queries and routine registration

The [session replay](corpus/typed-coverage-v0.37/2026-12-28-session-queries/README.md)
closes the five remaining queries in the 104-statement follow-up sample
in both starting catalogs. The [Lean rule](../SQLean/InitialCatalog/SessionQueries.lean)
checks closed projections, Boolean predicates, independent catalog
subqueries and positional ordering. It retains the collation of a
scalar subquery and uses the stock `name[]` descriptor for `current_schemas`.
Of 44 focused query pairs, 34 gain a decision under each starting catalog.
PostgreSQL agrees on 27 valid descriptors, five lookup errors and two
out-of-range sort positions.

The [caller replay](corpus/typed-coverage-v0.37/2026-12-28-session-queries/supplied-invocations.json)
separates routine creation from first invocation. Nineteen domain
contexts, four row contexts and one registry context now have valid
creation judgments. The supplied types are assumed to exist. The
invocation judgments and their evidence stay the same in all 145
contexts, including seven failed calls. Without caller information
the main sample retains 146 conditional checks across 78 occurrences.

A separate [scan of new test literals](corpus/typed-coverage-v0.37/2026-12-28-session-queries/session-literals.json)
finds 37 PostgreSQL-accepted statements. Two still have an open
judgment in at least one starting catalog. One needs parameter handling
for `current_schemas($1)`. The other is a catalog query template containing
a Python driver placeholder. Counts refer to the literal text before
driver substitution.

## December 28 supplied invocations

The [frozen replay](corpus/typed-coverage-v0.37/2026-12-28-invocation-bindings/README.md)
now has a local statement judgment for all 11,026 typed occurrences in
each starting catalog. The last change admits a subscription request
through the point where PostgreSQL needs the publisher. Its certificate
leaves the remote connection and any catalog change open.

The 78 occurrences that need caller information retain their original
[146 outstanding checks](corpus/typed-coverage-v0.37/2026-12-28-invocation-bindings/invocation-contracts.json).
The [concrete comparison](corpus/typed-coverage-v0.37/2026-12-28-invocation-bindings/supplied-invocations.json)
tests 145 supplied contexts across those occurrences. The parser makes 141
new decisions and preserves four earlier row judgments. Of the 145, 24
still lack an independent registration verdict in the supplied snapshot.

A [separate inventory](corpus/typed-coverage-v0.37/2026-12-28-invocation-bindings/additional-literals.json)
adds 104 raw-accepted statements, all typed. Five session queries defer
in both catalogs. These finite samples do not establish full coverage of
PostgreSQL 16.

## December 28 routine entry and catalog commands

The [static replay](corpus/typed-coverage-v0.37/2026-12-28-routine-entry/README.md)
adds 121 statement decisions and 16 body decisions across the two starting
catalogs. They cover 82 occurrences, of which 81 now have no outstanding
check in either profile. All eight previously deferred PL/pgSQL bodies
have conditional judgments. The dynamic view inspector still needs the
query and search path to check a particular invocation.

Of 11,026 typed occurrences, 11,025 have a statement decision in both
profiles. One subscription needs the local catalog and publisher context.
A separate set of 78 occurrences needs caller information, including
40 dynamic commands, 29 polymorphic calls and nine type or row bindings.
The [invocation contracts](corpus/typed-coverage-v0.37/2026-12-28-routine-entry/invocation-contracts.json)
give the assumptions for each profile and stage. This survey cannot
establish full coverage of PostgreSQL 16.

## December 27 relation commands and name resolution

The [relation replay](corpus/typed-coverage-v0.37/2026-12-27-relation-commands/README.md)
resolves 86 previously open occurrences across 21 AST kinds. It adds
[130 conditional statement verdicts](corpus/typed-coverage-v0.37/2026-12-27-relation-commands/literal-contexts-changes.tsv)
across the fresh and explicit profiles. The checks distinguish catalog
protection, guarded absence, query lookup, and commands with transaction
requirements. The two profiles keep their earlier decisions.

The [remaining 160 occurrences](corpus/typed-coverage-v0.37/2026-12-27-relation-commands/open-statements.json)
comprise 75 statement checks, eight body checks and 77 invocation-only
cases in a fixed survey of 11,026 typed statements. This includes
statements that depend on a concrete dynamic command or caller type.

## December 27 routine analysis and role settings

The [routine replay](corpus/typed-coverage-v0.37/2026-12-27-routine-analysis/README.md)
resolves 94 more occurrences in the same 11,026-statement survey.
The [remaining 246](corpus/typed-coverage-v0.37/2026-12-27-routine-analysis/open-statements.json)
include 161 outer judgments, eight body checks and 77 cases needing
only a caller or invocation environment. Each inline block now has
a compilation result. Registration, compilation and entry are checked
separately, including 46 concrete specializations of seven SQL functions.
The [registry comparison](corpus/typed-coverage-v0.37/2026-12-27-routine-analysis/stock-regtype.json)
also resolves the nine type-name cases from the earlier query replay.

## December 27 stock query analysis

The [query replay](corpus/typed-coverage-v0.37/2026-12-27-query-analysis/README.md)
adds 216 judgments for the 134 previously open query occurrences in
the 11,026-statement literal survey. Each judgment agrees with
PostgreSQL 16.15 Parse and Describe on the SQLSTATE or the ordered
column names and type OIDs. The [Lean checker](../SQLean/InitialCatalog/QueryAnalysis.lean)
covers registry inputs, stock calls, grouped expressions and query
bindings. The [comparison](corpus/typed-coverage-v0.37/2026-12-27-query-analysis/stock-query-analysis.json)
keeps 52 earlier decisions and all 134 application-schema reports intact.

Across profiles, the [open index](corpus/typed-coverage-v0.37/2026-12-27-query-analysis/open-statements.json)
then contained 340 occurrences. Of these, 260 needed an outer or body
judgment and another 80 needed only compilation or invocation checks.
The index lists each SQL text, driver and diagnostic. The separate
[230 variants](corpus/typed-coverage-v0.37/2026-12-27-query-analysis/query-variants.json)
included nine unresolved type-name inputs. Execution of arbitrary
functions and the effects of earlier statements in a script remain
outside this initial catalog comparison.

## December 27 parameter zero, catalog queries and PL/pgSQL calls

The [updated literal survey](corpus/typed-coverage-v0.37/2026-12-27-parameters-and-catalog/README.md)
now has typed ASTs for all 11,026 statement occurrences in 8,891
raw-accepted scripts. The last syntax gap was `SELECT $0::int`. The
[parameter checks](corpus/typed-coverage-v0.37/2026-12-27-parameters-and-catalog/zero-parameters.json)
distinguish an invalid SQL parameter from the PL/pgSQL result variable
in a polymorphic function. They also check which errors take precedence
during analysis, registration and the first call.

The [changes by stage](corpus/typed-coverage-v0.37/2026-12-27-parameters-and-catalog/literal-contexts-changes.tsv)
include new decisions for 219 catalog queries, two inline blocks and 39
PL/pgSQL bodies. The tests send literal client placeholders to PostgreSQL
without substitution. The [catalog results](corpus/typed-coverage-v0.37/2026-12-27-parameters-and-catalog/catalog-query-parameters.json)
compare each new judgment with the server. The explicit empty-table
profile retains 24 earlier relation lookup rejections for queries a live
server can describe. The [invocation results](corpus/typed-coverage-v0.37/2026-12-27-parameters-and-catalog/plpgsql-invocation-context.json)
record 83 concrete bindings. Each of the 39 routines still needs a caller
to supply its real command.

The [statement and body index](corpus/typed-coverage-v0.37/2026-12-27-parameters-and-catalog/literal-contexts-deferred.tsv)
has 394 occurrences. Another 80 have only an [inline compilation or
invocation check](corpus/typed-coverage-v0.37/2026-12-27-parameters-and-catalog/literal-contexts-stages.tsv)
open. Counting each script and ordinal once leaves **474** open
occurrences, down from 694. The [native query observations](corpus/typed-coverage-v0.37/2026-12-27-parameters-and-catalog/remaining-queries.json)
give a starting point for the next 134 queries.

## December 27 remaining statement contexts and wider literal survey

Both profiles now decide all 5,239 raw-accepted texts in the
[additional statement survey](corpus/typed-coverage-v0.37/2026-12-27-statement-contexts/README.md).
The [49 new decisions by SQL text](corpus/typed-coverage-v0.37/2026-12-27-statement-contexts/resolved.tsv)
cover routine and language lookup, session and replication commands,
prepared statements, query expressions and descriptors. The fresh
catalog gained 14 decisions and explicit empty tables gained 44. Nine
texts needed both. All previously reported body judgments are unchanged.

The [wider inventory](corpus/typed-coverage-v0.37/2026-12-27-statement-contexts/literal-contexts.tsv)
collects other SQL literals from the test drivers, including setup commands
and unexpanded templates. The PostgreSQL 16.15 raw parser accepted 8,891
scripts containing 11,026 statement occurrences. SQLean typed 11,025.
The remaining input, `SELECT $0::int`, parses in PostgreSQL before
parameter analysis reports `42P02`.

Each statement uses the same starting catalog without running earlier
commands. The [statement and body index](corpus/typed-coverage-v0.37/2026-12-27-statement-contexts/literal-contexts-deferred.tsv)
contains 654 typed occurrences with an open decision plus the syntax gap.
Accounting for [inline compilation and invocation](corpus/typed-coverage-v0.37/2026-12-27-statement-contexts/literal-contexts-stages.tsv)
raises the total to 694 typed occurrences with an open judgment across
the two profiles. Registration can succeed while a particular invocation
still needs arguments or session state.

## December 27 catalog lookup, table definitions and query destinations

On the [same 5,239 raw-accepted SQL texts](corpus/typed-coverage-v0.37/2026-12-27-catalog-rules/README.md),
the parser now gives static judgments for **5,190 in both profiles**.
All have typed ASTs. Of the 193 previously open texts, 144 gained the
missing judgments. The fresh profile has 14 remaining and the explicit
empty-table profile has 44. Nine occur in both sets, leaving
[49 distinct open texts](corpus/typed-coverage-v0.37/2026-12-27-catalog-rules/additional-comparison.tsv).
All 91 fresh and 81 explicit body judgments are unchanged.

New rules cover object identity during renames, role and foreign object
lookup, types, domains, operators, tables, and the difference between
planning and executing a query with a destination. The fresh catalog
assumes the stock search path and an empty public schema. Some decisions
also require specific stock OIDs or index creation order. The comparison
records four corrections to prior fresh operator diagnostics, two of which
also apply in the explicit profile. These counts measure a sample of
commands from test drivers. They do not establish general SQL or PL/pgSQL
coverage.

## December 27 sequences, conversions, settings, records and bodies

The [comparison across 243 test drivers](corpus/typed-coverage-v0.37/2026-12-27-control-statements/README.md)
covers 5,239 distinct SQL texts accepted by the PostgreSQL 16.15 raw
parser. All have typed ASTs. New static rules resolve **171 of 364**
previously open texts. The fresh database still has 95 open statements
and the explicit empty-table profile has 151. These sets overlap in 53,
leaving [193 distinct texts](corpus/typed-coverage-v0.37/2026-12-27-control-statements/additional-comparison.tsv)
with outstanding checks.

The replay now decides all 91 separately reported bodies in the fresh
database and all 81 in the explicit profile. Registration and invocation
have separate judgments. For example, an empty PL/pgSQL CASE ELSE arm
can reach the end without returning on a NULL argument. For polymorphic
SQL bodies the report lists the checked type bindings and any first-use
errors. These finite results do not establish validity for every caller.

## December 27 stock DDL and routine checks

The [new comparison](corpus/typed-coverage-v0.37/2026-12-27-stock-ddl/README.md)
resolves the 248 distinct SQL texts left open in the
[previous catalog replay](corpus/typed-coverage-v0.37/2026-12-27-catalog-inputs/README.md).
Both profiles now decide all 2,801 typed inputs and 27 separate body checks.
The fresh profile adds 18 decisions. The explicit empty-table profile adds
245 conditional decisions on stock object lookup, operator families,
routine registration and other DDL. Fifteen statements gained decisions
in both contexts. The sample excludes 18 grammar rejections.
External language checks retain their package assumptions. Recursive
PL/pgSQL entry remains conditional on a finite stack budget and the
stated error handling.

## December 27 utility statements and numeric settings

The [utility audit](corpus/typed-coverage-v0.37/2026-12-27-utility-settings/README.md) compares
169 distinct inputs with the previous executable. It resolves 77 cases
with explicit empty tables and 28 of those same cases in the fresh
database. Both profiles now decide all 66 utility environment pairs
and 47 text-search pairs. The later catalog replay resolves the four
remaining hexadecimal or extreme decimal inputs. COPY judgments for files and programs cover the descriptor
and channel permission. Execution remains external.

## December 27 isolation statements

The [isolation replay](corpus/typed-coverage-v0.37/2026-12-27-isolation/README.md)
checks 2,339 statements in 124 files, including 1,401 distinct texts.
All have a typed AST. Independent commands produce 1,074 valid and
1,265 invalid outcomes in the fresh database, and 1,183 valid and
1,156 invalid outcomes with explicit empty tables. Both profiles
decide 22 separate body entries under their stated conditions.
The [changes](corpus/typed-coverage-v0.37/2026-12-27-isolation/changes.tsv)
include privilege and tablespace commands in PL/pgSQL, catalog and
series queries, settings, maintenance, SQL definitions, triggers and
dynamic command arguments. Raw node equality differs for 91 canonical
renderings. Statement tags, typed trees and decisions agree in every case.

## December 27 extension commands

The [extension replay](corpus/typed-coverage-v0.37/2026-12-27-extension-routines/README.md)
decides all 3,121 independent statements in 161 PostgreSQL 16.15 scripts.
The default profile has 747 valid and 2,374 invalid results. With
`{"tables":[]}` there are 1,059 valid and 2,062 invalid results,
including judgments conditional on additional bindings.
The new rules cover routine registration and shell types, parallel
properties, operator dependencies and installed languages. The checks
also reuse definition-time SQL analysis and PL/pgSQL entry conditions
when no registry or session has been provided. The replay leaves
sequential installation and invocation of external implementations open.

## December 27 system views and SQL bodies

The [installation replay](corpus/typed-coverage-v0.37/2026-12-27-views/README.md)
now has static decisions for every one of the 753 independent commands
and the previously deferred SQL array body. The default profile gives
336 valid and 417 invalid judgments. With `{"tables":[]}` the corresponding
counts are 341 and 412, including conditional contracts. The
[extension audit](corpus/typed-coverage-v0.37/2026-12-27-views/extensions.json)
separately measures 3,121 installation and upgrade commands. All produced
typed ASTs. There were 1,063 default deferrals and 2,064 with an explicit
empty table list. These standalone checks do not model sequential installation.

## December 27 privileges and registration

The [earlier installation replay](corpus/typed-coverage-v0.37/2026-12-27-privileges/README.md)
covers 753 commands from five server files. Under the default catalog,
318 are valid, 417 are invalid and 18 views still need a decision. With
`{"tables":[]}`, the counts are 301 valid, 412 invalid and 40 unsupported.
The default judgment for one nested SQL body also remains open. The
[profile guide](installed-privileges.md) describes the 87 privilege changes,
30 internal function registrations, three domains and two rule conflicts
compared with PostgreSQL. It also explains why an out-of-range numeric
literal fails before the surrounding call can bind.

Earlier sections below report results at their respective checkpoints.

## December 27 installation SQL and stock text search

The [installation replay](corpus/typed-coverage-v0.37/2026-12-27-snowball/README.md)
checks 753 statements from five PostgreSQL 16.15 files, separately from
the regression corpus. The [stock text search rules](stock-text-search.md)
resolve 172 inputs per profile. On the 201 Snowball statements, native
execution confirms 117 successes and 84 duplicate mapping errors in
independent transactions. Across the five files, 140 outer statements
still need a default contract and 91 need an explicit empty-table contract.
One default SQL body also remains open inside a valid declaration.

## December 27 PL/pgSQL installed bodies and backend polling

The [installed body replay](corpus/typed-coverage-v0.37/2026-12-27-installed-bodies/README.md)
brings the default body profile to **339 valid under the stated conditions,
246 invalid and zero unsupported** over 585 direct occurrences. In a fresh
database, eight of the last eleven programs fail for a missing type and
three for a missing schema. The parser preserves these errors. A separate
judgment checks each body after supplying its prerequisites. Four succeed
and seven fail. The [source index](corpus/typed-coverage-v0.37/2026-12-27-installed-bodies/upstream-entries.json)
records both stages for each occurrence.

Two additional programs come from psql variable expansion. One waits for
a backend to disappear. The [polling contract](plpgsql-installed-bodies.md#backend-polling)
states the observation bound or checks a supplied sequence of counts.
The same guide shows why quoting a trigger field or dropping the optional
CURRENT keyword can change PL/pgSQL behavior even when the typed trees agree.

## December 27 PL/pgSQL named argument installations

The [argument replay](corpus/typed-coverage-v0.37/2026-12-27-argument-entry/README.md)
checks 16 additional bodies after installing the indicated domain,
composite or scalar type. All 16 retain the fresh CREATE refusal
`42704`. At that checkpoint the default PL/pgSQL profile had **335 valid under the
stated conditions, 239 invalid and 11 unsupported** across 585 direct
occurrences. The [remaining index](corpus/typed-coverage-v0.37/2026-12-27-argument-entry/initial-deferred.tsv)
lists four named functions and seven inline blocks. The
[examples](plpgsql-argument-entry.md) show how the same input can succeed
under one domain and fail under another.

## December 27 PL/pgSQL composite returns

The [composite replay](corpus/typed-coverage-v0.37/2026-12-27-composite-return/README.md)
connects 18 missing result types to checked installations of the same
functions with standalone composites. PostgreSQL refuses all 18 initial
declarations with `42704`. Under the displayed installation and call
conditions, five functions produce rows and 13 raise an error.
At this checkpoint the default report for the 585 direct PL/pgSQL occurrences
contained **319 valid, 239 invalid and 27 unsupported**. The
[open index](corpus/typed-coverage-v0.37/2026-12-27-composite-return/initial-deferred.tsv)
lists 20 named functions and seven inline blocks. The
[examples](plpgsql-composite-return.md) show why a composite can satisfy
`%ROWTYPE` and still fail when scanned.

## December 27 PL/pgSQL signature entry

The [signature replay](corpus/typed-coverage-v0.37/2026-12-27-signature-entry/README.md)
decides the last two nested bodies in the fixed CLI sample. Of 162 bodies,
**124 are valid under their stated conditions and 38 are invalid**.
All 8,953 top-level results are unchanged. Both new judgments require
an installation with a nullable integer domain. The original declarations
still fail with `42704` in a fresh database.

In the separate upstream sample, three `myinteq` definitions gain
conditional results. At that checkpoint the default profile for the
585 direct PL/pgSQL occurrences reported **314 valid, 226 invalid and 45 unsupported**. The
[remaining obligations](corpus/typed-coverage-v0.37/2026-12-27-signature-entry/initial-deferred.tsv)
are indexed by declaration and source position. Read the
[signature guide](plpgsql-signature-entry.md) for the required catalog
and search path. A body judgment under these assumptions leaves the
actual caller unresolved.

## December 27 polymorphic SQL entry

The [paired SQL replay](corpus/typed-coverage-v0.37/2026-12-27-polymorphic-entry/README.md)
decides the six previously open SQL bodies in the CLI sample. Five
typecheck under their stated conditions. One encounters a missing relation
at first use. At that checkpoint the 162 nested bodies comprised **122 valid,
38 invalid and two unsupported**. Both open declarations required
PL/pgSQL signature evidence.

Separately, the [concrete call checker](../scripts/check_sql_entry_vectors_cli.py)
now agrees with PostgreSQL on 29 successful calls and 13 rejections
for those six declarations. See the [entry guide](sql-entry-family.md)
for the installed schema and type assumptions. The upstream source
replay then retained 48 deferred PL/pgSQL bodies.

## December 27 dynamic PL/pgSQL entry

The [CLI body replay](corpus/typed-coverage-v0.37/2026-12-27-session-bodies/README.md)
now reports 117 valid under their stated conditions, 37 invalid and
eight unsupported among 162 nested bodies. The 36 new results cover
functions that receive command text from the caller. Each result checks
every environment in a nonempty list and preserves a separate unresolved
judgment for unknown caller text. The [entry guide](plpgsql-dynamic-entry.md)
shows how to supply other commands. All 8,953 outer verdicts in that sample
and the upstream populations below are unchanged.

## December 27 initial database and routine bodies

The [initial database replay](corpus/typed-coverage-v0.37/2026-12-27-initial-bodies/README.md)
now gives a body verdict for all **434 SQL declaration occurrences**.
It records 253 valid under their stated conditions and 181 invalid.
The 90 newly decided [polymorphic bodies](sql-family-context.md) include
68 whose generated input combinations all typecheck and 22 whose outcomes
depend on the combination. PostgreSQL reproduced 621 successful calls
and 57 specific failures. An unbound caller still has no individual verdict.

Of 585 direct PL/pgSQL occurrences, 311 have valid and 226 have invalid
body results. All [48 outstanding body checks](corpus/typed-coverage-v0.37/2026-12-27-initial-bodies/initial-deferred.tsv)
require an environment in which entry is possible. CREATE fails for 41
and [inline compilation](plpgsql-initial-inline-type.md) fails for seven.
The top-level and explicit empty-table results below are unchanged.

## December 27 PL/pgSQL body contexts

The [direct body replay](corpus/typed-coverage-v0.37/2026-12-27-body-contexts/README.md)
now decides **585 of 585 PL/pgSQL occurrences** with exactly `{"tables":[]}`.
The checker returns 340 valid and 245 invalid. These counts include 181
new decisions and preserve all 404 earlier ones. Direct SQL body results
remain at 291 valid and 143 invalid.

Each new PL/pgSQL answer keeps the earlier obligation in `staticContract`.
Read `bodyContext` and `externalConditions` together. A call can require a
different type layout from the one used for the ordinary-role CREATE check.
The new results cover 133 first uses after stock installation, eight
deferred compilation failures and 40 separate type or schema environments.
At that checkpoint, the initial database had [48 deferred PL/pgSQL bodies](corpus/typed-coverage-v0.37/2026-12-27-body-contexts/initial-deferred.tsv)
and 90 deferred SQL bodies. Population counts overlap with top-level statements.

## December 27 raw fixtures and production witnesses

The [raw replay](corpus/typed-coverage-v0.37/2026-12-27-raw-catalog/README.md)
with `{"tables":[],"rawModeVariables":[]}` now decides **12,413 of 12,413**
distinct accepted raw fixtures and **2,510 of 2,510** nonempty accepted
production witnesses. Two empty scripts are counted separately.
The [new decisions](corpus/typed-coverage-v0.37/2026-12-27-raw-catalog/raw-decisions.json)
cover the last 227 raw deferrals in that context.

| Contract | Valid | Invalid |
| --- | ---: | ---: |
| [Casts and transforms](cast-lookup.md) | 10 | 79 |
| [Role and object edits](role-edit-lookup.md) | 28 | 34 |
| [Wrapped queries](source-lookup.md) | 0 | 41 |
| [Parse and Describe](describe-lookup.md) | 23 | 11 |
| [Inline PL/pgSQL setting](describe-lookup.md#a-bounded-plpgsql-setting-transition) | 1 | 0 |

The [single-parser gate](../scripts/check_supplied_raw_cli.py) checks
this population separately from the initial database and the production
pairs. Every conditional answer depends on its stated catalog assumptions.
The [181 open PL/pgSQL occurrences at that checkpoint](corpus/typed-coverage-v0.37/2026-12-27-raw-catalog/remaining-plpgsql.tsv)
supply the inputs for the later direct body comparison.

## December 27 generated scripts and type names

The [generated catalog replay](corpus/typed-coverage-v0.37/2026-12-27-generated-catalog/README.md)
covers the last 265 deferred scripts and 349 type-name fragments in the
production-pair sample. The table lists the four groups of new decisions.

| Conditional lookup | Valid | Invalid |
| --- | ---: | ---: |
| [Object addresses, owners and security labels](stock-addresses.md) | 7 | 157 |
| [Table declarations, text search and collation](definition-lookup.md) | 8 | 51 |
| [Roles, routine calls and removal](role-routine-lookup.md) | 10 | 32 |
| [Type names with a stock search path](raw-type-requirements.md) | 3 | 346 |

The explicit `{"tables":[],"rawModeVariables":[]}` profile gives
1,811 valid and 4,393 invalid script results, plus three empty scripts.
It gives 106 valid and 356 invalid type-name results. Each new decision
depends on its reported assumptions. Providing `rawModeInitialTypes: false`
leaves unresolved type names open for the caller. A supplied type or
object inventory takes precedence.

## December 27 definitions, expressions and lookups

The [upstream replay](corpus/typed-coverage-v0.37/2026-12-27-definitions-and-lookups/README.md)
decides all **37,385** distinct upstream statements accepted by PostgreSQL
16.15 with `{"tables":[]}`. The 15,881 valid and 21,504 invalid
judgments depend on the assumptions in each report. Native checks cover
the 324 new decisions in both original and canonical SQL.

| Newly decided group | Valid | Invalid |
| --- | ---: | ---: |
| [Expressions and operators](expression-resolution.md) | 27 | 106 |
| [Standalone definitions](standalone-definitions.md) | 23 | 44 |
| [Schemas and query destinations](schema-materialization.md) | 36 | 16 |
| [SQL definitions and inline PL/pgSQL](body-lookup.md) | 1 | 28 |
| [Cursor declarations](cursor-declaration.md) | 5 | 8 |
| [System catalog protection](system-protection.md) | 0 | 12 |
| [Object visibility](object-visibility.md) | 0 | 10 |
| [Maintenance lookups](maintenance-lookup.md) | 3 | 5 |

The 434 SQL body occurrences have 291 valid and 143 invalid results in
this profile. The [PL/pgSQL inventory](corpus/typed-coverage-v0.37/2026-12-27-definitions-and-lookups/remaining-plpgsql.tsv)
records the 181 of 585 direct body occurrences still awaiting a decision.
The [generated script inventory](corpus/typed-coverage-v0.37/2026-12-27-definitions-and-lookups/remaining-generated.tsv)
records 265 of 6,204 nonempty accepted scripts in the default grammar mode.
These populations overlap. Neither measures every possible program.

## December 27 catalog lookups and privileges

The [catalog replay](corpus/typed-coverage-v0.37/2026-12-27-catalog-and-privileges/README.md)
decides **37,061 of 37,385** PostgreSQL-accepted statements (99.1%) with
`{"tables":[]}`. There are 15,786 valid, 21,275 invalid and
[324 deferred statements](corpus/typed-coverage-v0.37/2026-12-27-catalog-and-privileges/remaining-by-node.tsv).
The checker records the additional catalog and session assumptions for
each decision.

| Newly decided group | Valid | Invalid |
| --- | ---: | ---: |
| [System catalogs and views](system-sources.md) | 51 | 15 |
| [Table functions, including a SQL body](table-source-lookup.md) | 2 | 101 |
| [Privileges and ownership](privilege-lookup.md) | 6 | 83 |
| [Event trigger registration and enablement](event-registration.md) | 22 | 1 |
| [Routine attributes](routine-attributes.md) | 20 | 2 |
| [Database, tablespace and library commands](cluster-lookup.md) | 11 | 31 |
| [Session setting lookup](session-lookup.md) | 12 | 14 |

The 371 decisions include 136 SELECTs. The 109 remaining SELECTs
include 45 signature and 31 cast checks. The independent fresh database
replay still yields 9,570 valid and 27,815 invalid results. Of the same
371 inputs, 82 succeed and 289 fail in the fresh database.

## December 27 window queries, catalogs and PL/pgSQL local types

The [window and catalog replay](corpus/typed-coverage-v0.37/2026-12-27-window-and-catalog/README.md)
decides **36,690 of 37,385** PostgreSQL-accepted statements (98.1%) with
`{"tables":[]}`. There are 15,662 valid, 21,028 invalid and
[695 deferred statements](corpus/typed-coverage-v0.37/2026-12-27-window-and-catalog/remaining-by-node.tsv).
Each judgment depends on the catalog and session conditions in the report.

| Newly decided group | Valid | Invalid |
| --- | ---: | ---: |
| [Window inputs and EXPLAIN](window-sources.md) | 4 | 93 |
| [Composite, base and range types](type-transitions.md) | 44 | 23 |
| [Casts and transforms](conversion-transitions.md) | 43 | 5 |
| [Foreign table declarations and imports](foreign-server-lookup.md) | 0 | 29 |
| [Prepared transactions and constraint timing](transaction-lookup.md) | 1 | 22 |
| [Language, conversion and access method handlers](handler-registration.md) | 11 | 5 |
| [Inline PL/pgSQL type checks](inline-types.md) | 4 | 4 |

All 89 previously deferred EXPLAIN inputs now have a judgment. The remaining
245 SELECTs include 51 that need a system catalog snapshot. With the schema
argument omitted, the fresh database comparison still yields 9,570 valid
and 27,815 invalid statements, including 41 valid and 247 invalid among
these same 288 inputs.

## December 27 queries, maintenance and embedded commands

The [query and maintenance replay](corpus/typed-coverage-v0.37/2026-12-27-query-and-maintenance/README.md)
decides **36,402 of 37,385** PostgreSQL-accepted statements (97.4%) with
`{"tables":[]}`. There are 15,555 valid, 20,847 invalid and
[983 deferred statements](corpus/typed-coverage-v0.37/2026-12-27-query-and-maintenance/remaining-by-node.tsv).
The table list leaves routine signatures, session state and other catalog
properties open. Each new decision reports the assumptions it uses.

| Newly decided group | Valid | Invalid |
| --- | ---: | ---: |
| [Scalar operands in SELECT and CREATE VIEW](scalar-operands.md) | 63 | 8 |
| [Catalog maintenance, including one SQL function](catalog-maintenance.md) | 35 | 17 |
| [Schema moves and routine dependencies](move-transitions.md) | 43 | 3 |
| [CREATE TABLE AS EXECUTE and EXPLAIN](prepared-projection.md) | 12 | 1 |
| [Inline PL/pgSQL catalog commands](inline-catalog.md) | 9 | 2 |

The 193 decisions include 62 SELECTs and 9 views. A separate replay
in a fresh database still yields 9,570 valid and 27,815 invalid statements.
Among these same 193 inputs, the fresh database has 58 successes and
135 failures.

## December 27 utility statements and SQL procedures

The [utility replay](corpus/typed-coverage-v0.37/2026-12-27-utility-checks/README.md)
decides **36,209 of 37,385** accepted upstream statements (96.9%) with
`{"tables":[]}`. The checker reports 15,393 valid, 20,816 invalid and
[1,176 deferred statements](corpus/typed-coverage-v0.37/2026-12-27-utility-checks/remaining-by-node.tsv).
The table list alone leaves other catalog entries open. Read the
reported assumptions and the displayed initial state before applying
a result to a different catalog.

| Newly decided group | Valid | Invalid |
| --- | ---: | ---: |
| [Procedure calls, SQL procedure bodies and routine removal](procedure-transitions.md) | 85 | 6 |
| [Publications and subscriptions](replication-transitions.md) | 91 | 23 |
| [Comments, extension membership and security labels](address-transitions.md) | 89 | 15 |
| [Operator classes and families](family-transitions.md) | 85 | 22 |
| [Operators and aggregates](operator-transitions.md) | 40 | 15 |

The two SQL procedure bodies contribute one valid registration and one
`0A000` refusal. The PL/pgSQL body counts are unchanged. The fresh
catalog replay still gives 9,570 valid and 27,815 invalid statements.

## December 27 expression and catalog checks

The [expression and catalog replay](corpus/typed-coverage-v0.37/2026-12-27-expression-and-catalog-checks/README.md)
decides **35,738 of 37,385** accepted statements (95.6%) with
`{"tables":[]}`. There are 15,003 valid, 20,735 invalid and
[1,647 deferred statements](corpus/typed-coverage-v0.37/2026-12-27-expression-and-catalog-checks/remaining-by-node.tsv).
Each statement is independent. The new results record assumptions
about the catalog and installed resources.

| Newly decided group | Valid | Invalid |
| --- | ---: | ---: |
| [Calls and argument binding](call-bindings.md) | 140 | 11 |
| [Type and cast resolution](type-bindings.md) | 93 | 15 |
| [SELECT collations](collation-bindings.md) | 40 | 0 |
| [CREATE COLLATION](collation-bindings.md) | 26 | 14 |
| [Text search creation](search-bindings.md) | 31 | 11 |
| [Text search edits](search-bindings.md) | 24 | 7 |

Of the 315 SELECTs still deferred, 62 need scalar operand checks,
51 need system catalog rows and 45 need function signatures.
The [numeric default checks](domain-transitions.md#numeric-defaults)
also cover explicit unary plus, source type and display scale. The
separate SQL and PL/pgSQL body replays retained their prior results.

## December 27 catalog transitions

With `{"tables":[]}`, the [statement replay](corpus/typed-coverage-v0.37/2026-12-27-catalog-transitions/README.md)
decides **35,326 of 37,385** accepted statements (94.5%). The checker
reports 14,649 valid and 20,677 invalid decisions under explicit catalog
assumptions. Each new report keeps the earlier prerequisites and gives
the effect or refusal in the indicated catalog.

| Newly decided statements | Valid | Invalid |
| --- | ---: | ---: |
| [Renames and ownership](object-transitions.md) | 148 | 17 |
| [Roles](role-transitions.md) | 151 | 2 |
| [Domains](domain-transitions.md) | 93 | 49 |
| [Materialization](materialization-transitions.md) | 69 | 22 |
| [Foreign data wrappers](wrapper-transitions.md) | 29 | 13 |

Of the [2,059 deferred inputs](corpus/typed-coverage-v0.37/2026-12-27-catalog-transitions/remaining-by-node.tsv),
614 are SELECTs, including 173 that still need function signatures.
SQL and PL/pgSQL body decisions stayed unchanged.

## December 27 SELECT bindings and DDL

With `{"tables":[]}`, the [statement replay](corpus/typed-coverage-v0.37/2026-12-27-bindings-and-ddl/README.md)
decides **34,733 of 37,385** accepted upstream statements (92.9%).
There are 14,159 valid and 20,574 invalid decisions under the stated
catalog assumptions. The [2,652 remaining deferrals](corpus/typed-coverage-v0.37/2026-12-27-bindings-and-ddl/remaining-by-node.tsv)
include 614 SELECTs.

| Newly decided statements | Valid | Invalid | Evidence used |
| --- | ---: | ---: | --- |
| [Table declarations](table-declaration-actions.md) | 97 | 238 | Column types, LIKE sources, namespaces and storage options |
| [Calls in FROM](range-actions.md) | 177 | 11 | Signatures, record descriptors and ordinality |
| [Scalar calls](call-resolution.md) | 155 | 15 | Polymorphic families, variadic arguments and defaults |
| [External routines](external-actions.md) | 20 | 63 | Language, type, symbol and loader facts |
| [Extensions](package-file-actions.md) | 46 | 55 | Control files, prerequisites and update paths |
| [ALTER SYSTEM](package-file-actions.md) | 23 | 10 | Parameter registration and effects on ordered file entries |

All 3,514 distinct `CreateStmt` inputs have a decision. This count
excludes CREATE TABLE AS and CREATE FOREIGN TABLE. The initial database
gives different results for many statements. For example, an extension
update can succeed with the previous version installed and fail before
looking for an update script if no version is installed.

## December 27 calls, casts and routines

With `{"tables":[]}`, the [earlier statement replay](corpus/typed-coverage-v0.37/2026-12-27-calls-casts-and-routines/README.md)
decides **33,823 of 37,385** accepted upstream statements (90.5%).
There are 13,641 valid and 20,182 invalid decisions under the stated
catalog assumptions. The [3,562 deferrals](corpus/typed-coverage-v0.37/2026-12-27-calls-casts-and-routines/remaining-by-node.tsv)
include 972 SELECTs.

| Newly decided statements | Valid | Invalid | What the checker uses |
| --- | ---: | ---: | --- |
| [Scalar calls](call-actions.md) | 383 | 110 | Installed signatures, defaults and relation lookup for regclass |
| [Cast expressions](cast-actions.md) | 371 | 0 | Type identities, input behavior, operators and collations |
| [Routine removal](routine-drop-actions.md) | 83 | 0 | Owned overloads and their dependency graph |
| [PL/pgSQL registration](plpgsql-signature-actions.md) | 46 | 23 | Visible nominal types and an enabled validator |
| [SQL definitions](sql-signature-actions.md) | 6 | 5 | Row layouts, UNION positions, callee and sequence lookup |

The 1,027 changes preserve all prior decisions. In the separate initial
database, 23 of these statements succeed and 1,004 fail. For example,
an application function may be visible under a supplied signature
and absent at bootstrap. The PL/pgSQL changes concern registration.
The independent body and first invocation checks are unchanged.

## December 27 extension types, role memberships and definitions

With `{"tables":[]}`, the [earlier statement replay](corpus/typed-coverage-v0.37/2026-12-27-extensions-and-definitions/README.md)
decides **32,796 of 37,385** accepted upstream statements (87.7%).
Of those, 12,752 are valid and 20,044 are invalid under the reported
assumptions. The [4,589 deferrals](corpus/typed-coverage-v0.37/2026-12-27-extensions-and-definitions/remaining-by-node.tsv)
include 1,836 SELECTs. Each new decision previously required more information.

| Additional judgments | Valid | Invalid | What the checker uses |
| --- | ---: | ---: | --- |
| [Named literal casts](type-projection.md) | 258 | 110 | Visible extension or range type, input function and casts |
| [Text search](search-projection.md) | 151 | 0 | Dictionary or configuration visible for each lookup |
| [Role membership](membership-actions.md) | 87 | 2 | Role graph and grant authority, or exclusion of an implicit role |
| [Operators and aggregates](callable-actions.md) | 129 | 24 | Target namespace, type identities and support signatures |
| [SQL routines](sql-signature-actions.md) | 31 | 25 | Domain or composite layout, validator enabled and known relation inventory |
| Total | 656 | 161 | |

The fresh database yields 41 successes and 776 failures on those same
817 statements. For example, an absent type can prevent an input function
from checking a malformed literal. The conditional result describes
analysis after the type resolves. The fresh-database result records
the earlier lookup failure.

## December 27 query bindings and PL/pgSQL registration

The [query and routine replay](corpus/typed-coverage-v0.37/2026-12-27-query-bindings-and-routines/README.md)
decided **31,979 of 37,385** accepted upstream statements (85.5%)
with `{"tables":[]}`. There are 12,096 valid results, including conditional
ones, 19,883 invalid results and [5,406 deferrals](corpus/typed-coverage-v0.37/2026-12-27-query-bindings-and-routines/remaining-by-node.tsv).
The 2,307 additional decisions have explicit catalog conditions.

| New contract | Statements | Required information |
| --- | ---: | --- |
| [Function in FROM](range-projection.md) | 977 | Visible positional signature and result layout |
| [Extension expression](extension-projection.md) | 560 | Literal language, casts, calls and operators |
| [Scalar function projection](function-projection.md) | 345 | Overloads, argument conversions and result types |
| [PL/pgSQL creation](plpgsql-creation-actions.md) | 425 | Namespace, privileges, name vacancy and validator |

In the fresh catalog, all 1,882 queries lack a required routine or type.
The 425 routines can be installed there. The first invocation can still
fail, for example when an embedded query references an absent table.
All previous first-use reports for SQL and PL/pgSQL are unchanged.

## December 27 foreign objects, enum labels and privileges

With `{"tables":[]}`, the [statement replay](corpus/typed-coverage-v0.37/2026-12-27-foreign-enum-and-privileges/README.md)
decided **29,672 of 37,385** accepted upstream inputs (79.4%). It returned
9,789 valid results, 19,883 invalid results and 7,713 deferrals.
The [remaining cases](corpus/typed-coverage-v0.37/2026-12-27-foreign-enum-and-privileges/remaining-by-node.tsv)
are grouped by statement and first diagnostic.

Of the 373 new decisions, 368 give conditional actions. These cover
121 [grants and revocations](extended-acl-actions.md), 105 [server
commands](server-actions.md), 72 [enum declarations and alterations](enum-prerequisites.md)
and 70 [foreign table definitions](foreign-table-creation.md).
Four privilege selections and one foreign table option name preclude
success. The compact checker leaves the first error open when a
catalog lookup might fail earlier.

The fresh catalog gives 33 valid and 340 invalid judgments on those
same 373 inputs. For example, an enum insertion can have a well-defined
effect under a binding that supplies the type and its neighboring label.
A fresh database can still lack the type.

## December 27 user mappings, catalog queries, composite types and locks

The [static replay](corpus/typed-coverage-v0.37/2026-12-27-catalog-actions/README.md)
checked the same 37,385 accepted upstream inputs with `{"tables":[]}`.
The parser decided 29,299 (78.4%) and deferred 8,086.
The 298 new conditional decisions cover 118 [user mappings](mapping-actions.md),
74 [catalog queries](catalog-projection.md), 66 [standalone composite types](composite-creation.md)
and 40 [table lock requests](lock-actions.md). These decisions state the
required bindings and privileges. For example, a table lock request can
be well formed and still fail in a particular transaction.

## December 27 privileges, table constraints and catalog lookups

The [PostgreSQL 16.15 replay](corpus/typed-coverage-v0.37/2026-12-27-search-and-privileges/README.md)
covers all 37,385 accepted upstream statements with typed trees. With
`{"tables":[]}`, 29,001 receive a static decision (77.6%) and 8,384
remain deferred. The 74 additional conditional decisions cover 66
[privilege edits](direct-acl-actions.md) and eight
[exclusion declarations](create-table-copy-and-exclusion.md).

Three separate catalog checks resolve 151 [text search projections](search-projection.md),
17 missing [LIKE sources](create-table-copy-and-exclusion.md) and
12 [PL/pgSQL body calls](plpgsql-registered-call.md). These counts use
different inputs and are excluded from the gain of 74. At that point the
initial catalog left 90 SQL and 48 PL/pgSQL body checks deferred.

## December 26 sequence creation, session settings and syntax

The [focused replay](corpus/typed-coverage-v0.37/2026-12-26-sequence-creation/README.md)
records 129 additional decisions with `{"tables":[]}`. Of 37,385
accepted upstream inputs, 28,927 now have a decision (77.4%) and
8,458 remain deferred. The [sequence check](sequence-creation.md)
adds 56 conditional creation plans and one type rejection. The
[settings check](parameter-effects.md) adds 72 conditional assignments
and resets.

All 11 cases missed by the December 23 follow-up now have typed
trees. The [ALTER TABLE replay](mixed-alter-settings.md) covers mixed
column and storage actions. The [labelled cursor replay](labelled-cursors.md)
checks 22 accepted PL/pgSQL bodies. In the supplied registry, 20
registrations succeed and two still defer.

## December 23 identity sequences, statistics, cursors and roles

The [December 23 replay](corpus/typed-coverage-v0.37/2026-12-23-sequences-and-roles/README.md)
gives typed ASTs for all 37,385 accepted upstream statements. The raw
grammar tests account for all 3,284 productions and 20,985 reachable
adjacent rule pairs. Coverage of rule pairs leaves longer combinations
and the typed translation of individual statements open.

All [32 earlier examples](corpus/typed-coverage-v0.37/2026-12-23-sequences-and-roles/syntax.json)
now have typed trees that survive a second parse. The changes cover
[identity options](identity-sequence-options.md), [ALTER TABLE with
statistics](mixed-alter-statistics.md) and [PL/pgSQL cursor counts](plpgsql-motion-counts.md).
A [separate comparison](corpus/typed-coverage-v0.37/2026-12-23-sequences-and-roles/README.md#confirmed-gaps-outside-the-upstream-corpus)
found 11 accepted inputs without typed trees. One combines `SET NOT NULL`
with `SET STORAGE MAIN`. Another uses `FETCH src.select` to name a cursor.

With `{"tables":[]}`, 28,798 statements receive static decisions (77.0%).
The 159 new [identity effects](named-identity-effects.md) describe how
the result depends on a role lookup and the session's privileges.
With closed schemas, the [operator and aggregate check](operator-drop-lookup.md)
decides 73 further cases that still defer with only the table list.
The [body counts](corpus/typed-coverage-v0.37/2026-12-23-sequences-and-roles/README.md#sql-and-plpgsql-bodies)
remain unchanged. An outer statement can fail before the server resolves
its body.

## December 23 object removal and type lookup

The [object removal replay](corpus/typed-coverage-v0.37/2026-12-23-object-removal/README.md)
retains typed trees for all 37,385 accepted upstream SQL statements.
In a [separate syntax test](corpus/typed-coverage-v0.37/2026-12-23-object-removal/README.md#confirmed-gaps-outside-the-upstream-corpus),
PostgreSQL executed all 32 positive examples. SQLean built 13 typed
trees. Ten identity definitions, six combined ALTER TABLE commands
and three PL/pgSQL MOVE counts were open despite raw grammar
acceptance. The test deliberately selects difficult cases.

With `{"tables":[]}`, 28,639 receive static decisions (76.6%). Of the
392 statements previously deferred on `object_drop.catalog`, 379 now
have [conditional deletion effects](object-removal-effects.md). For
nine [guarded relation and attachment drops](closed-drop.md), the
result depends on schema access. Four remain open.

The [closed type rule](closed-type-drop.md) resolves 127 of 131 DROP
TYPE and DROP DOMAIN commands with a complete inventory for `pg_catalog`
and `public`. Three more resolve when the caller supplies two additional
schemas and their lookup permissions. This comparison uses the same
commands under different catalog assumptions.

## December 23 block-qualified destinations and named SQL cursors

The [destination replay](corpus/typed-coverage-v0.37/2026-12-23-destinations/README.md) retains typed ASTs for
37,385 of 37,385 upstream SQL statements accepted by PostgreSQL 16.15.
All 3,284 source productions and 20,985 reachable adjacent rule pairs
are accounted for in the grammar tests. Embedded PL/pgSQL requires
additional comparisons inside the function body.

PostgreSQL reproduced the original observations on all 68 functions
in the [destination comparison](corpus/typed-coverage-v0.37/2026-12-23-destinations/destinations/README.md).
This closes 20 missing trees and 13 incorrect renderings. Each of those
13 used to reparse to the same incorrect tree. With matching metadata
the [body checker](plpgsql-scoped-destinations.md) decides a separate
set of 92 cases, including 24 missing-field rejections.

With `{"tables":[]}`, the checker decides 28,251 of 37,385 statements
(75.6%). This adds 184 [named cursor effects](cursor-scan-effects.md).
A conditional effect describes the requirements for applying the
operation and how the state changes if they hold. FETCH still requires
a bound portal for its result descriptor.

## December 23 qualified loops and routine registration

The [preceding replay](corpus/typed-coverage-v0.37/2026-12-23-qualified-loops/README.md) accounts for all 3,284
grammar productions and 20,985 reachable adjacent pairs. All 37,385
upstream statements that PostgreSQL accepts have typed trees. Longer
combinations and embedded languages still need separate tests.

The [loop parser](plpgsql-qualified-loops.md) accepts all 40
[qualified loop cases](corpus/typed-coverage-v0.37/2026-12-23-qualified-loops/qualified/README.md), including
the eight missed in the preceding 24-function test. In a separate
[test of nested destinations](corpus/typed-coverage-v0.37/2026-12-23-qualified-loops/frontier/README.md),
33 of 40 functions retained their behavior at that checkpoint. Five had no
typed tree and two moved a destination field into the SQL expression. With matching
catalogs the [body checker](plpgsql-qualified-rows.md) decides 88 of
94 cases, including 21 rejections. In a separate upstream sample,
all 494 [PL/pgSQL registration](plpgsql-fresh-registration.md) judgments
agree with PostgreSQL in an empty application schema. The corresponding
body checks leave 206 open.

With `{"tables":[]}`, the checker decides 28,067 of 37,385 upstream
statements (75.1%). This adds 223 [conditional routine removals](routine-removal-effects.md)
and four [SELECTs](select-obligations.md). Supplying both routine and
type inventories leaves [464 SELECTs](corpus/typed-coverage-v0.37/2026-12-23-qualified-loops/combined.json)
deferred among 13,253.

## December 23 record loops and catalog requirements

The [preceding replay](corpus/typed-coverage-v0.37/2026-12-23-record-loops/README.md) gives typed ASTs for all
37,385 accepted upstream statements. It accounts for all 3,284 grammar
productions and 20,985 reachable adjacent pairs. These are finite tests.
Longer combinations can still expose gaps.

The [loop parser](plpgsql-loop-forms.md) closes all twelve record-loop
gaps in the [54-case comparison](corpus/typed-coverage-v0.37/2026-12-23-record-loops/loops/README.md) and
accepts 26 adjacent inputs. The [body checker](plpgsql-loop-rows.md)
uses the names and positions from RETURNING, CTEs and final projections
when it checks a record field.

With `{"tables":[]}`, 27,840 of 37,385 upstream statements receive
static decisions (74.5%). The 261 additions comprise 258 conditional
[role removals](role-removal.md) and three [recursive queries](select-requirements.md).
When a caller supplies additional inventories, the checker can also
exclude [routine definitions with missing types](signature-inventory.md)
and [SELECTs with missing inputs](corpus/typed-coverage-v0.37/2026-12-23-record-loops/combined.json).

## December 22 procedural writes and role creation

The [preceding replay](corpus/typed-coverage-v0.37/2026-12-22-procedural-mutations/README.md) produces a typed tree for
each of the 37,385 PostgreSQL 16.15 successes in the upstream corpus.
The grammar audit accounts for 3,284 productions and 20,985 reachable
adjacent pairs. Neither count proves that all longer combinations parse.

The [PL/pgSQL parser](plpgsql-mutation-forms.md) closes the 38 gaps
in the [108-case comparison](corpus/typed-coverage-v0.37/2026-12-22-procedural-mutations/combined/README.md).
The [body checks](plpgsql-mutation-rows.md) cover 48 writes with
RETURN QUERY or INTO STRICT, including result types and missing targets.

A [second replay](corpus/typed-coverage-v0.37/2026-12-22-procedural-mutations/loops/README.md) found twelve
syntax gaps at that checkpoint among 54 PostgreSQL successes. Each involves
a record loop over UPDATE or ON CONFLICT DO UPDATE with field targets.

With `{"tables":[]}`, the checker decides 27,579 of the 37,385
accepted upstream statements (73.8%). The 227 additions comprise
224 [role creations](role-creation.md) and three
[recursive queries](required-calls.md). The [routine lookup replay](corpus/typed-coverage-v0.37/2026-12-22-procedural-mutations/select-profiles.json)
also decides 600 of the 9,806 remaining cases when supplied with a
routine registry.

## December 22 COPY and SELECT inputs

The [preceding replay](corpus/typed-coverage-v0.37/2026-12-22-copy-and-signatures/README.md) has typed ASTs for every
accepted statement in the upstream corpus. The grammar inventory covers
all 3,284 productions and 20,985 reachable adjacent pairs. Longer
combinations can expose gaps in the typed parser.

The [COPY comparison](corpus/typed-coverage-v0.37/2026-12-22-copy-and-signatures/grouped.json) now passes all 48
tests of grouped writes, including ten previously missed statements.
A [separate comparison](corpus/typed-coverage-v0.37/2026-12-22-copy-and-signatures/combined/README.md) covers 108
mutations and read controls across six contexts. The parser handles
all 54 direct and SQL-function cases. In PL/pgSQL, 38 statements using
RETURN QUERY or INTO STRICT failed typed parsing at this checkpoint.

With `{"tables":[]}` the checker decides 27,352 of the 37,385 accepted
upstream statements (73.2%). The 132 additions are 112
[CREATE SCHEMA headers](schema-creation-effects.md) and 20
[SELECTs](stock-call-inputs.md). The [richer catalog replays](corpus/typed-coverage-v0.37/2026-12-22-copy-and-signatures/select-profiles.json)
supply additional information for 2,769 of the 10,033 still deferred.
These include 1,382 [missing cast types](required-cast-types.md).

## December 22 field assignments and relation checks

The [earlier replay](corpus/typed-coverage-v0.37/2026-12-22-field-targets/README.md)
produces typed ASTs for all 37,385 upstream inputs accepted by PostgreSQL
16.15. The grammar audit accounts for all 3,284 production entries and
20,985 reachable adjacent rule pairs. Longer combinations remain open.

The [MERGE tests](corpus/typed-coverage-v0.37/2026-12-22-field-targets/merge-fields.json)
cover field targets inside an INSERT arm. The [PL/pgSQL tests](corpus/typed-coverage-v0.37/2026-12-22-field-targets/array-fields.json)
cover assignments such as `a[1].id := 10`. Together these changes
resolve 14 typed parsing gaps. The [procedural rules](plpgsql-array-fields.md)
check the element descriptor, subscripts and assignment. The [mutation rules](writable-with-contract.md#composite-targets-in-insert-and-merge)
resolve the written fields against the supplied composite types.

In a [separate comparison](corpus/typed-coverage-v0.37/2026-12-22-field-targets/grouped/results.json),
PostgreSQL accepts all 48 statements. At this checkpoint the parser handled all 36
direct, PREPARE and EXPLAIN statements. It handled two of twelve COPY
commands. The failures involved UPDATE or ON CONFLICT field assignments
and INSERT commands with a leading WITH.

With `{"tables":[]}`, 27,220 of the upstream statements have static
decisions (72.8%). Of the 265 additions, 178 are [table registrations](standalone-placement.md)
under explicit namespace assumptions and 87 are [SELECT rejections](select-inputs.md)
for missing inputs. The checker still defers 10,165 statements in that context.

## December 22 anchored declarations and relation lookups

The [earlier replay](corpus/typed-coverage-v0.37/2026-12-22-anchored-declarations/README.md)
covers 37,385 upstream inputs accepted by PostgreSQL 16.15. All have
typed trees. The 3,284 production entries and 20,985 reachable adjacent
rule pairs measure grammar coverage. Neither count bounds the number of
longer combinations that can still fail.

In a [separate comparison](corpus/typed-coverage-v0.37/2026-12-22-anchored-declarations/declarations.json)
all 20 blocks with row and cursor declarations now parse, render, reparse
and receive a positive body judgment. The [declaration rules](plpgsql-anchored-declarations.md)
cover row modifiers, initial values and cursor parameters using `%TYPE`
or `%ROWTYPE`. The [array comparison](corpus/typed-coverage-v0.37/2026-12-22-anchored-declarations/array-fields/results.json)
finds 12 typed parsing gaps involving a field after a subscript.
In [standalone SQL](corpus/typed-coverage-v0.37/2026-12-22-anchored-declarations/merge-fields/results.json),
six INSERT targets parse directly. Four of those six parse inside
MERGE. Both failures have a field in the target path.

With `{"tables":[]}`, 26,955 of the upstream statements have static
decisions (72.1%). The 814 additions include 574 [table registrations](isolated-registration.md),
166 [SELECT dependencies](select-dependencies.md), 18 [CREATE SCHEMA](create-schema-contract.md),
35 [CREATE FOREIGN TABLE](foreign-table-prerequisites.md) and 21
[ALTER commands](alter-object-schema-dependencies.md#table-only-schema-moves).
That checkpoint deferred 10,430 statements in that context.

## December 22 compound queries and relation checks

The [earlier comparison](corpus/typed-coverage-v0.37/2026-12-22-perform-sets/README.md)
records typed ASTs for all 37,385 accepted upstream statements. Across
3,284 grammar productions, 3,273 appear in accepted typed examples.
Ten occur on native rejections and one is unreachable from SQL text.
These counts leave combinations of rules unmeasured.

The [PL/pgSQL set operation tests](plpgsql-perform-sets.md) cover seven
direct PERFORM and eight SELECT INTO examples that previously failed
typed parsing. The parser also preserves the typed trees of 432 generated
blocks through rendering. PostgreSQL executes both spellings of each block.

A [declaration test](corpus/typed-coverage-v0.37/2026-12-22-perform-sets/declarations/results.json)
found 16 accepted blocks missing typed trees at that checkpoint. Eight apply modifiers
or initializers to `%ROWTYPE` declarations. Eight use `%TYPE` or `%ROWTYPE`
for cursor parameters. PostgreSQL 16.15 executes this example without
any user tables.

```sql
DO $$
DECLARE r pg_type%ROWTYPE DEFAULT NULL;
BEGIN
  ASSERT r.oid IS NULL;
END $$;
```

With `{"tables":[]}`, the static checker decides 26,141 statements
(69.9%) and defers 11,244. New checks decide 328 [table creations](isolated-table-create.md),
112 [cursor and sequence commands](cursor-dependencies.md) and 114
[publication commands](replication-prerequisites.md#required-publication-tables).
The first group assumes one resolved, writable destination namespace.
All three depend on a complete inventory for the relevant lookups.

## December 22 grouped assignments and object lookups

The [earlier comparison](corpus/typed-coverage-v0.37/2026-12-22-written-assignments/README.md)
has typed ASTs for all 37,385 accepted upstream statements. With
`{"tables":[]}`, the checker decides 25,587 (68.4%) and defers 11,798.
The new decisions cover 223 [object privilege commands](privilege-prerequisites.md#missing-named-relations),
133 [query destinations and refreshes](destination-prerequisites.md#required-source-and-refresh-lookups)
and 183 [renames, comments and security labels](closed-object-targets.md).
Eight unqualified guarded renames can skip a missing target. The other
531 require a relation the supplied inventory rules out.

The [assignment tests](#positioned-writes-with-returning) close 29
typed parsing gaps in PL/pgSQL blocks. The earlier
[PERFORM comparison](corpus/typed-coverage-v0.37/2026-12-22-written-assignments/perform-syntax.json)
recorded seven failures on direct set operations and six passing
derived-table controls. The compound query replay above revisits all 13.

## December 22 cursor and relation targets

The [earlier comparison](corpus/typed-coverage-v0.37/2026-12-22-cursor-targets/README.md)
records typed ASTs for every one of the 37,385 accepted upstream SQL
statements.

With `{"tables":[]}`, the checker decides 25,048 of these statements
(67.0%) and defers 12,337. The new decisions cover 222 [ALTER commands](closed-alter.md#other-relation-targets),
402 [maintenance commands](maintenance-contract.md#missing-required-relations),
263 [rules and policies](rule-policy-targets.md) and 177 [COPY commands](copy-prerequisites.md).
The checker needs a complete inventory of the names each lookup can see.
An absent relation can preclude success even when another error occurs first.

## December 22 positioned writes and missing targets

The [earlier comparison](corpus/typed-coverage-v0.37/2026-12-22-positioned-writes/README.md)
decides 23,984 of 37,385 accepted upstream statements under `{"tables":[]}`.
New [DROP](closed-drop.md) and [trigger](triggers-prerequisites.md)
checks settle 849 commands. The [SQL body judgments](sql-polymorphic-frames.md)
cover the last 16 polymorphic declarations under their stated profiles.
All 90 still require evidence at invocation.

### Positioned writes with RETURNING

The SQL generation tests cover individual rules and adjacent pairs.
The [PL/pgSQL compiler trace](../fixtures/plpgsql_grammar/README.md)
enters all 250 alternatives in PostgreSQL's procedural grammar. Neither
measurement exhausts the combinations of SQL inside a procedural block.

This example previously stopped at `RETURNING`. The public parser now
keeps the returned expressions, the destination and the cursor identity.
The [body checker](plpgsql-positioned-returning.md) accepts the block and
the corresponding `DELETE FROM t WHERE CURRENT OF c RETURNING i INTO x`
with the table supplied.

```sql
CREATE TABLE t(i int);
INSERT INTO t VALUES (2);
DO $$
DECLARE
  x int;
  c CURSOR FOR SELECT i FROM t FOR UPDATE;
BEGIN
  OPEN c;
  FETCH c INTO x;
  UPDATE t SET i = 1 WHERE CURRENT OF c RETURNING i INTO x;
  CLOSE c;
END $$;
```

The [PostgreSQL comparisons](../scripts/check_plpgsql_positioned_returning_cli.py)
cover 52 positioned writes and seven cursor controls outside the pinned
corpus. A checked descriptor cannot establish that FETCH found a row.
An explicit SCROLL with a row lock fails when the portal opens. A cursor
over a different table and an unqualified `RETURNING *` with a second
source remain unsupported in the tested forms.

The [cursor target tests](../scripts/check_plpgsql_cursor_targets_cli.py)
extend this example to 64 spellings and controls that previously failed
to parse. The following replacements for the UPDATE now have typed trees
and valid body judgments.

```sql
UPDATE ONLY t SET i = 1 WHERE CURRENT OF c RETURNING i INTO x;
DELETE FROM ONLY t WHERE CURRENT OF c RETURNING i INTO x;
UPDATE t SET i = 1 INTO x WHERE CURRENT OF c RETURNING i;
DELETE FROM t INTO x WHERE CURRENT OF c RETURNING i;
```

When the only row belongs to a child table, `ONLY t` leaves it alone.
In six additional comparisons on PostgreSQL 16.15, `t` and `t *` affect
the fetched child row and `ONLY t` skips it. Source and rendered SQL
agree on the resulting table, `FOUND` and the returned value.

Both of these updates now have typed assignment groups and valid body
judgments. Each changes the value from 2 to 1 when run separately on
PostgreSQL 16.15 with the same original table and cursor.

```sql
UPDATE t SET (i) = ROW(1) WHERE CURRENT OF c RETURNING i INTO x;
UPDATE t SET (i) = (SELECT 1) WHERE CURRENT OF c RETURNING i INTO x;
```

The [assignment comparison](corpus/typed-coverage-v0.37/2026-12-22-written-assignments/README.md#assignment-syntax)
covers 60 updates. All 60 parse, including the 19 PL/pgSQL blocks
that previously failed. A further 12 pairs of blocks test the position
of `INTO STRICT` in INSERT, UPDATE, DELETE and SELECT. All 24 parse,
including ten that previously failed. The [static rules](plpgsql-written-assignments.md)
require a known assignment width and a checkable source. In particular,
a SELECT with a WHERE clause may yield no row.

## December 22 alteration targets, foreign keys and polymorphic bodies

The [earlier comparison](corpus/typed-coverage-v0.37/2026-12-22-alter-targets/README.md)
decides 23,119 of 37,385 accepted upstream statements with `{"tables":[]}`.
The new [ALTER TABLE](closed-alter.md) and [foreign key](table-creation-prerequisites.md#referenced-tables-and-columns)
rules settle 1,181 commands when the supplied catalog covers all possible
targets. The [SQL operator rules](sql-polymorphic-operators.md) cover 22
declarations at 21 distinct SQL texts. The [PL/pgSQL rules](plpgsql-polymorphic-projection.md)
cover three more bodies. A caller must still supply compatible types.

## December 22 missing tables and routine bodies

The [parent and index comparison](corpus/typed-coverage-v0.37/2026-12-22-stored-targets/README.md)
finds 1,937 new decisions with `{"tables":[]}` and 15,468 deferrals.
The table list must cover all usable [inheritance and partition parents](table-creation-prerequisites.md#required-partition-and-inheritance-parents)
and [index and statistics targets](stored-targets.md). These rules
exclude 1,907 commands even if other object inventories are supplied.
A missing schema can change which error PostgreSQL reports first.

The [SQL array and range rules](sql-polymorphic-containers.md) cover 31
declarations at 30 distinct SQL texts. The [PL/pgSQL record rules](plpgsql-record-alternatives.md)
cover two additional definitions. A call that requires a particular
row type still needs its own descriptor check.

## December 22 privilege inquiries, replication and polymorphic returns

With `{"tables":[]}`, the [privilege and replication checkpoint](corpus/typed-coverage-v0.37/2026-12-22-signatures/README.md)
decides another 116 distinct statements and leaves 17,405 deferred.
The [privilege inquiry rules](privilege-inquiry-overloads.md) select
stock overloads for 55 calls. The [replication rules](replication-prerequisites.md)
identify 42 declarations that cannot succeed, even when the referenced
objects exist. The [SQL projection proof](sql-polymorphic-projection.md)
covers 21 declarations representing 19 distinct SQL texts.
Seven [PL/pgSQL bodies](plpgsql-polymorphic-construction.md) construct
results from resolved arguments. These body judgments keep their
invocation and registration assumptions.

## December 22 aggregate scopes, table declarations and routine bodies

With `{"tables":[]}`, the [aggregate checkpoint](corpus/typed-coverage-v0.37/2026-12-22-aggregate-scopes/README.md)
decides 396 more upstream statements and leaves 17,521 deferred.
[Aggregate and function analysis](supplied-aggregate-analysis.md) accounts
for 305 changes. The [DDL replay](../scripts/check_table_shape_failures_cli.py)
rules out 35 CREATE definitions and 55 multi-action ALTER commands.
The latter assume a closed namespace of standalone tables and their
named indexes. Calls to selected built-ins require the stock signatures
without competing visible overloads.

One [SQL function](sql-session-projection.md) now has a session action plan.
Four [PL/pgSQL returns](plpgsql-polymorphic-return.md) type-check across
their resolved families. A body judgment retains its registration and
invocation assumptions. At this checkpoint the initial catalog left 90 SQL and
48 PL/pgSQL bodies conditional.

## December 22 static checks with supplied tables

The [supplied scope checkpoint](corpus/typed-coverage-v0.37/2026-12-22-supplied-scopes/README.md)
compares the same 37,385 accepted SQL slices under two catalog assumptions.
With `{"tables":[]}`, 46 SELECT and EXPLAIN statements now have
[scope derivations](supplied-query-scopes.md) and 47 CREATE TABLE statements
have [declaration refutations](table-creation-prerequisites.md). That checkpoint left
17,917 statements deferred in that context. The initial catalog still gives
a statement decision for every slice.

[SQL row constructors](sql-row-constructor.md) now resolve 204 cases with
supplied composite descriptors. The [PL/pgSQL FOREACH proof](plpgsql-foreach-rejection.md)
establishes a first-use failure for every resolved array in one more
upstream function. Invocation, installation and top-level statements are
measured separately.

## December 22 grammar pairs and quantified operators

The [grammar checkpoint](corpus/typed-coverage-v0.37/2026-12-22-pair-boundary/README.md) adds 93 typed probes. A [positional grammar audit](production-pair-boundary.md) separates 3,281 excluded combinations from 20,985 with source witnesses. Of the latter, 19,624 appear on at least one input accepted by PostgreSQL in the combined generated replay. A separate 774-statement check compares quantified-operator grouping and canonical raw trees.

## December 22 setting checks, default privileges and routine bodies

The [settings checkpoint](corpus/typed-coverage-v0.37/2026-12-22-setting-hooks/README.md) covers [stock setting checks](setting-hooks.md), [default privilege actions](default-privilege-actions.md), [SQL declaration errors](sql-declaration-exclusions.md) and [empty trigger bodies](plpgsql-trigger-fallthrough.md). It tracks changes on the same generated statements and upstream bodies with only an empty table list supplied. The initial database replay remains separate.

## December 22 transaction modes, role identities and routine calls

The [transaction mode checkpoint](corpus/typed-coverage-v0.37/2026-12-22-running-modes/README.md) checks [changes to a running transaction](running-transaction-modes.md), [role identities in three catalogs](role-catalog-identities.md), [polymorphic aggregate definitions and callers](polymorphic-aggregate-calls.md) and [cached sequence reads in a PL/pgSQL loop](plpgsql-sequence-cache.md). The comparisons pass the relevant transaction state, installed routines or role and sequence inventories to both versions of the parser.

## December 22 time zones, sequences and routine calls

The [time zone checkpoint](corpus/typed-coverage-v0.37/2026-12-22-time-zone-offsets/README.md) checks [decimal time zone offsets](time-zone-offsets.md), [sequence lookups](sequence-lookup.md), [views calling polymorphic functions](polymorphic-view-calls.md) and [prepared parameters in PL/pgSQL](plpgsql-prepared-parameters.md). Five more upstream settings have a decision with just an empty table list. The comparison counts role, relation and routine contexts separately.

## December 22 role selection, relation lookups and routine calls

The [membership checkpoint](corpus/typed-coverage-v0.37/2026-12-22-membership-identities/README.md) checks [role changes after switching identities](membership-identities.md), [relation lookups from rule catalogs](relation-rule-lookup.md), [EXPLAIN for polymorphic SQL calls](polymorphic-explain.md) and [temporary view inspection in PL/pgSQL](plpgsql-view-inspections.md). Each comparison specifies the catalog or invocation facts it requires.

## December 22 numeric defaults, table copies and routine calls

The [numeric defaults checkpoint](corpus/typed-coverage-v0.37/2026-12-22-role-numbers/README.md) checks [numeric role defaults](role-numeric-settings.md), [optional LIKE copies](table-copy-effects.md), [numeric ranges in SQL calls](polymorphic-numeric-ranges.md) and [PL/pgSQL failures before session objects are created](plpgsql-session-failures.md). The comparisons use the indicated role, table and invocation facts.

## December 22 client encoding, table sources and routine calls

The [client encoding checkpoint](corpus/typed-coverage-v0.37/2026-12-22-client-encoding/README.md) covers [client encoding](client-encoding.md), [CREATE TABLE OF and LIKE](table-sources.md), [installed range types in SQL calls](polymorphic-named-ranges.md) and [PL/pgSQL dynamic SQL errors](plpgsql-dynamic-analysis.md). The replay checks both source and canonical spellings under the stated catalog and invocation conditions.

## December 22 role defaults, identity columns and routine calls

The [role defaults checkpoint](corpus/typed-coverage-v0.37/2026-12-22-role-enums/README.md) checks [enum defaults and resets](role-enum-settings.md), [identity columns](relation-identity-lookup.md), [SQL calls with helpers](polymorphic-helper-calls.md) and [numeric PL/pgSQL aggregates](plpgsql-aggregate-numeric.md). Each comparison records the catalog or invocation inputs that determine the result.

## December 22 session settings and routine validation

The [session settings checkpoint](corpus/typed-coverage-v0.37/2026-12-22-fixed-settings/README.md) covers [settings fixed during a session](guc-contract.md#settings-fixed-during-a-session), [routine planner attributes](routine-planner-facts.md), [SQL calls with table inputs](polymorphic-table-calls.md) and [PL/pgSQL scalar inputs](plpgsql-scalar-planning.md). Each comparison states the catalog and invocation facts it uses.

## December 22 cursor bounds, routine ownership and invocation checks

The [cursor checkpoint](corpus/typed-coverage-v0.37/2026-12-22-cursor-cardinality/README.md) covers [cursor cardinality](cursor-cardinality.md), [routine ownership](routine-property-owners.md), [polymorphic calls in a SELECT list](polymorphic-target-list.md) and [decimal fields in PL/pgSQL](plpgsql-composite-numeric.md). Each comparison supplies its own catalog and invocation facts.

## December 22 role defaults, DROP and routine inputs

The [role defaults checkpoint](corpus/typed-coverage-v0.37/2026-12-22-role-booleans/README.md) checks [role defaults](role-boolean-settings.md), [DROP dependency graphs](drop-graph-reuse.md), [polymorphic SQL calls](polymorphic-input-calls.md) and [PL/pgSQL domain initialization](plpgsql-domain-planning.md). These comparisons use the catalog and input assumptions described for each group.

## December 22 system type names, ALTER TABLE and routine calls

The [system type checkpoint](corpus/typed-coverage-v0.37/2026-12-22-system-types/README.md) covers [system type names and array modifiers](raw-type-requirements.md#system-types-and-array-modifiers), [relation owners](relation-owner-lookup.md), [unqualified SQL function calls](polymorphic-search-path.md) and [PL/pgSQL scans](plpgsql-scan-planning.md). A statement may have a fixed result type and succeed under every permitted scan order even when its returned values vary.

## December 22 cursor sessions, role changes and routine inputs

The [cursor session checkpoint](corpus/typed-coverage-v0.37/2026-12-22-cursor-sessions/README.md) extends [cursor declarations and movement](cursor-contract.md), [role changes](role-ddl.md), [mixed NULL inputs to polymorphic SQL calls](polymorphic-mixed-values.md) and [PL/pgSQL series bounds](plpgsql-series-bounds.md). A failed transaction can rule out a cursor operation before the backend looks up its name. A live session may still need a portal inventory.

## December 22 transaction control, renames and routine inputs

The [transaction control checkpoint](corpus/typed-coverage-v0.37/2026-12-22-transaction-control/README.md) covers [transaction phases and constraint timing](transaction-prerequisites.md), [relation and member renames](rename-prerequisites.md), [polymorphic calls over VALUES](polymorphic-values.md) and [PL/pgSQL series planning](plpgsql-series-planning.md). With an empty table list, the checker can now accept `SET CONSTRAINTS ALL DEFERRED` for a live session. Switching to immediate checks can still require pending row or trigger evidence.

## December 22 session identity, extensions and aggregate calls

The [session identity checkpoint](corpus/typed-coverage-v0.37/2026-12-22-identity-actions/README.md) checks [session authorization and role changes](guc-contract.md#session-identity-actions), including logins with a nonstandard default role. With an empty table list and no role inventory, the parser decides 387 of 659 upstream setting commands. Supplied definitions support [aggregate queries over polymorphic functions](polymorphic-aggregates.md), [PL/pgSQL aggregate calls](plpgsql-aggregate-calls.md) and [extension address checks](extension-addresses.md).

## December 22 transaction modes, table declarations and function bodies

The [transaction modes checkpoint](corpus/typed-coverage-v0.37/2026-12-22-transaction-modes/README.md) adds [transaction mode checks](guc-contract.md#transaction-modes). With an empty table list and no session inventory, the checker decides 384 of 659 upstream setting commands, up from 377. Other checks use supplied facts about [table creation](table-creation-prerequisites.md), [grouping in polymorphic SQL functions](polymorphic-grouping.md) and [domain constraints on PL/pgSQL arguments](plpgsql-domain-inputs.md).

## December 22 settings, role changes and function calls

The [settings checkpoint](corpus/typed-coverage-v0.37/2026-12-22-stock-values/README.md) covers numeric settings, enum values, partial DateStyle updates and search paths. With an empty table list, the [stock setting rules](guc-contract.md#stock-setting-actions) now decide 377 of 659 upstream commands, up from 190. The [role checks](session-actions.md#password-presence-and-planner-defaults) cover password changes and persistent planner defaults. With supplied definitions the parser can also check [pagination over an installed function](polymorphic-pagination.md) and [PL/pgSQL calls to a comparison helper](plpgsql-scalar-inputs.md).

## December 21 stock settings and function calls

The [stock settings checkpoint](corpus/typed-coverage-v0.37/2026-12-21-stock-settings/README.md) resolves 4,305 previously deferred test cases. The [stock setting rules](guc-contract.md#stock-setting-actions) cover 290 commands with an empty table list, including 16 generated scripts. Other comparisons supply the database or call context. They check [database-specific role settings](database-role-actions.md), [DISTINCT ON over polymorphic functions](polymorphic-distinct-on.md) and [mixed-width PL/pgSQL arithmetic](plpgsql-composite-inputs.md).

## December 21 role changes, schema privileges and routine calls

The [session actions checkpoint](corpus/typed-coverage-v0.37/2026-12-21-session-actions/README.md) resolves 4,765 previously deferred cases. Five [role changes](session-actions.md) now have decisions with an empty table list. Other comparisons provide session, catalog or invocation details. They check [temporary schemas](temporary-moves.md), [schema privileges](extension-acl.md), [routine argument order](signature-order.md), [polymorphic sorting](polymorphic-order.md) and [PL/pgSQL domain array assignments](plpgsql-domain-arrays.md).

## December 21 routine references and row assignment

The [routine lookup checkpoint](corpus/typed-coverage-v0.37/2026-12-21-routine-lookup/README.md) resolves 4,081 previously deferred cases across [routine references and extension destinations](routine-lookup.md), [column privileges](column-authority.md), [filters on polymorphic functions](polymorphic-filters.md) and [PL/pgSQL composite assignments](plpgsql-composite-into.md). These tests provide specific catalog facts or invocation inputs.

## December 21 schema changes, grants and row streams

The [schema move checkpoint](corpus/typed-coverage-v0.37/2026-12-21-relocations/README.md) resolves 3,522 previously deferred test cases involving [schema moves](schema-relocation.md), [privilege scope](privilege-scope.md), [Boolean targets](polymorphic-predicates.md) and [PL/pgSQL result streams](plpgsql-stream-transfer.md). These comparisons supply catalog or invocation facts. The initial database results remain separate.

## December 21 dependencies and function results

The [dependency checkpoint](corpus/typed-coverage-v0.37/2026-12-21-dependencies/README.md) resolves 3,431 previously deferred cases across five comparisons. Each supplies [object dependencies](object-dependencies.md), [role facts](owner-role-actions.md), [function arguments and projections](polymorphic-projection.md) or [PL/pgSQL scan inputs](plpgsql-scan-transfer.md). Initial database results are measured separately.

## December 21 object lookup, grants and routine calls

The [object lookup checkpoint](corpus/typed-coverage-v0.37/2026-12-21-object-paths/README.md) resolves 3,677 previously deferred cases in five comparisons. They check [object paths](address-lookup.md), [casts and transforms](cast-transform-ddl.md#comments-on-conversions), [object privileges](symbolic-privileges.md), [SQL procedure arguments](polymorphic-procedures.md) and [PL/pgSQL targets](plpgsql-targets.md). These counts use supplied facts and are separate from the initial database totals.

## December 21 type names, grants and polymorphic functions

The [type lookup checkpoint](corpus/typed-coverage-v0.37/2026-12-21-type-paths/README.md) checks [type lookup from a partial ownership inventory](type-paths.md), [grants by non-owners](privilege-authority.md), [positional SQL targets](polymorphic-targets.md) and [PL/pgSQL calls in FROM](plpgsql-range.md). The [paired comparison](corpus/typed-coverage-v0.37/2026-12-21-type-paths/focused-comparison.json) separates gains with registered inputs from the empty table list replay.

## December 21 prepared commands and routine execution

The [prepared command checkpoint](corpus/typed-coverage-v0.37/2026-12-21-execution/README.md) checks [prepared destinations](destination-prerequisites.md#prepared-statements-before-placement), [owner revocations](owner-acl-transitions.md#revocation-without-column-acls), [SQL functions in FROM](polymorphic-from.md) and [dynamic PL/pgSQL loops](plpgsql-dynamic-sql.md#protected-for-in-execute). The [comparison](corpus/typed-coverage-v0.37/2026-12-21-execution/focused-comparison.json) accounts for both new decisions and three errors reopened after testing different default tablespaces.

## December 21 variadic calls, dynamic rows and catalog changes

The [registration checkpoint](corpus/typed-coverage-v0.37/2026-12-21-registrations/README.md) checks [creating destinations](destination-prerequisites.md#registering-a-new-destination), [relation and column permissions](owner-acl-transitions.md), [variadic SQL calls](polymorphic-nulls.md#variadic-sql-calls) and [PL/pgSQL result rows](plpgsql-dynamic-sql.md#protected-return-query-execute). Its [paired results](corpus/typed-coverage-v0.37/2026-12-21-registrations/focused-comparison.json) track decisions under the same inputs on two consecutive local builds.

## December 21 query destinations, privileges and routines

The [destination checkpoint](corpus/typed-coverage-v0.37/2026-12-21-destinations/README.md) checks [destination names](destination-prerequisites.md#decisions-from-a-namespace-inventory), [roles and privileges](partial-privileges.md), [SQL record outputs](polymorphic-records.md) and [PL/pgSQL dynamic commands](plpgsql-dynamic-sql.md). The [paired results](corpus/typed-coverage-v0.37/2026-12-21-destinations/focused-comparison.json) separate decisions based on supplied information from corrections to previous diagnostics.

## December 21 named calls and supplied catalogs

The [named call checkpoint](corpus/typed-coverage-v0.37/2026-12-21-literals/README.md) checks [typed arguments](polymorphic-nulls.md#typed-literals-in-named-calls), [SQL overloads](sql-supplied-signatures.md#named-and-mixed-calls-inside-sql-bodies), [PL/pgSQL domain checks](plpgsql-domain-inputs.md#conditional-expressions-and-installed-helpers) and [schema moves](partial-moves.md). Supplied arguments and catalog facts resolve cases that remain conditional in the initial database. The open index still contains 90 SQL and 48 PL/pgSQL body occurrences.

## December 21 compiler failures and supplied calls

The [compilation and call replay](corpus/typed-coverage-v0.37/2026-12-21-compilation/README.md) checks [eight PL/pgSQL compiler errors](plpgsql-delayed-compilation.md) at creation and after successful registration with validation disabled. The same checkpoint checks [named and mixed calls](polymorphic-nulls.md#named-and-mixed-calls), [row conversions and sequence loops](plpgsql-row-results.md) and [ordinary-role DROP authority](object-drop-prerequisites.md). These comparisons require different inputs.

## December 21 cursors, DDL and routine calls

The [cursor and DDL replay](corpus/typed-coverage-v0.37/2026-12-21-portals/README.md) decides `CLOSE ALL` for every live session. With [portal inventories](cursor-contract.md), 262 more cursor cases have decisions. Active [read-only transactions](guc-contract.md) rule out 1,755 previously conditional DDL cases. [Role](role-ddl.md) and [ALTER TABLE](relation-lookup.md) checks use existing object inventories. Further comparisons cover [positional and STRICT calls](polymorphic-nulls.md) and [PL/pgSQL registration and compilation](plpgsql-declaration-lookup.md). These comparisons use different supplied contexts and overlap.

## December 21 routine attributes and argument checks

The [routine attributes and argument replay](corpus/typed-coverage-v0.37/2026-12-21-attributes/README.md) decides 321 previously conditional [routine alterations](routine-property-prerequisites.md) and 554 [table creation cases](table-creation-prerequisites.md). With partial namespace inventories it rejects 198 SQL and 30 PL/pgSQL [registrations](sql-supplied-signatures.md). Supplied inputs resolve 1,096 previously deferred [polymorphic calls](polymorphic-nulls.md) and 344 [domain checks](plpgsql-domain-inputs.md). The array comparison also corrects 760 input classifications. Each count refers to its own supplied contexts.

## December 21 name resolution and exception handlers

The [name resolution and handler replay](corpus/typed-coverage-v0.37/2026-12-21-resolutions/README.md) decides all 349 previously conditional [type names](raw-type-requirements.md) when supplied with matching object inventories. It resolves 620 previously deferred [ALTER cases](relation-lookup.md), 678 [polymorphic calls](polymorphic-nulls.md) and 239 [PL/pgSQL calls](routine-body-contract.md) under their respective supplied inputs. Two polymorphic comparisons also correct 1,118 vectors previously classified as malformed.

## December 21 role identities and routine calls

The [identity and invocation replay](corpus/typed-coverage-v0.37/2026-12-21-identities/README.md) checks 389 [role lookups](role-ddl.md#role-lookups-from-session-settings) and resolves 769 of 1,008 previously deferred [object lookups and changes](address-lookup.md) under alternate inventories. The [polymorphic input rules](polymorphic-nulls.md) resolve 389 deferred argument vectors and correct 344 mixed inputs previously treated as malformed. The [PL/pgSQL checks](routine-body-contract.md) settle 252 more calls under supplied arguments.

## December 21 cursor movements and routine calls

The [transition replay](corpus/typed-coverage-v0.37/2026-12-21-transitions/README.md) checks forward-only [cursor movements](cursor-contract.md) using exact positions or upper bounds. It decides [DROP lookups](object-drop-prerequisites.md) before dependency analysis when no deletion can occur. Under the supplied inputs it settles 180 more [SQL registrations](sql-supplied-signatures.md) and 153 more [PL/pgSQL invocations](routine-body-contract.md).

## December 21 bindings and first use

The [binding replay](corpus/typed-coverage-v0.37/2026-12-21-bindings/README.md) adds six [role rejections](role-ddl.md) with an explicit empty table list. Supplied [type identities](raw-type-requirements.md) resolve 352 domain probes. A [routine registry](sql-relation-inputs.md) resolves 60 more SQL registrations. The PL/pgSQL checks decide 114 more [calls with integer arguments](routine-body-contract.md) and 75 more [trigger firings](plpgsql-trigger-bodies.md) under their respective inputs.

## December 21 routine inputs and first use

The [routine input replay](corpus/typed-coverage-v0.37/2026-12-21-routine-inputs/README.md) resolves 46 additional [SQL callee registrations](sql-supplied-signatures.md) and 14 [relation or composite input cases](sql-relation-inputs.md) under supplied catalogs. It withdraws two missing-relation rejections when a competing overload can accept the literal. The first-use checks resolve eight more [record loops](plpgsql-records.md) and 20 [integer overflow cases](routine-body-contract.md) with explicit arguments.

## December 19 statement prerequisites

The [registration checkpoint](corpus/typed-coverage-v0.37/2026-12-19-registrations/README.md) covers the remaining 387 generated commands without structured prerequisites. With only an explicit empty table list, 108 more commands have structural rejections and 279 require additional inputs. The production replay now checks every deferred script and type name for declared prerequisites. These include [query destinations](destination-prerequisites.md), [transaction control](transaction-prerequisites.md) and [language bodies](language-prerequisites.md).

## December 19 object lookups, settings and COPY

The [object lookup checkpoint](corpus/typed-coverage-v0.37/2026-12-19-lookups/README.md) covers 373 previously deferred commands in nine families. An explicit empty table list suffices for three [COPY](copy-prerequisites.md) acceptances and 113 rejections. The remaining 257 commands now identify required inputs, including [session settings](guc-contract.md), [text search registrations](text-search-prerequisites.md) and [index metadata](indexlookup-prerequisites.md).

## December 19 privileges, sequences and registrations

The [privilege and registration checkpoint](corpus/typed-coverage-v0.37/2026-12-19-privileges/README.md) covers 502 previously deferred commands. The table list alone now rules out 110 of them. The 392 conditional judgments include [default privileges](privilege-prerequisites.md), [operator and aggregate removals](operator-drop-prerequisites.md), [trigger registrations](triggers-prerequisites.md) and [replication commands](replication-prerequisites.md).

## December 19 object lookups, renames and drops

The [object lookup checkpoint](corpus/typed-coverage-v0.37/2026-12-19-renames/README.md) adds 133 rejections and 448 conditional judgments under an explicit empty table list. [Replaying both inputs](corpus/typed-coverage-v0.37/2026-12-19-renames/input-comparison.json) confirms that adding an empty PL/pgSQL variable list gives the same results for all 6,204 nonempty scripts and 462 type names. The [rename checks](rename-prerequisites.md) retain cases where a missing relation can skip an otherwise invalid write.

## December 19 relation changes, settings and SQL bodies

The [relation and settings checkpoint](corpus/typed-coverage-v0.37/2026-12-19-settings/README.md) adds 111 [relation alteration](relation-alter-prerequisites.md), 16 [relation setting](table-ddl-contract.md) and 21 [security label](security-label-prerequisites.md) rejections. The remaining 252 scripts in those groups carry conditional judgments. Separate catalog tests compare [COPY](copy-contract.md) and [session settings](guc-contract.md) with PostgreSQL 16.15.

## December 19 type names, table creation and PL/pgSQL inputs

The [type and table checkpoint](corpus/typed-coverage-v0.37/2026-12-19-types/README.md) adds 26 [table creation](table-creation-prerequisites.md) and three [type modifier](raw-type-requirements.md) rejections. Each remaining type-name lookup is conditional on a visible declaration. The new routine checks cover [trigger inputs](plpgsql-trigger-inputs.md), [row variables](plpgsql-row-variables.md) and [entry observations](plpgsql-entry-observations.md).

## December 19 conversions, roles and caller inputs

The [conversion and caller checkpoint](corpus/typed-coverage-v0.37/2026-12-19-locals/README.md) excludes another 27 [casts and transforms](cast-transform-ddl.md) and 18 [role commands](role-ddl.md) under a tables-only snapshot. The [sequence gate](sequence-ddl.md) also compares the first error or successor with PostgreSQL in 573 supplied cases.

The [local binding rules](plpgsql-local-bindings.md) and [callee contracts](plpgsql-callee-contracts.md) cover 44 additional PL/pgSQL programs conditionally. The caller can supply a type, argument, result descriptor or execution observation to specialize a judgment.

## December 19 stored expressions and routine results

The [routine results checkpoint](corpus/typed-coverage-v0.37/2026-12-19-rows/README.md) rules out success for 77 index statements, 73 statistics statements and ten large object privilege statements under a tables-only snapshot. The [DROP replay](object-drop-catalog.md) checks a separate 202 generated statements under three supplied catalogs.

Another 33 PL/pgSQL inputs carry conditional judgments for [row results](plpgsql-row-results.md), [scalar inputs](plpgsql-scalar-inputs.md) and [catalog commands](plpgsql-catalog-commands.md). Each judgment records what the caller must supply to evaluate the body.

## December 19 domains and routine inputs

The [domain checkpoint](corpus/typed-coverage-v0.37/2026-12-19-domains/README.md) resolves 362 more generated statements with only an empty list of tables. [Domain and composite prerequisites](domain-prerequisites.md) distinguish intrinsically invalid clauses from 86 cases that need registration facts. Object addresses, ownership and comments account for 11 of the 362 decisions.

The routine checker now handles [domain arguments](plpgsql-domain-inputs.md), [composite arguments](plpgsql-composite-inputs.md) and [untyped NULLs in polymorphic calls](polymorphic-nulls.md). In the explicit empty schema, 22 more PL/pgSQL programs carry a conditional judgment. These programs still require information about a call, trigger firing or database.

## December 16 grammar contexts and routine bodies

The [namespace checkpoint](corpus/typed-coverage-v0.37/2026-12-16-namespaces/README.md) adds 458 decisions using only a table snapshot. It also checks [trigger execution](plpgsql-trigger-bodies.md) and [settings written inside routines](routine-body-contract.md#settings-written-inside-a-routine). Three more PL/pgSQL functions have direct body decisions.

The [contextual literal checkpoint](corpus/typed-coverage-v0.37/2026-12-16-contexts/README.md) checks Boolean predicates, LIMIT and OFFSET, recursive CYCLE marks and [SQL utility bodies](supplied-utility-contract.md). It resolves one previously deferred PL/pgSQL block by checking both paths through its exception handler.

The [lookup and execution checkpoint](corpus/typed-coverage-v0.37/2026-12-16-lookups/README.md) adds checks for SQL field and function resolution, derived queries and prepared commands. It also compares 119 PL/pgSQL invocation pairs under [supplied session and type facts](routine-body-contract.md#plpgsql-first-use-with-supplied-arguments-and-type-bindings).

The [overload and routine checkpoint](corpus/typed-coverage-v0.37/2026-12-16-overloads/README.md) checks supplied invocations at 23 PL/pgSQL source locations, SQL membership commands, and overloaded functions in FROM. It also covers composed window expressions and writable CTEs with enum columns. These invocation judgments depend on the [supplied caller facts](routine-body-contract.md#supplied-plpgsql-invocations).

The [trigger and handler checkpoint](corpus/typed-coverage-v0.37/2026-12-16-triggers/README.md) checks the first matching exception handler, row images, trigger arguments and dynamic SQL field widths. The explicit empty catalog now yields eight more decisions, including the body of `excpt_test4()`. The same checkpoint covers [prepared sessions](prepared-statement-contract.md), nested XMLTABLE joins, writes and correlated subqueries. At that checkpoint the independent first-use replay required 56 PL/pgSQL contexts.

The [SQL session and projection checkpoint](corpus/typed-coverage-v0.37/2026-12-16-sessionsql/README.md) covers command ordering in SQL routines, result descriptors, supplied rows for PL/pgSQL assignment, and numbered arguments in dynamic SQL. It also expands procedure overload resolution and the initial operator catalog.

The [argument and identity checkpoint](corpus/typed-coverage-v0.37/2026-12-16-actuals/README.md) checks concrete PL/pgSQL input values, SQL parameter and alias lookup, composite arguments and writes to identity columns. The [body contract](routine-body-contract.md#evaluated-arguments) describes how to supply values for one call.

The [call and control-flow checkpoint](corpus/typed-coverage-v0.37/2026-12-16-calls/README.md) adds read-only execution checks for SQL and PL/pgSQL functions, Boolean conversion in procedural conditions, and supplied row, cursor, trigger and table metadata. It replays the earlier decisions and keeps unresolved body invocations separate from successful registrations.

The [binding and invocation checkpoint](corpus/typed-coverage-v0.37/2026-12-16-batches/README.md) extends argument lookup in MERGE, quoted SQL functions with table changes, PL/pgSQL dynamic command batches, and supplied table metadata. It preserves the earlier fixed populations and their outcomes. Its separate invocation checks compare return values, changed rows and failures with PostgreSQL 16.15.

The [fixture checkpoint](corpus/typed-coverage-v0.37/2026-12-16-fixtures/README.md) records a typed AST and a static decision for each of the 8,967 local fixture statements accepted by PostgreSQL. Of the 123 previously deferred cases, 94 are valid and 29 invalid in the initial catalog. The replay also corrects one timestamp at the UTC lower bound. The [entry and utility checkpoint](corpus/typed-coverage-v0.37/2026-12-16-entries/README.md) records the earlier results for 8,953 original and 940 additional outer statements. The fixture checkpoint verifies those decisions again.

The [conditional SQL checks](corpus/typed-coverage-v0.37/2026-12-16-obligations/README.md) and [PL/pgSQL entry checks](corpus/typed-coverage-v0.37/2026-12-16-entries/plpgsql-entry-contracts.json) record the prerequisites for the 146 upstream bodies deferred at that checkpoint. The December 21 compiler replay resolves eight of them. An application still needs to provide actual argument types, installed objects, command text or an execution site where the contract requires them. The [earlier utility replay](corpus/typed-coverage-v0.37/2026-12-16-utilities/README.md) records the transition from the [catalog and routine replay](corpus/typed-coverage-v0.37/2026-12-16-scope/README.md).

The [earlier comparisons](corpus/typed-coverage-v0.37/2026-12-16-execution/README.md) include previously untyped SELECT and PL/pgSQL inputs, dynamic command arguments, stock catalog lookups and extension definitions. The additional controls are separate from the fixed upstream populations below.

The public parser now constructs a typed representation for every native success in three separate PostgreSQL 16.15 replays. The sets overlap, so their counts cannot be added. [Checkpoint results and executable hashes](corpus/typed-coverage-v0.37/2026-12-22-procedural-mutations/checkpoint.json)

| Replay | Inputs | Accepted by PostgreSQL | Typed successes |
| --- | ---: | ---: | ---: |
| Raw action fixtures | 12,978 | 12,547 | 12,547 |
| Generated production pairs in six parser modes | 18,429 | 16,453 | 16,453 |
| Distinct slices from 286 upstream files | 37,807 | 37,385 | 37,385 |

The individual production replay still reaches 3,283 of 3,284 productions. It finds positive typed witnesses for 3,273 with the upstream SQL and adjacent controls included. Ten lead to native parser errors. Production 148 requires `WITH_LA` where neither `TIME` nor `ORDINALITY` can follow, so the lexer cannot supply the required token. [Incidence checker](../scripts/check_typed_production_incidence_cli.py)

The [distinct-input replay](corpus/typed-coverage-v0.37/2026-12-16-execution/fresh-static-replay.json) removes duplicate SQL strings from the raw-action fixtures and adds the 2,581 production witnesses. PostgreSQL accepts 12,413 distinct raw inputs and 2,512 witnesses. The stock catalog, stock type namespace and empty PL/pgSQL environment give 3,641 positive and 11,282 negative decisions. Two witnesses are empty. The [checker](../scripts/check_fresh_static_replay.py) pins all inputs, statuses and native acceptance tags, and the summary reconstructs both populations from the receipts. Native acceptance here concerns parsing. The checks of analysis and utility execution use separate controls.

The [literal replay](../scripts/check_select_literal_inputs_cli.py) starts with 971 formerly certified SELECTs containing quoted text and type-related spellings. PostgreSQL accepts 750 during preparation and rejects 221. SQLean matches all 971, including the SQLSTATE of every rejection. The separate 35 boundary examples exercise both public assurance modes. The fixed cohort does not cover every implicit cast.

With an explicit fresh schema and a collation inventory, SQLean certified 1,025 table creations and reproduced 1,613 native rejections across all 2,638 inputs. This includes the three successes and 78 rejections that the preceding profile deferred. All 2,349 decisions from the original table registry held. The comparison covers exclusion constraints, temporary table placement, collation lookup, generated columns, CHECK constraints, partition keys and defaults. The [table creation checker](../scripts/check_create_table_vendored_contract_cli.py) compares the physical columns, constraints, index metadata and partition descriptors for the relevant groups.

All 659 session commands receive the same decision under the implicit catalog and a snapshot supplying the [session checks](guc-contract.md), with 476 valid and 183 invalid. The previous snapshot still leaves 24 inputs open without those additional facts. Installing 136 referenced roles with no login privileges makes 153 of those rejections valid in a third environment. The whole-source count includes only the initial verdict for each statement. [Setting replay](../scripts/check_vendored_guc_contracts.py) · [Explicit settings results](corpus/typed-coverage-v0.37/2026-12-16-execution/vendored-guc-contracts.json)

## Production pairs

A target consists of a parent production, a zero-based position in its right-hand side and a child production for that nonterminal. The generator places each of 24,266 targets in a short surrounding derivation. Many targets spell the same SQL. The 18,201 distinct mode and SQL pairs are supplemented by 228 spellings that exercise the lexer's `NOT_LA`, `WITH_LA` and `FORMAT_LA` decisions.

The grammar CLI's `--preorder` report retains repeated occurrences and empty reductions. The checker reconstructs each child position from the observed tree. Across the probes, 20,892 different pairs occur, including 20,889 in a probe targeting that exact pair. Native successes exercise 19,531 different pairs. The remaining targets can require different surrounding tokens or be excluded by lexer, precedence or parser rules. These counts do not establish reachability for every target.

The checker replays canonical SQL for every native success, including three empty scripts, and compares native statement counts or fragment tags. It checks native rejections separately against syntax failures, raw actions or typed refutations. The report retains empty table and variable lists for the original comparison. It separately measures the implicit catalog for scripts and the stock type namespace for type names. The fresh catalog classifies 949 scripts as valid and 5,255 as invalid. Three are empty. With the stock type namespace, 106 type names succeed and 356 fail. The empty variable list rules out all eight assignment targets. Under empty variable and parameter environments, 143 PL/pgSQL expressions succeed and 9,633 fail. All 16,450 nonempty native successes have decisions in those contexts. The [current replay](corpus/typed-coverage-v0.37/2026-12-27-generated-catalog/README.md) with an explicit empty table list and empty variable list also decides all 6,204 nonempty scripts and all 462 type names under its reported assumptions. [Generator and checker](../scripts/check_postgresql_production_pairs_cli.py) · [Results by mode](corpus/typed-coverage-v0.37/2026-12-27-generated-catalog/production-pairs.json)

The [expression comparison](../scripts/check_empty_raw_expressions_cli.py) matches PostgreSQL Parse and Analyze on all 9,776 accepted fragments, with 9,176 direct SQLSTATE matches and 457 internal diagnostic codes compared to their native equivalents. It also checks the 143 output descriptions. The [utility controls](../scripts/check_initial_grammar_contexts_cli.py) check error precedence in CYCLE marks, schema elements, session inputs and maintenance commands. SHOW ALL describes its three result columns. Backend-specific settings and values are external. RESET ALL in a fresh idle session has no overrides to undo.

The default-mode regression also checks all 370 unreserved and column-name keywords as unquoted columns after `NOT`. For example, `SELECT NOT exists` refers to a column, while `SELECT NOT EXISTS (SELECT 1)` uses a subquery. Parenthesized query modifiers retain PostgreSQL's clause restrictions. If moving an outer `ORDER BY` across a parameterized inner `LIMIT` or `OFFSET` would reorder anonymous bindings, the template parser requires numbered parameters.

### Earlier evidence

The [December 7 production report](corpus/typed-coverage-v0.37/typed-production-incidence.json) and [raw action report](corpus/typed-coverage-v0.37/native-raw-actions.json) retain the original executable hashes. That run lacked typed ASTs for 143 accepted raw action inputs. The current parser handles those cases, including expression-valued modifiers in `TREAT`, `SETOF` at additional type sites, qualified operator paths and written routine signatures.

## Typed scripts and fragments

`SQLean.PostgresScript.parse` obtains the top-level statements from the PostgreSQL grammar's statement-list derivation. Each item carries its byte span, the extracted UTF-8 source, the typed `Advanced.Statement` and the equation linking that AST to its source. Comments, quoted body strings and the semicolons inside `BEGIN ATOMIC` bodies stay inside their grammar nodes. Empty statements produce no AST. `Parsed.check` takes one entry context for each statement and returns a derivation indexed by those ASTs and contexts. [Lean script API](../SQLean/PostgresScript.lean)

```sh
sqlean --postgres-typed 'SELECT 1; SELECT 2'
sqlean --postgres-typed --mode type-name 'numeric(12,2)[]'
sqlean --postgres-typed --mode plpgsql-expr 'a + 2'
sqlean --postgres-typed --mode plpgsql-assign1 'a := a + 2'
```

A default-mode report has a structured `ast` and a `static` result for each statement. `contextMode` records how the CLI obtained the catalog. A single `--schema` applies independently to every statement. A schema file containing `{"statementContexts":[{"tables":[]},{"tables":[]}]}` provides a separate entry snapshot for each of two statements. A typed script can contain a statement with a static diagnostic. The fragment modes check type names, expressions and assignment targets using supplied table, parameter and variable declarations. [Default-mode checks](../scripts/check_postgresql_typed_script_cli.py) · [Fragment checks](../scripts/check_typed_raw_modes_cli.py)

In `type-name` mode, `{"tables":[],"rawModeInitialTypes":true}` selects the type namespace of the fresh postgres database. This excludes a separate type catalog and nonempty relation inventories. The [native type check](../scripts/check_initial_raw_types_cli.py) compares type OIDs, modifiers and SETOF flags for 106 successes and exact SQLSTATEs for 356 rejections across generated type-name pairs. In assignment modes an explicit `"rawModeVariables":[]` proves there is no declared target. Omitting the list leaves that question open.


A supplied `typeCatalog` can also establish a type lookup. Its `searchPath` is the effective order, including `pg_catalog`, and `closedNamespaces` lists schemas with a complete inventory of types. An optional `rawModeTypeNamespaces` array names every visible namespace, allowing the checker to distinguish a missing schema from a missing type. Include generated array names and relevant row types in the inventory. An earlier open namespace can shadow a later result. The [lookup proof](../SQLean/PostgresGrammar/TypedModes/SuppliedTypes.lean) handles stock names, supplied enums, enum arrays and SETOF. Seven syntax errors among the generated types can be decided without a catalog.

### Implicit initial catalog

When the caller omits a schema and session context, the CLI can apply the [initial catalog rules](../SQLean/InitialCatalog/Spec.lean) to an otherwise unsupported command. They assume PostgreSQL 16.15 immediately after initialization, with an empty public schema, the default search path, stock catalogs and PL/pgSQL installed. Supplying a schema, even `{"tables":[]}`, disables this fallback. The `externalConditions` field records the assumptions. A script still checks statements independently unless supplied with snapshots for each entry.

For example, `CREATE INDEX i ON absent(n)` fails with `42P01` at relation lookup. `ALTER TABLE IF EXISTS absent ADD COLUMN n integer` instead returns a certificate that the catalog is unchanged. A guarded list can use this rule only if every target is missing. The checker distinguishes an unknown schema from an unknown relation and respects qualified names such as `public.pg_attrdef`. The [catalog controls](../scripts/check_initial_catalog_cli.py) check the 264 relation names in `pg_catalog`, the search path and both assurance tiers.

For CREATE TABLE the fallback supplies the initial namespace and storage facts to the [table contract](../SQLean/DDLContract/TableStorageSpec.lean). The logical name `pg_temp` represents the current backend's temporary namespace. Partition keys inherit the source column's collation unless a key overrides it. A locale-specific collation can still need an explicit inventory. The separate table replay above supplies a schema and has a different comparison population.

### Query lookup and settings

The [query rules](../SQLean/InitialCatalog/Query.lean) follow PostgreSQL's analysis order. For example, `SELECT missing()::absent_type` fails on its cast target (`42704`), while `SELECT 'x'::absent_type FROM missing()` fails in FROM (`42883`). A visible type can act as a conversion function, so absence from the 2,694-name [routine inventory](../SQLean/InitialCatalog/Routines.lean) alone is insufficient. A visible routine name also leaves overload selection open. A small set of verified `regclass` overloads can require a relation lookup during analysis. Numeric OID spellings and quoted names need separate checks.

For SET, RESET and SHOW the [initial settings profile](../SQLean/InitialCatalog/Settings.lean) projects the settings involved in a single command. It assumes a UTF8 database initialized with C locale, 8 kB blocks, LZ4 and prefetch support. The session is idle, authenticated as the bootstrap superuser `sqlean_test`, with default settings, stock roles and PL/pgSQL loaded. The initial session uses UTC, a 2 MB stack limit and no prior use of local buffers. The checker resolves the stock access methods and tablespaces, the selected time zones and the observed locale settings. The native comparator starts a fresh backend for each command and checks all projected setting values and warnings. The CLI reports these conditions. Commands needing a different time zone inventory, installation-dependent configuration or further validation hooks can remain unsupported. An explicit session snapshot, transaction state or Boolean GUC file takes precedence.

The [role projection](../SQLean/InitialCatalog/Roles.lean) supplies role attributes, membership grants, ownership and per-database settings. Password literals require an explicit policy and remain outside the implicit catalog. With the [initial session](../SQLean/InitialCatalog/Session.lean), the connection is idle and has no portals or prepared transactions. A missing table in a cursor query fails during analysis. A standalone LOCK TABLE fails the transaction check before table lookup. Maintenance checks use the same standalone context and resolve options before opening the first relation.

The initial catalog supports [SQL and PL/pgSQL registration](routine-body-contract.md#definition-time-body-checks) for eligible declarations. For PL/pgSQL and deferred polymorphic SQL routines, `--postgres-typed` reports creation first with a nested `bodyAssurance`. The direct assurance commands return the body result and attach `creationAssurance`. Explicit snapshots retain their own search paths, installed routines and execution contexts.

For [routine drops](../SQLean/InitialCatalog/RoutineLookup.lean) the checker resolves written argument types and the target schema. A guarded drop succeeds without changing the catalog only when every target qualifies. [Procedure lookup](../SQLean/InitialCatalog/Procedure.lean) checks the arguments before distinguishing absent procedures from known functions used with CALL. A materialization such as `CREATE TABLE t AS EXECUTE absent` requires a valid destination namespace before checking for a prepared statement. The [expression comparisons](../scripts/check_initial_expressions_cli.py) check native analysis and result descriptors without running the queries.

### Object definitions and query analysis

The [initial definition rules](../SQLean/InitialCatalog/Definitions.lean) resolve names in a fresh database. They project stock scalar and array types, collations and the relevant type and relation names. For a successful definition, the [native gate](../scripts/check_initial_definitions_cli.py) checks the resulting schema and relation names, enum labels, composite attributes, domain expression or sequence parameters as applicable. It rolls back each statement. A temporary object's namespace is normalized to `pg_temp` only after matching the current backend's namespace. Sequence options are validated before creating the relation. With `IF NOT EXISTS` the namespace lookup comes first.

The [query analysis rules](../SQLean/InitialCatalog/QueryChild.lean) can reject a statement when transforming its query would fail. This includes SELECT INTO, CREATE TABLE AS, materialized views and EXPLAIN. The [open obligations](corpus/typed-coverage-v0.37/2026-12-16-execution/open-obligations.tsv) give a source location, diagnostic and both SQL hashes for each outstanding case. Filter by `population` to distinguish SQL and PL/pgSQL body occurrences. The body rows also show whether native creation or inline compilation succeeded.

The [native comparison](../scripts/check_initial_query_children_cli.py) uses Parse and Describe. It never executes an EXPLAIN ANALYZE or populates a destination. Successful query analysis leaves the destination and planning obligations open.

The [utility query comparison](../scripts/check_initial_query_children_cli.py) also checks CREATE TABLE AS, cursor and COPY queries. For COPY, the [native bridge](../fixtures/postgresql_grammar/oracle/copy_analysis.c) checks the options and analyzes the query without transferring data. The [object](../scripts/check_initial_object_alterations_cli.py) and [utility](../scripts/check_initial_utility_inputs_cli.py) checks cover dependency lookups, routine attributes, role defaults and maintenance inputs. Password aliases use erased projections and NULL-only native controls.

### Describing parameterized queries

For a missing default decision, [prepared query analysis](../SQLean/InitialCatalog/PreparedQueries.lean) can infer a contiguous numbered parameter vector and an ordered output row. The result includes `inferredParameterTypes` in parameter-number order. A declared parameter environment or schema bypasses this fallback. In `SELECT count(*) FROM pg_class WHERE relkind = $1 AND relname = $1`, the first comparison fixes the parameter as `"char"`. Reversing the comparisons fixes it as `name`. Both pass [Parse and Describe](../scripts/check_initial_describe_cli.py). These checks never execute the submitted calls, even when they could send a notification, acquire a lock or affect a session.

### Ownership, privileges and operators

The [access rules](../SQLean/InitialCatalog/Access.lean) use the roles, schemas, databases and trusted languages available after initialization. The [comparison](../scripts/check_initial_access_cli.py) inspects object and column grants, default privileges and parameter grants in rolled-back transactions. Target resolution can precede grantee resolution. For example, `GRANT EXECUTE ON FUNCTION absent(int) TO missing` fails with `42883`. In `ALTER DEFAULT PRIVILEGES IN SCHEMA absent GRANT SELECT ON TABLES TO missing`, the unknown role produces `42704` first. For `SET ON PARAMETER missing_variable` and a missing role, GRANT produces `42602` and REVOKE produces `42704`. The [parameter inventory](../SQLean/InitialCatalog/ParameterNames.lean) separates known names and aliases from build-dependent settings. [Inventory check](../scripts/check_initial_parameter_names.py)

The [callable rules](../SQLean/InitialCatalog/Callable.lean) resolve operator arguments, aggregate transition types and support routines. The [native replay](../scripts/check_initial_callable_cli.py) checks the catalog references created by PostgreSQL, including references between fresh objects. The [operator family and class rules](../SQLean/InitialCatalog/Operators.lean) use the initial operator classes and families of six access methods. The [operator comparison](../scripts/check_initial_operators_cli.py) checks new families, storage classes and guarded skips. These rules assume an isolated initial catalog. A caller working with user-defined roles, grants or operators needs the relevant catalog state.

### Foreign objects and replication

The [initial foreign catalog](../SQLean/InitialCatalog/Foreign.lean) assumes that no wrappers or servers are installed. It checks wrapper functions, options and user mappings and resolves foreign table declarations through the first mandatory error. For example, an absent parent in `CREATE FOREIGN TABLE f () INHERITS (missing) SERVER s` gives `42P01` before server lookup. A default expression that could fail earlier can keep the result open. The [foreign object replay](../scripts/check_initial_foreign_cli.py) compares stored wrappers and verifies each rollback.

The [initial replication projection](../SQLean/InitialCatalog/Replication.lean) has no user tables, publications or subscriptions. An existing system table has a separate publication rule. The [replication replay](../scripts/check_initial_replication_cli.py) compares local catalog successors, errors and notices. The additional subscription checks cover local outcomes, including a malformed port with an isolated socket path. No publisher is contacted.

## Native parser actions

PostgreSQL 16.15's `raw_parser` rejected 431 of the 12,978 fixture inputs. SQLean retained typed representations for 186 of those rejections. None received a positive static certificate in the default context. Canonical rendering preserved the native SQLSTATE on all typed inputs. The native check passes fixture text to the parser as data. The language-specific gates check embedded bodies separately. [Fixture hashes and results](corpus/typed-coverage-v0.37/2026-12-16-execution/native-raw-actions.json) · [Native checker](../scripts/check_postgresql_raw_actions_cli.py)

## Whole-source replay

Across 286 PostgreSQL 16.15 regression, module and contrib SQL files, the native raw parser accepted 37,385 of 37,807 distinct SQL slices. Every accepted slice produced a structured AST. PostgreSQL assigned every canonical form the same root statement kind and SQLSTATE as its source. The native raw trees were identical for 34,601 pairs. The other 2,784 had structural differences, including explicit sort directions, text inside routine bodies and join representations. The driver records changed fields, psql commands, interpolated statements and COPY data separately. [Replay driver](../scripts/check_vendored_postgresql_cli.py)

The initial catalog decides all 37,385 accepted statements, with 9,570 positive decisions and 27,815 rejections. This is a count of source statements in a fixed environment. The [current index](corpus/typed-coverage-v0.37/2026-12-27-installed-bodies/initial-deferred.tsv) has no deferred entries. A body decision can still depend on supplied invocation types or catalog facts. See the [body comparison](#sql-and-plpgsql-definitions) for the separate profiles.

Two distinct anonymous blocks now bind the stock views `pg_stat_activity` and `information_schema.tables`. The [binding checks](../scripts/check_initial_pl_stock_relations_cli.py) compare embedded SQL with PostgreSQL using Parse and Describe. Execution, including backend effects and termination, remains external. The [routine replay](corpus/typed-coverage-v0.37/2026-12-16-execution/README.md) separates these corrections from the new catalog definitions and concrete invocations.

All 44 SELECTs accepted by the older expanded checker despite native literal errors in the [prior audit](corpus/typed-coverage-v0.37/2026-12-15-administration/open-assurance.tsv) now have matching negative decisions in both modes. Under ISO, MDY, PostgreSQL reports 22008 for `SELECT date '99-Jan-08'` and 22007 for `SELECT date '99 Jan 08'`. The [new audit](corpus/typed-coverage-v0.37/2026-12-16-execution/open-assurance.tsv) has no remaining unsupported statements to compare. [Replay script](../scripts/audit_postgresql_open_tiers.py)

The [native comparison](../scripts/check_postgresql_static_progress.py) uses the [December 11 registry](../fixtures/statement_families/postgresql-2026-12-11-routines-baseline.json). The [21,247 cumulative decisions](corpus/typed-coverage-v0.37/2026-12-16-execution/postgresql-static-progress.json) preserve the full [prior replay](corpus/typed-coverage-v0.37/2026-12-16-projections/README.md). That replay added 165 SELECTs and 57 other statements, with 145 successes and 77 rejections.

The [relation audit](../scripts/check_initial_relation_audit_cli.py) tracks 3,974 earlier generic missing-relation judgments. The [function checkpoint](corpus/typed-coverage-v0.37/2026-12-15-functions/README.md) withdrew 233 of them. The administration checkpoint resolved 228. A separate comparison freezes the 1,088 SELECTs open at the function checkpoint. The audit now compares every resolved pair's typed, contract and checked results with PostgreSQL's SQLSTATE or output labels and types. PostgreSQL describes 892 queries and rejects 196. All 1,088 pairs agree. Neither comparison executes the queries.

The [stock relation checker](../SQLean/InitialCatalog/SystemRelations.lean) covers the descriptors of all 140 ordinary tables and views in pg_catalog and 69 information_schema relations in this installation. It retains information_schema domain identities for direct outputs while checking the wire types separately. It checks expression order before reporting a missing column or a failed object-name lookup. Explicit schemas retain their own visibility rules. The [stock call checker](../SQLean/InitialCatalog/Functions.lean) resolves selected signatures from a catalog of 1,542 positional candidates. Descriptor coverage does not establish support for every operator or query over these relations.

The [administration rules](../SQLean/InitialCatalog/Administration.lean) use separate inventories for installed extensions and available control files. They check routine identities, database changes, ALTER SYSTEM, maintenance admission and targets. [Shell and range checks](../SQLean/InitialCatalog/TypeCreation.lean) project generated type names, arrays, constructors and catalog links from type transitions. [Collation creation](../SQLean/InitialCatalog/HostLocales.lean) uses specific ICU and libc observations on the pinned host. The [replay](../scripts/check_initial_administration_cli.py) verifies logical effects and restores the temporary cluster between commands. It makes no prediction about page layout, planner statistics or an arbitrary host's locale support.

The [query destination checker](../SQLean/InitialCatalog/Transfer.lean) supports a bounded integer generate_series in FROM or one target-list position. It derives destination metadata before populating rows. For WITH DATA, the projected row count before filtering is limited to 2,048 and the estimated text payload to 131,072 bytes. It defers a zero step with a predicate because a plan can skip the generator. The [native comparison](../scripts/check_initial_transfer_cli.py) checks stored rows, including multiplicity, for both spellings.

[JSONPath inputs](../SQLean/SelectContract/JsonPathInput.lean) use a bounded grammar over decoded SQL strings. The [native checks](../scripts/check_jsonpath_inputs_cli.py) cover 242 distinct vendored paths, named and positional arguments, the `@?` and `@@` operators, and set-returning calls in the target list and FROM. Unsupported syntax can include valid paths, such as those using comments or general regular expressions. Input validation leaves path evaluation, variables and datetime template behavior to execution.

The range rules cover six stock range and multirange families. They check element types for containment and distinguish single ranges from multiranges in arithmetic. The input checker accepts ordered integer bounds of up to nine digits for integer and numeric ranges, plus unbounded endpoints and empty ranges. It checks comma-separated multirange entries independently. Timestamp-with-time-zone bounds in ISO calendar form with signed hour offsets are compared after conversion to UTC seconds. This supports order changes across leap days and year boundaries. Other spellings can require additional input rules. The text search rules distinguish TSQUERY conjunction from array overlap and TSQUERY disjunction from TSVECTOR concatenation. [Native controls](../scripts/check_range_search_cli.py) · [Interval inputs](../scripts/check_interval_inputs_cli.py)

The [scalar checker](../SQLean/SelectContract/PgScalarSignatures.lean) also covers selected variadic calls, quantified operators, bit strings and XML documents. The [initial XML rules](../SQLean/InitialCatalog/Xml.lean) assume UTF8, XML support, stock types and `xmloption=CONTENT`. An explicit snapshot does not inherit those defaults. The rules defer XML beyond the checked input grammar. They leave cursor state and XPath evaluation to execution.

All 1,252 native-accepted default-mode production witnesses produced typed statements. Of 53 native rejections, 38 retained a typed AST and reproduced the native SQLSTATE in both assurance tiers on source and canonical SQL. The other 15 had raw grammar-action diagnostics. The other five parser modes cover 1,276 production witnesses and 23 adjacent controls. [Default-mode evidence](corpus/typed-coverage-v0.37/typed-script.json) · [Fragment evidence](corpus/typed-coverage-v0.37/typed-fragments.json)

### SQL and PL/pgSQL definitions

The definition replay checks the original SQL and its canonical form independently. The counts below are per spelling. Each rejection must match the native SQLSTATE. Each successful named creation must agree on all modeled `pg_proc` fields. The anonymous block compiler runs without invoking the block. A separate psql test executes two template blocks to verify client expansion. The [per-definition index](corpus/typed-coverage-v0.37/2026-12-16-execution/definition-replay.tsv) records source locations, body representations, empty-catalog results and both native SQLSTATEs.

| PostgreSQL 16.15 stage | Inputs | Matched successes | Matched rejections | Unsupported |
| --- | ---: | ---: | ---: | ---: |
| SQL creation | 434 | 255 | 179 | 0 |
| PL/pgSQL creation | 505 | 437 | 68 | 0 |
| PL/pgSQL inline compilation | 82 | 74 | 8 | 0 |

The SQL declarations include 431 typed bodies. Two malformed bodies and a two-string `AS` clause are retained as declarations with native errors `42601` or `42P13`. PL/pgSQL has 585 ordinary typed programs and two typed rejections of embedded SQL. All 505 PL/pgSQL registration decisions match the prior routine checkpoint. The independent PL/pgSQL grammar probes reach all 250 alternatives. [SQL source replay](../scripts/check_sql_source_bodies.py) · [PL/pgSQL source replay](../scripts/check_plpgsql_source_bodies.py) · [Compiler probes](../scripts/check_plpgsql_reductions_cli.py)

These counts apply to the pinned source population, including the psql expansions, with the registration snapshot and `check_function_bodies` enabled. Creation and execution have different obligations. For example, 114 successful PL/pgSQL registrations had an invalid body result in the empty execution context. Conversely, eight SQL bodies passed the empty-catalog check but could not be installed in the requested namespace. Dynamic command strings and objects resolved on invocation can require additional evidence. [Contract stages, snapshot and limits](routine-body-contract.md#definition-time-body-checks)

The [body comparison](corpus/typed-coverage-v0.37/2026-12-27-installed-bodies/verification.json)
counts each occurrence once per profile. A decision can depend on the
displayed entry conditions even when the fresh registration failed.

| Direct body population | Valid | Invalid | Unsupported |
| --- | ---: | ---: | ---: |
| 434 SQL declarations, default profile | 253 | 181 | 0 |
| 434 SQL declarations, [empty table list](sql-supplied-signatures.md) | 291 | 143 | 0 |
| 585 PL/pgSQL programs, default profile | 339 | 246 | 0 |
| 585 PL/pgSQL programs, empty table list | 340 | 245 | 0 |

The [SQL invocation replay](../scripts/check_initial_sql_bodies_cli.py)
includes four calls that fail after successful registration. The
[PL/pgSQL first-use replay](../scripts/check_initial_pl_bodies_cli.py)
covers 182 occurrences at 180 distinct command texts. The two additional
psql expansions give one invalid result for a missing relation and one
valid result under a polling bound with the empty table list. Both
execute successfully with their own upstream setup.

The [December 22 checkpoint](corpus/typed-coverage-v0.37/2026-12-22-procedural-mutations/checkpoint.json)
linked the 138 then-deferred occurrences to paired conditional derivations.
See the [PL/pgSQL conditions](routine-body-contract.md#conditional-plpgsql-body-facts)
for how later judgments preserve the original diagnostics and assumptions.

The [supplied-catalog comparison](corpus/typed-coverage-v0.37/2026-12-22-procedural-mutations/plpgsql-catalog-bodies.json) replays the original 56 PL/pgSQL programs, including the eight with new initial compiler refusals. After supplying the missing dependencies, 47 routines registered and seven DO blocks compiled. Of these, 41 first uses succeeded and 13 raised the predicted errors. Two other routines failed compilation with 42601. They have no execution evidence. See [conditions and outcomes](routine-body-contract.md) for fixture assumptions.

The [trigger replay](../scripts/check_plpgsql_trigger_bodies_cli.py) checks 36 INSERT and nine UPDATE triggers on explicit firing tables. The [FOREACH replay](../scripts/check_plpgsql_foreach_rows_cli.py) checks three integer-array programs and one composite-array program with explicit argument types. These results depend on the supplied context.

The original polymorphic comparison supplies one concrete invocation
for each of 90 SQL and 18 PL/pgSQL declarations. It produces certificates
and matching native outcomes for all 108. With an empty table list, 74 of
the 90 SQL declarations have body proofs under their reported argument
profiles. The [operator proofs](sql-polymorphic-operators.md) list the
stock element types admitted by each operation. Of the 18 PL/pgSQL
bodies, 12 have proofs across resolved calls and two require
[ordinary arrays](plpgsql-polymorphic-projection.md). The [call replay](../scripts/check_polymorphic_source_calls.py) checks both spellings and both assurance levels. These 108 results overlap the empty-catalog population and cannot be added to it. [Per-call results](corpus/typed-coverage-v0.37/2026-12-16-execution/polymorphic-source-calls.json) · [Binding and limits](routine-body-contract.md#polymorphic-bodies)

The [additional invocation replay](../scripts/check_sql_additional_invocations_cli.py) checks 237 more argument combinations for the same 108 source occurrences. It covers 108 wide, 107 decimal and 22 mixed cases, with 198 SQL and 39 PL/pgSQL calls. The [results](corpus/typed-coverage-v0.37/2026-12-16-execution/sql-additional-invocations.json) bring the total to 345 concrete invocation contexts. Each result depends on its supplied types and values. The default body counts stay unchanged.

The [SQL family replay](../scripts/check_sql_polymorphic_families_cli.py) checks 678 argument vectors across the 90 polymorphic SQL bodies. All 621 successes and 57 rejections match PostgreSQL. [OutputShape](../SQLean/RoutineContract/OutputShape.lean) supplies 62 derivations after binding and [GuardedOutput](../SQLean/RoutineContract/GuardedOutput.lean) supplies the other 28. The latter accounts for generated indices, operation signatures, procedure outputs and caller-supplied records. Sixteen bodies also have a direct projection proof. All 621 successful result descriptors match the symbolic predictions. These calls overlap earlier replays. Each proof states its own binding assumptions. [Family evidence](corpus/typed-coverage-v0.37/2026-12-16-execution/sql-polymorphic-families.json)

All 90 deferred SQL definitions have [symbolic value derivations](routine-body-contract.md#polymorphic-sql-row-semantics) for both spellings. They cover 621 applicable argument vectors. The remaining 57 vectors have a first failing operation. These judgments keep the requirements on the caller, operators, array bounds and range inputs explicit.

### Additional expression checks

The [row comparison](../scripts/check_record_inputs_cli.py) checks row membership and equality field by field. It retains the boundary between an anonymous record and a persistent composite type. The [scalar](../scripts/check_initial_scalar_calls_cli.py), [operator](../scripts/check_initial_scalar_operators_cli.py) and [aggregate](../scripts/check_aggregate_analysis_cli.py) controls exercise argument selection, cast direction, grouping and the order of literal conversion. The PostgreSQL oracle prepares and describes the calls without executing them.

The generated catalog covers 893 fixed scalar overloads and 55 overloads for functions in `FROM`. The native gate checks the selected function OID and ordered result fields for 2,960 source and rendered queries. It includes 532 combinations of unknown arguments at preferred text positions. [Catalog selection](../fixtures/postgresql_scalar_catalog/README.md) · [Native comparisons](../scripts/check_exact_builtins_cli.py)

### Queries using registered table functions

A separate pass supplies function signatures for 659 queries from PostgreSQL's [test_regex module](https://github.com/postgres/postgres/tree/f0595c3d839debdb140903621c1b44a4f4d86256/src/test/modules/test_regex) and 74 from [test_predtest](https://github.com/postgres/postgres/tree/f0595c3d839debdb140903621c1b44a4f4d86256/src/test/modules/test_predtest). Another 155 queries call the PL/pgSQL helper `check_estimated_rows` in `stats_ext.sql`. The replay derives its output descriptor from the certified creation record. In the initial catalog all 888 fail with `42883` because their functions are absent. With the supplied signatures, every original and canonical query obtained a declarative certificate. PostgreSQL resolved the expected function OID and matched the ordered column names, types, modifiers and collations across 1,776 comparisons. The queries were analyzed as views and never executed. [Pinned modules and replay](../fixtures/postgresql_table_functions/README.md)

With just an empty table list, the [conditional rule](range-projection.md)
reports the declarations required by these 888 calls and another 89
queries using seven extensions. The supplied signatures above provide
an independent comparison for the first group.

## Query and mutation rules

- The SELECT profile `sqlean-basic-select-v0.37` types PostgreSQL `TABLE relation`
  through its wildcard projection. Empty SELECT targets, zero-column relations, star expansion and zero-arity set operations preserve the distinction between field count and row count. `LIMIT ALL` lowers to an unbounded NULL
  limit. `DISTINCT ON` resolves ordinals and unambiguous projected names,
  checks grouping equality, and enforces the required leading `ORDER BY`
  keys. The native gate compares original and canonical SQL on 16 cases.
  [SELECT rules](../SQLean/SelectContract/Spec.lean) · [DISTINCT ON native checks](../scripts/check_distinct_on_cli.py)
- `INSERT`, `UPDATE` and `DELETE` derive the resolved target, assignment
  types, predicate, lexical parameter uses and ordered `RETURNING` descriptor.
  `UPDATE FROM` and `DELETE USING` include source columns in the expression
  namespace. Target and source columns appear in that order in an unqualified
  `RETURNING *`. An INSERT with omitted column names may write the first
  columns and default the remainder. Per-value DEFAULT targets its column and consumes no parameter slot. Conflict targets can name a declared constraint or infer a matching unconditional unique key. DO UPDATE resolves the target and EXCLUDED independently, including its WHERE expression. The optional index inference predicate has its own expression rules. Partial-index implication and additional assignment casts remain open. [Mutation specification](../SQLean/MutationContract/Spec.lean)
- PostgreSQL 16 `MERGE` has a typed target, source, join condition and ordered
  actions. MATCHED branches can use both relations. NOT MATCHED branches see
  the source. An unconditional branch prevents a later branch of the same
  category. Every branch contributes its own parameter occurrences. The
  contract accepts a base table or a named, non-LATERAL derived source. It
  assumes writable base targets without rewrite rules, identity or generated
  columns. Native execution independently checks cases where row constraints
  and duplicate source matches fail after successful analysis.
  [Proof-producing checker](../SQLean/MutationContract/Checker.lean) · [Native gate](../scripts/check_mutation_contract_cli.py)

## Catalog and session statements

Temporary sequence creation uses the backend's physical temporary namespace and
its effective database TEMP privilege. Unlogged sequences retain their
persistence in the successor snapshot. The sequence gate compares the namespace,
persistence, start, increment and cache to PostgreSQL, including conditional
creation and explicit option errors. It checks all 50 original CREATE SEQUENCE
fixtures and 50 generated cases, including PostgreSQL grammar-action rejections.
[Sequence persistence and options](../scripts/check_sequence_persistence_cli.py)

COPY derives its ordered columns, transfer options, query result or destination, and required privileges. Native comparisons cover text, CSV and binary transfers, including column grants and rejected options. ALTER TEXT SEARCH DICTIONARY and CONFIGURATION derive the registered dictionary options and token mappings. CREATE LANGUAGE, ACCESS METHOD and CONVERSION resolve their handler signatures and derive catalog entries. The native gates check privileges, dependencies, and invocation of a newly installed language and table access method. [COPY](../scripts/check_copy_cli.py) · [Text search](../scripts/check_text_search_cli.py) · [Handlers](../scripts/check_handler_cli.py)

CREATE TRIGGER checks relation and function privileges, event and timing restrictions, column ordinals, OLD and NEW visibility, transition tables, and constraint deferral. The firing-site checker binds a registered PL/pgSQL handler to its resolved OID and checks the body for each declared event. The SECURITY LABEL contract resolves catalog addresses and uses the pinned PostgreSQL regression provider for positive label changes. Its native gate checks both shared and database-local label rows. [Trigger rules](../SQLean/TriggerContract/Spec.lean) · [Trigger function binding](../SQLean/TriggerContract/Body.lean) · [Security labels](../SQLean/SecurityLabelContract/Spec.lean)

ALTER OWNER checks the target catalog object, effective role membership, schema privileges and the ownership transition, including dependent array types. ALTER TABLE storage and trigger settings track relation, column, trigger and rule metadata. CREATE RULE checks the event relation, transition names, predicates and covered actions. [Ownership transitions](../SQLean/ObjectOwnerContract/Spec.lean) · [Relation settings](../scripts/check_relation_settings_cli.py) · [Rules](../scripts/check_rule_cli.py)

LOCK TABLE and SET CONSTRAINTS derive table grants and constraint timing transitions against explicit transaction metadata. [Transaction controls](transaction-control-contract.md)

SQL cursor declarations, FETCH/MOVE and CLOSE check a session portal registry and preserve the declared result descriptor. [Cursor contract](cursor-contract.md)

VACUUM, ANALYZE, CLUSTER and REINDEX have option and transaction contracts. Foreign-data wrappers, servers and user mappings have checked catalog transitions. [Maintenance](maintenance-contract.md) · [Foreign catalog](foreign-catalog-contract.md)

Role membership GRANT and REVOKE accept ordered lists of target roles and recipients. The checker fixes a grantor per target, derives each graph update, and reports a successor after every edit succeeds. The native gate compares the resulting membership edges, inherited privileges and SET options. [Membership checks](../scripts/check_membership_cli.py)

Owner-issued GRANT and REVOKE cover expanded object and column ACLs. ALTER DEFAULT PRIVILEGES tracks global and per-schema templates. [Object privileges](object-privileges.md) · [Default privilege rules](../SQLean/DefaultPrivilegeContract/Spec.lean)

Table DDL derives columns, keys, inherited attributes, partition bounds, generated and identity attributes, and storage settings for the registered table profiles. EXPLAIN checks options and each of PostgreSQL 16’s ten explainable grammar alternatives. The checker derives the native `QUERY PLAN` descriptor. For creation commands, `ANALYZE` determines whether the command changes the catalog. [Table DDL](table-ddl-contract.md) · [Table population checks](../scripts/check_create_population_cli.py) · [EXPLAIN children](../scripts/check_explain_children_cli.py)

LISTEN, NOTIFY, UNLISTEN, CHECKPOINT and DISCARD have typed operands, separate
static and rendering derivations, and explicit session preconditions. One-phase
transaction control covers transaction modes, chains and savepoints. The
transaction certificate derives a successor state and command tag from the
supplied effective session state. [Utility contract](utility-contract.md) ·
[Transaction contract](transaction-contract.md)

View definitions derive the relation identity, output descriptor and storage options. The replacement rule checks the existing column prefix, and recursive views use PostgreSQL’s equivalent CTE. Temporary views and automatically updatable check-option views have native catalog and write checks. SQL PREPARE, EXECUTE and DEALLOCATE track the prepared registry. TRUNCATE derives the covered physical target set. Writable WITH derives each binding in order and makes a mutation’s RETURNING descriptor visible to later bindings. [Views](view-contract.md) · [Prepared statements](prepared-statement-contract.md) · [TRUNCATE](truncate-contract.md) · [Writable WITH](writable-with-contract.md)

ARRAY(SELECT ...) derives its array element type, typmod, collation, non-null result and lexical parameters from a single child output column. ROW_NUMBER window projections check input key bindings and comparison support. The nominal cast checker resolves registered enum and regclass identities. BIT and VARBIT retain their widths. [Array subqueries](array-subquery-contract.md) · [Window rules](../SQLean/WindowContract/Spec.lean) · [Catalog types](catalog-casts.md)

Ordinary CREATE SCHEMA derives the namespace owner and creation privilege. Role creation, attribute changes, renames and removal track role state and schema ownership. GRANT and REVOKE track membership, grantors, ADMIN, INHERIT and SET options, and dependent grants. The enum checker tracks type and array names and ordered labels. Column B-tree indexes derive key operator classes, collations, INCLUDE attributes and catalog effects. [Schemas](create-schema-contract.md) · [Roles](role-ddl.md) · [Enum DDL](catalog-casts.md) · [Indexes](create-index-contract.md)

CALL checks a positional procedure invocation against supplied typed SQL or PL/pgSQL definitions. DROP FUNCTION, PROCEDURE and ROUTINE check the input signature and derive the successor registry. SET, RESET and SHOW use a typed PostgreSQL settings snapshot with effective session values, reset defaults, privileges and transaction scope. Direct aggregate projections cover COUNT, SUM, AVG, MIN and MAX with column grouping and FILTER. [Routine calls and removal](procedure-call-contract.md) · [Session settings](../SQLean/SessionGucContract/Spec.lean) · [Grouping](aggregate-contract.md)

Database CREATE, ALTER and DROP use an explicit database, role and namespace snapshot. The typed cursor registry checks DECLARE, FETCH, MOVE and CLOSE. LOCK TABLE and SET CONSTRAINTS use effective privileges, transaction state, lock modes and constraint timing. [Database DDL](database-ddl.md) · [Cursors](cursor-contract.md) · [Locking and constraints](transaction-control-contract.md)

Top-level UNNEST derives the element type, collation and ordered parameters of an array projection. The mutation rule uses that derivation for INSERT SELECT. Mixed enum tables support direct field projections, COUNT(*), grouping by input columns and direct column DISTINCT ON keys. A stock information_schema read preserves the SQL domain identity and derives the base type PostgreSQL sends to clients. [Set-returning SELECT](../SQLean/SetReturningContract/Spec.lean) · [Mixed table rows](../SQLean/CatalogStatementContract/RowSpec.lean) · [System views](../SQLean/SystemViewContract/Spec.lean)

Event trigger creation and enablement check the event name, permitted command tags, zero-argument handler and its event-trigger return type. Row policy creation and alteration resolve roles and table ownership, preserve omitted clauses and typecheck Boolean predicates in the target table’s scope. The native policy gate also queries the table under the affected role. [Event trigger checks](../scripts/check_event_trigger_cli.py) · [Row policy checks](../scripts/check_row_policy_cli.py)

Extended statistics check ordinary table ownership, keys in physical column order, selected kinds, single-expression statistics, generated names and target changes. The successor exposes the definitions recorded in the statistics catalog. [Statistics rules](../SQLean/StatisticsContract/Spec.lean) · [Native catalog checks](../scripts/check_statistics_cli.py)

## Embedded languages

SQL functions and procedures can contain a quoted command sequence, a BEGIN ATOMIC body, or a direct RETURN. The independent body judgment checks every covered command, including writes whose RETURNING list supplies the scalar result and EXPLAIN utilities in quoted and SQL-standard bodies. PL/pgSQL rules cover declarations, scalar assignment, GET DIAGNOSTICS, IF/ELSIF, WHILE, LOOP, FOREACH and integer FOR with labeled EXIT and CONTINUE, PERFORM, ASSERT, formatted, named and SQLSTATE RAISE with USING options and scalar or void RETURN. SELECT INTO and query FOR loops check writable destinations, output types and empty-result nullability for source-free and single-table queries. Bound cursors check positional and named arguments at OPEN or cursor FOR. FETCH, MOVE and CLOSE use their portal descriptors. PL functions can declare table row types and RECORD variables, access their fields and return named or anonymous composite values and sets. Ordinary embedded INSERT, UPDATE and DELETE check PL names, target-table columns and RETURNING destinations. Exception blocks check ordered SQLSTATE handlers, handler-local variables and rethrow. Each certificate binds positional arguments and local scope. A separate control-flow proof excludes normal fallthrough for certified scalar functions. SETOF scalar functions check the final SQL query or PL/pgSQL RETURN NEXT and single-column RETURN QUERY. Literal dynamic SELECT and DML templates check USING, INTO, RETURN QUERY and FOR. Implicitly bound embedded PL joins and nested queries, runtime-dependent command strings, polymorphic routines and unrestricted composite and dynamic record operations still need rules. [Routine bodies](routine-body-contract.md) · [SQL command sequences](sql-routine-commands.md) · [OUT, INOUT and RETURNS TABLE](routine-output-parameters.md) · [PL/pgSQL locals](plpgsql-locals.md) · [Embedded queries](plpgsql-relational-queries.md) · [Bound cursors](plpgsql-cursors.md) · [Dynamic SQL](plpgsql-dynamic-sql.md) · [Exception diagnostics](plpgsql-exception-contract.md) · [Row variables and results](plpgsql-records.md) · [Control flow](../SQLean/PLpgSQL/Flow.lean)

## Reproduction and remaining work

```sh
lake build --wfail
python3 scripts/check_postgresql_typed_families.py --report-json .lake/postgresql-typed-families.json
python3 scripts/check_postgresql_production_coverage.py --report-json .lake/postgresql-production-coverage.json
```

With the PostgreSQL 16.15 binaries, matching server development headers and Bison 3.8.2 installed, these commands reproduce the native source, production and routine checks.

```sh
pg_bin=/usr/lib/postgresql/16/bin
python3 -m pip install 'psycopg[binary]==3.2.13'
python3 scripts/check_interval_inputs_cli.py --local-bin "$pg_bin"
python3 scripts/check_range_search_cli.py --local-bin "$pg_bin"
python3 scripts/check_jsonpath_inputs_cli.py --local-bin "$pg_bin"
python3 scripts/check_polymorphic_routine_bodies_cli.py --local-bin "$pg_bin"
python3 scripts/check_plpgsql_trigger_bodies_cli.py --local-bin "$pg_bin"
python3 scripts/check_plpgsql_foreach_rows_cli.py --local-bin "$pg_bin"
python3 scripts/check_plpgsql_query_cli.py --local-bin "$pg_bin"
python3 scripts/check_postgresql_raw_actions_cli.py --local-bin "$pg_bin" --report-json .lake/native-raw-actions.json
python3 scripts/check_postgresql_typed_script_cli.py --local-bin "$pg_bin" --report-json .lake/typed-script.json
python3 scripts/check_postgresql_production_pairs_cli.py --local-bin "$pg_bin" --report-json .lake/production-pairs.json
python3 scripts/check_select_literal_inputs_cli.py --local-bin "$pg_bin" --report .lake/select-literal-inputs.json
python3 scripts/check_stock_scalar_inputs_cli.py --local-bin "$pg_bin"
python3 scripts/check_stock_table_inputs_cli.py --local-bin "$pg_bin"
python3 scripts/check_record_inputs_cli.py --local-bin "$pg_bin"
python3 scripts/check_vendored_postgresql_cli.py --local-bin "$pg_bin" --report-json .lake/postgresql-vendored-statements.json --require-complete
python3 scripts/check_postgresql_module_functions.py --local-bin "$pg_bin" --vendored-report .lake/postgresql-vendored-statements.json --report-json .lake/postgresql-module-functions.json
python3 scripts/check_typed_production_incidence_cli.py --local-bin "$pg_bin" --vendored-report .lake/postgresql-vendored-statements.json --report-json .lake/typed-production-incidence.json
python3 scripts/check_create_table_vendored_contract_cli.py --local-bin "$pg_bin" --vendored-report .lake/postgresql-vendored-statements.json --report-json .lake/create-table-vendored-contracts.json
python3 scripts/check_sql_source_bodies.py --local-bin "$pg_bin" --report-json .lake/sql-source-bodies.json
python3 scripts/check_plpgsql_source_bodies.py --local-bin "$pg_bin" --report-json .lake/plpgsql-source-bodies.json
python3 scripts/check_polymorphic_source_calls.py --local-bin "$pg_bin" --report-json .lake/polymorphic-source-calls.json
python3 scripts/check_sql_additional_invocations_cli.py --local-bin "$pg_bin" --report-json .lake/sql-additional-invocations.json
python3 scripts/check_vendored_guc_contracts.py --local-bin "$pg_bin" --vendored-report .lake/postgresql-vendored-statements.json --report-json .lake/vendored-guc-contracts.json
python3 scripts/check_sql_polymorphic_families_cli.py --local-bin "$pg_bin" --report-json .lake/sql-polymorphic-families.json
python3 scripts/check_initial_relation_audit_cli.py --local-bin "$pg_bin" --vendored-report .lake/postgresql-vendored-statements.json --report-json .lake/initial-relation-audit.json
python3 scripts/check_postgresql_static_progress.py --local-bin "$pg_bin" --vendored-report .lake/postgresql-vendored-statements.json --sql-report .lake/sql-source-bodies.json --plpgsql-report .lake/plpgsql-source-bodies.json --report-json .lake/postgresql-static-progress.json
python3 scripts/check_initial_catalog_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_creation_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_roles_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_session_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_expressions_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_sql_bodies_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_pl_bodies_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_pl_inline_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_foreign_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_replication_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_definitions_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_access_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_objects_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_transfer_cli.py --local-bin "$pg_bin"
python3 scripts/check_create_table_initial_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_functions_cli.py --local-bin "$pg_bin"
python3 scripts/check_embedded_statement_shapes_cli.py --local-bin "$pg_bin"
python3 scripts/check_extension_sql_definitions_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_catalog_select_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_database_transitions_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_table_inputs_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_destinations_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_call_resolution_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_external_registration_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_pl_entry_flow_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_search_methods_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_setting_domains_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_type_transitions_cli.py --local-bin "$pg_bin"
python3 scripts/check_plpgsql_command_binding_cli.py --local-bin "$pg_bin"
python3 scripts/check_catalog_sql_bodies_cli.py --local-bin "$pg_bin"
python3 scripts/check_sql_extended_invocations_cli.py --local-bin "$pg_bin" --report-json .lake/sql-extended-invocations.json
python3 scripts/check_sql_from_arguments_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_pl_stock_relations_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_pl_utilities_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_system_relations_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_operators_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_callable_cli.py --local-bin "$pg_bin"
python3 scripts/check_fresh_static_replay.py --local-bin "$pg_bin" --report-json .lake/fresh-static-replay.json
python3 scripts/check_initial_describe_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_object_alterations_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_utility_inputs_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_query_children_cli.py --local-bin "$pg_bin"
python3 scripts/check_initial_language_creation_cli.py --local-bin "$pg_bin"
python3 scripts/check_routine_signature_types_cli.py --local-bin "$pg_bin"
python3 scripts/check_plpgsql_query_value_cli.py --local-bin "$pg_bin"
python3 scripts/check_plpgsql_dynamic_cli.py --local-bin "$pg_bin"
python3 scripts/check_sql_registration_conversions.py --local-bin "$pg_bin"
python3 scripts/check_plpgsql_compilation_cli.py --local-bin "$pg_bin" --matrix
python3 scripts/check_exact_builtins_cli.py --local-bin "$pg_bin"
python3 scripts/check_plpgsql_reductions_cli.py --local-bin "$pg_bin" --report-json .lake/plpgsql-reductions.json
python3 scripts/summarize_postgresql_typed_coverage.py --definition-index .lake/definition-replay.tsv --open-index .lake/open-obligations.tsv > .lake/postgresql-typed-checkpoint.json
```

The [summary generator](../scripts/summarize_postgresql_typed_coverage.py) checks that the nineteen replay reports agree on the parser executable and their shared inputs. It verifies the inline compiler's body hashes, checks invocation receipts and recounts declaration results by source location. The saved summary records the report hashes. The PL/pgSQL compiler reduction report has its own inputs and is independent of that summary.

The public typed parser accepts all 276 application inputs (260 distinct), gaining 19 and preserving all 257 previously accepted records. On these same inputs PostgreSQL described 270 statements. SQLean certified 268 using their application schemas, registered system relations and inferred input types. All 268 ordered output descriptors matched. The other two are TPC-H Q15 view statements with native execution errors.
[Grammar evidence](../fixtures/postgresql_grammar/README.md) · [Same-input industrial comparison](corpus/typed-coverage-v0.37/README.md)

Full typed PostgreSQL 16 syntax and static validity remain open. Outstanding work
includes delegated object grants, expression and partial indexes, general view definitions, routine and type
resolution, grouping and window clauses, correlated scopes, more DDL object
kinds, and additional body forms outside the finite definition replay. The
creation results do not establish invocation behavior for deferred SQL or
dynamically constructed commands.
[Release obligations](releases/0.0.1-alpha.md)

The PL/pgSQL grammar inventory counts 250 upstream alternatives and 157 explicit Bison action cases. Its statement probes and unchanged regression body replay have separate denominators. [PL/pgSQL inventory](../fixtures/plpgsql_grammar/README.md)

After the tests and compiled trust audit finish, run `python3 -B scripts/clean_lean_intermediates.py --apply` from the checkout. Running it again without `--apply` previews any remaining generated files. The command keeps executable binaries and evidence. A later Lean build regenerates its intermediate files.
