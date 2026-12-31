# PostgreSQL corpus replay for the v0.37 typed parser

The [constraint rename comparison](2026-12-31-constraint-renames/README.md)
carries one detailed catalog through ADD, RENAME and DROP for a CHECK
and both ways of renaming a UNIQUE key. It settles 21 additional
statement and catalog pairs, with 12 successes and nine rejections.

The [cursor LIMIT replay](2026-12-31-cursor-limits/README.md) brings
static decisions to 512 of 572 upstream non-SELECT statements with
nine supplied tables and an explicitly empty public routine registry.
Tables alone yield 468 decisions. Of the 60 deferred with the empty
registry, 53 are cursor declarations with exact opening requirements,
six are constraint operations and one is a view over a standalone type.

The [registered view replay](2026-12-31-structured-views/README.md)
certifies an upstream view that casts a table row to a previously
created composite type. It requires the post-registration catalog
and preserves the row type's identity. Across 48 statement and
catalog combinations it adds ten valid definitions and four
alias errors.

The [maintenance replay](2026-12-31-maintenance/README.md)
raises static decisions from 458 to 468 of 572 upstream non-SELECT
statements with nine supplied tables and from 501 to 511 with an
explicitly empty public routine registry. The ten new decisions
preserve the distinction between performing maintenance and skipping
the table with a permission warning.

The [index definition replay](2026-12-31-index-definitions/README.md)
raises static decisions from 442 to 458 of 572 upstream non-SELECT
statements with nine supplied tables. With an explicitly empty public
routine registry the count rises from 485 to 501. The additions cover
12 ordinary B-tree definitions, three partial indexes and a hash index.

The [table and composite creation replay](2026-12-31-supplied-table-creation/README.md)
raises static decisions from 438 to 442 of 572 upstream non-SELECT
statements with nine supplied tables, and from 481 to 485 with an
explicitly empty public routine registry. The four additions cover
temporary shadowing, a 16-column `LIKE` copy, a composite attribute
and an array of table rows.

The [PL/pgSQL registration replay](2026-12-31-plpgsql-registration/README.md)
raises static decisions from 466 to 481 of 572 upstream non-SELECT
statements with nine tables and an explicitly empty public routine
registry. PostgreSQL installs 13 of the newly decided functions and
rejects two cursor argument lists. With tables alone, 438 statements
have decisions.

The [routine and rule target replay](2026-12-31-closed-targets/README.md)
raises static decisions from 464 to 466 of 572 upstream non-SELECT
statements with nine supplied tables and an explicitly empty public
routine registry. The parser now rejects a missing function taking
the `onek` row type and a rule whose event relation is absent.
With tables alone, the count remains 438.

The [UNIQUE replay](2026-12-31-unique-constraints/README.md)
decides 11 previously deferred additions on detailed table snapshots.
It also checks removal of a constraint and its backing index when
the catalog supplies their dependency. A separate 375-case comparison
covers integer limits, duplicate keys and NULL treatment.

The [integer CHECK replay](2026-12-31-alter-checks/README.md)
decides 12 previously deferred cases on detailed table snapshots.
For populated tables the parser can also use complete column values
to test a named integer constraint. Compact table counts are unchanged.

The [parallel worker replay](2026-12-31-parallel-workers/README.md)
adds seven valid `ALTER TABLE` decisions. With nine supplied public
tables the parser decides 438 of 572 upstream non-SELECT inputs.
Adding an explicitly empty public routine registry brings that count
to 464, leaving 108 deferred.

The earlier [SQL and PL/pgSQL body replay](2026-12-31-utility-bodies/README.md)
adds three valid judgments for a composite procedure output, a table
creation function and a block of literal dynamic commands. Of 572
upstream non-SELECT inputs, 431 have static decisions with nine supplied
tables. An explicitly empty public routine registry brings that count
to 457, leaving 115 deferred.

The earlier [table creation replay](2026-12-31-table-as/README.md)
resolves all 15 remaining `CreateTableAsStmt` cases in the 572 upstream
non-SELECT inputs. Nine supplied tables give 428 static decisions. An
explicitly empty public routine registry brings that count to 454,
leaving 118 deferred.

The earlier [composite and temporary view replay](2026-12-31-composite-views/README.md)
adds three valid definitions. Across 572 upstream non-SELECT inputs,
413 have static decisions with nine supplied tables. An explicitly
empty public routine registry brings the count to 439, leaving 133
deferred.

The earlier [view and wrapper replay](2026-12-31-missing-routine-calls/README.md)
checks an ordered aggregate view and three missing routine calls. Of
572 upstream non-SELECT inputs, 410 have decisions with nine supplied
tables. An explicitly empty public routine registry brings that count
to 436, leaving 136 deferred.

The [prepared statement replay](2026-12-31-parameter-inference/README.md)
resolves five PREPARE statements on nine supplied tables. With an
empty public routine registry, two SQL functions that read composite
arguments also gain decisions. This brings the totals to 409 and 432
decisions, respectively, on the same 572 non-SELECT inputs.

The [routine body replay](2026-12-31-row-and-cursor-bodies/README.md)
checks SQL functions returning named table rows and PL/pgSQL cursors
that fetch a bigint into an integer variable. It compares static
judgments with registration and first calls on PostgreSQL 16.15.

The [index and maintenance replay](2026-12-31-indexes-and-maintenance/README.md)
decides all 16 regression index definitions with a fresh index inventory
and a tablespace layout. With privilege and access facts, it also checks
all ten maintenance statements for both owners and non-owners.

The [latest plan replay](2026-12-31-plan-inputs/README.md) decides
303 of 327 EXPLAIN statements with the nine supplied tables and all
327 when the caller also declares an empty user routine registry.
The same replay checks the PostgreSQL error for an uncast NULL count
in FETCH WITH TIES on a query and in a view definition.

The [plan and body replay](2026-12-30-plans-and-bodies/README.md)
checks 55 cursor declarations in active and idle sessions. With empty table
and variable lists, it resolves 197 previously deferred PL/pgSQL
body occurrences while preserving the registration judgments.

The [nested scope replay](2026-12-29-regression-scopes/README.md) adds 47
decisions to the [earlier nine-table replay](2026-12-29-regression-tables/README.md),
bringing the total to 506 of 557 regression SELECTs. With an explicit
empty user routine registry, it adds 55 decisions for a total of 554 on
the same inputs. The [source index](2026-12-29-regression-scopes/regression-tables.json)
tracks the remaining 51 and three deferrals separately.

The [standalone target replay](2026-12-29-installed-targets/README.md)
decides 2,360 previously unsupported query and routine registry pairs.
It also corrects 14 EXPLAIN diagnostics and preserves 1,440 earlier
classifications. The [combined inventory](2026-12-29-installed-targets/installed-target-population.json)
counts 23,221 distinct pairs across the standalone replays. It counts
each original or generated call only once per registry.

The [installed query replay](2026-12-29-installed-queries/README.md)
checks 14,678 SQL texts under 16,940 distinct combinations of query
and supplied registry. It adds 4,771 acceptances and 9,123 matching
SQLSTATE rejections while retaining 3,046 earlier decisions. The
[combined inventory](2026-12-29-installed-queries/installed-query-population.json)
counts 19,407 distinct inputs across both standalone registry replays.

The [registered caller replay](2026-12-29-polymorphic-callers/README.md)
covers 1,937 distinct SQL texts under 2,467 query and registry
combinations. The checker accepts 1,383 and rejects 1,084. Calls
submitted alongside CREATE have separate counts. The independent
empty-table replay retains all 37,385 previous decisions.

The [field-notation replay](2026-12-29-field-notation/README.md)
adds 947 valid decisions and 2,245 matching SQLSTATE rejections. It
includes all 276 deferrals from the earlier field probe and 1,350
SQL and PL/pgSQL body checks. The
[cumulative inventory](2026-12-29-field-notation/population.json)
covers 202,821 statement and catalog combinations across thirteen
row call replays. Of these, 189,487 became decidable and 13,334
retained an earlier decision. The inventory contains 98,006 distinct
SQL sources.

The [correlated call replay](2026-12-29-correlated-calls/README.md)
adds 398 valid decisions and 642 matching SQLSTATE rejections, including
432 routine and anonymous block checks. The
[cumulative inventory](2026-12-29-correlated-calls/population.json)
covers 197,343 statement and catalog combinations across twelve row
call replays. Of these, 186,295 became decidable and 11,048 retained
an earlier decision. The inventory contains 95,348 distinct SQL sources.

The [correlated query replay](2026-12-29-correlated-system/README.md)
adds 1,188 valid decisions and 1,980 matching SQLSTATE rejections.
The [cumulative inventory](2026-12-29-correlated-system/population.json)
contains 191,487 statement and catalog combinations across eleven row
call replays. Of these, 185,255 became decidable and 6,232 retained an
earlier decision. The inventory contains 92,198 distinct SQL sources.

The [comma join replay](2026-12-29-join-lists/README.md) adds 366 valid
decisions and 1,146 matching SQLSTATE rejections. The
[cumulative inventory](2026-12-29-join-lists/population.json) covers
188,295 statement and catalog combinations across ten row call replays.
Of these, 182,087 became decidable and 6,208 retained an earlier decision.
The inventory contains 90,602 distinct SQL sources.

The [join replay](2026-12-29-system-joins/README.md) adds 2,814 valid
decisions and 2,802 matching SQLSTATE rejections. Its
[list survey](2026-12-29-system-joins/system-join-lists.json) supplied
the first 168 contexts of the comma join replay.

The [window and FILTER replay](2026-12-29-system-windows/README.md)
adds 2,626 valid decisions and 2,572 matching SQLSTATE rejections.
Its [join survey](2026-12-29-system-windows/system-joins.json)
provided the first 1,920 contexts for the join replay.

The [grouping sets and DISTINCT replay](2026-12-29-grouping-sets/README.md)
adds 3,190 valid decisions and 2,918 matching SQLSTATE rejections.
Its [window survey](2026-12-29-grouping-sets/system-windows.json)
provided the first 1,920 contexts for the window replay.

The [grouping replay](2026-12-29-system-grouping/README.md) adds
2,814 valid decisions and 4,866 matching SQLSTATE rejections. Its
[separate survey](2026-12-29-system-grouping/system-grouping-sets.json)
provided the first 1,680 contexts for the grouping sets replay.

The [application overload replay](2026-12-29-system-applications/README.md)
adds 11,321 valid decisions and 4,869 PostgreSQL-confirmed errors.
Its [inventory](2026-12-29-system-applications/population.json) counts
161,495 distinct contexts across five row call replays. Of these,
155,973 became decidable. The grouping replay resolves the 18 separate
grouping controls.

The [system column replay](2026-12-29-system-arguments/README.md)
adds 1,622 valid results and 28,556 rejections confirmed by PostgreSQL
16.15. Its [inventory](2026-12-29-system-arguments/population.json)
counts 143,105 distinct contexts across four row call replays, including
139,783 newly decided cases. The overload replay resolves the 14 cases
left open among 45 additional controls.

The [projection and record replay](2026-12-29-row-projections/README.md)
resolves 10,547 static checks, including the eleven controls deferred in
the two preceding row call replays. Its [inventory](2026-12-29-row-projections/population.json)
counts shared contexts once. The following system column replay resolves
the 11,198 calls left open across three system types.

The [stock row call replay](2026-12-29-stock-row-calls/README.md)
checks the 40 built-in names with a possible unary row overload and the
other 2,654 routine names. It resolves 12,386 checks, including all 320
stock calls deferred in the earlier audit and 1,440 body contexts.
Three valid contracts were unchanged and three controls were deferred.

The [explicit row call replay](2026-12-29-composite-calls/README.md)
resolves 86,672 static checks, including the 1,408 explicit calls left
open by the preceding replay. Two scalar bindings are unchanged. Eight
negative controls were deferred across two search paths.

The [composite argument replay](2026-12-29-composite-lookup/README.md)
resolves 22,441 previously unsupported static checks, including all 308
named-row cases from the preceding audit. It also corrects 12 false
rejections involving `record`. A [separate replay](2026-12-29-composite-lookup/composite-calls.json)
records the 1,408 deferrals at that checkpoint.

The [whole-row lookup replay](2026-12-29-row-lookup/README.md)
resolves 43,589 static checks, including all 5,388 cases from the previous
field notation audit. PostgreSQL accepts 834 and rejects 42,755.
The [separate application overload test](2026-12-29-row-lookup/nominal-rows.json)
had 308 deferrals for functions taking a named table row at that checkpoint.

The [nested call replay](2026-12-29-expression-lookup/README.md)
resolves 203,072 previously unsupported cases across two routine search
paths. It covers all 99,886 compatible combinations of outer function,
argument position and inner function in the fixed signature test,
plus queries with several nested calls and 207 new body decisions.
A [whole-row lookup audit](2026-12-29-expression-lookup/row-notation.json)
recorded 5,388 deferrals at that checkpoint.

The [implicit cast and multiple call tests](2026-12-29-implicit-lookup/README.md)
and a full replay of the generated cast inputs resolve 69,318 previously
unsupported cases across two search paths, including 210 SQL, PL/pgSQL
and `DO` body decisions. The parser now
checks the selected signature before converting a string literal and
uses the result of each call to check enclosing expressions.

The [variadic lookup replay](2026-12-29-variadic-lookup/README.md)
resolves 158 previously unsupported cases with competing array and JSON
functions, including 91 SQL, PL/pgSQL and `DO` bodies. A separate test
of 175 function names caught 47 incorrect return types and 18 false
rejections across two search paths. With bare `NULL`, 7,138 generated
queries now match the PostgreSQL binding or ambiguity on each path.

The [search path replay](2026-12-29-visible-overloads/README.md)
resolves 716 previously unsupported cases with competing scalar routines,
including 294 SQL, PL/pgSQL and `DO` bodies. A separate test of 989
built-in signatures caught 17 incorrect return types when application
routines came first on the search path. All 3,888 cases in that test now
match PostgreSQL 16.15.

The [catalog call replay](2026-12-28-catalog-coercions/README.md)
checks 84,354 generated programs, including 36,732 SQL and PL/pgSQL
definitions. It resolves 69,470 deferrals in the fresh database and
67,328 with the explicit empty table list. The parser matches
PostgreSQL on all 17,950 calls in the two untyped NULL samples.

The [scalar coercion replay](2026-12-28-scalar-coercions/README.md)
compares 5,244 programs. It resolves 3,530 deferrals in a fresh
database and 2,943 with an explicit empty table list, including 616
PL/pgSQL body checks in each profile. It also corrects five malformed
literals that passed through COLLATE and were previously accepted.

The [fixed scalar replay](2026-12-28-scalar-variadic/README.md)
covers 13,967 distinct programs. In each stock catalog profile, the parser
now decides 8,433 previously deferred statements and 3,260 PL/pgSQL
bodies. A separate [coercion screen](2026-12-28-scalar-variadic/coercion-screen.json)
originally recorded 160 deferrals among 192 programs.

The [JSON key and array replay](2026-12-28-json-variadic/README.md)
covers 5,544 distinct programs. The parser resolves 3,436 previous
deferrals in the fresh catalog and 3,434 with an explicit empty schema.
Each total includes 864 PL/pgSQL body checks. All 38 previously open
`jsonb_delete` cases now have decisions. A [separate screen](2026-12-28-json-variadic/fixed-scalar-screen.json)
identified the 192 VARIADIC calls resolved in the fixed scalar replay.

The [array and JSON replay](2026-12-28-array-json/README.md)
covers 2,824 distinct programs. In each of two stock catalog profiles,
the parser now decides 1,633 previously unsupported statements and 614
PL/pgSQL bodies.

The [array and scalar comparison](2026-12-28-scalar-inputs/README.md)
checks 25,323 distinct programs against PostgreSQL 16.15. In each of two
catalog profiles the parser resolves 22,242 statement deferrals and 168
PL/pgSQL body deferrals. It also corrects 86 previous results for
floating-point inputs, calendar fields and timestamp limits.

The [numeric and temporal range replay](2026-12-28-range-formats/README.md)
covers 30,441 distinct source texts in each of two catalog profiles.
The parser resolves 3,976 prior statement deferrals and 52 PL/pgSQL
body deferrals. PostgreSQL 16.15 accepts 984 and rejects 3,044 at the
corresponding stage. The [generated range sample](2026-12-28-range-formats/range-formats.json)
now has decisions for all 28,363 inputs, including the 1,997 previously
unsupported spellings.

The [range and text-search replay](2026-12-28-literal-inputs/README.md)
checks 6,564 distinct queries on PostgreSQL 16.15. In each of the fresh
and explicit empty catalogs, the parser resolves 6,236 prior deferrals.
PostgreSQL accepts 2,033 of them and rejects 4,203 with matching SQLSTATEs.

The [array and parameter replay](2026-12-28-declared-arrays/README.md)
covers `ANY`, `ALL`, `SOME` and array constructors with parameters.
Of [4,274 generated queries](2026-12-28-declared-arrays/quantified-parameters.json),
679 previously unsupported cases now have decisions in each stock
catalog. PostgreSQL accepts 208 of them and rejects 471. With
[369 declared type vectors](2026-12-28-declared-arrays/declared-predicates.json),
the contract resolves 94 earlier deferrals and corrects eight false
rejections. The independent checker accepts 122 more valid cases.

Both catalog profiles decide all [11,026 outer statements](2026-12-28-declared-arrays/literal-contexts.json)
and each separately reported body. The [78 caller-dependent occurrences](2026-12-28-declared-arrays/open-statements.json)
still need invocation inputs. The [145 supplied contexts](2026-12-28-declared-arrays/supplied-invocations.json)
retain their decisions and 116 separately validated registrations.
A [separate routine replay](2026-12-28-declared-arrays/visible-invocation.json) checks 95
invocation contexts, including eight PL/pgSQL registrations with
additional visible routines. These samples overlap.

The [fixed catalog sample](2026-12-27-stock-ddl/README.md)
retains decisions for 2,801 typed inputs and 27 separately reported
bodies in both profiles. The 169 utility and settings controls also
retain their earlier results.

The [isolation replay](2026-12-27-isolation/README.md) covers all
[2,339 commands](2026-12-27-isolation/isolation.tsv) in 124 specifications.
The two catalog profiles decide all 1,401 distinct texts and 22 body
occurrences under independent statement and invocation assumptions.

The [extension replay](2026-12-27-extension-routines/README.md) resolves
the previous 1,063 default and 2,064 explicit empty-table deferrals.
Both profiles now decide all [3,121 commands](2026-12-27-extension-routines/extensions.tsv).
The judgments describe individual commands under their stated assumptions.

The [system view and SQL body replay](2026-12-27-views/README.md)
decides all 753 standalone installation statements in both profiles
and resolves the nested array body for the seven specified types.
Its [earlier extension index](2026-12-27-views/extensions.tsv) provides
the baseline for the extension replay.

The [privilege and registration replay](2026-12-27-privileges/README.md)
adds 122 default decisions and 51 explicit empty-table decisions on the
same 753 installation inputs. Its [open index](2026-12-27-privileges/remaining.tsv)
contains the 18 views shared by both profiles and 22 additional function
declarations in the explicit profile.

The [installation SQL replay](2026-12-27-snowball/README.md) covers 753
statements from five files shipped with PostgreSQL 16.15. Stock text search
checks resolve 172 of them in each catalog profile. The
[remaining list](2026-12-27-snowball/remaining.tsv) distinguishes the 140
default and 91 explicit deferrals.

The [installed body replay](2026-12-27-installed-bodies/README.md)
records the final 11 decisions among the 585 direct PL/pgSQL programs.
It also checks a separate psql expansion that waits for a disconnected
backend. The [examples](../../plpgsql-installed-bodies.md) distinguish
fresh registration, conditional execution and changes caused by rendering.

The entries below give results at their respective checkpoints.

The [raw and witness replay](2026-12-27-raw-catalog/README.md) records
**14,923 decisions** and two empty scripts among 14,925 accepted inputs
using empty table and variable lists. The
[227 newly decided raw fixtures](2026-12-27-raw-catalog/raw-decisions.json)
include 62 valid and 165 invalid results. PostgreSQL 16.15 supplied
independent outcomes for all 227 inputs.

The [generated catalog replay](2026-12-27-generated-catalog/README.md)
decides all 6,204 nonempty accepted scripts and all 462 accepted
type names under the stated PostgreSQL 16.15 catalog assumptions.
The [265 script decisions](2026-12-27-generated-catalog/generated-scripts.json)
and [349 type-name decisions](2026-12-27-generated-catalog/generated-types.json)
come from separate grammar modes. The direct PL/pgSQL body check then
deferred [181 occurrences](2026-12-27-generated-catalog/remaining-plpgsql.tsv).

The [definition and lookup replay](2026-12-27-definitions-and-lookups/README.md)
decides **37,385 of 37,385** distinct upstream statements accepted by
PostgreSQL 16.15 with an explicit empty table list. Across the 324 new
decisions, 95 succeed and 229 fail. The separate generated replay still
defers [265 scripts](2026-12-27-definitions-and-lookups/remaining-generated.tsv).
The direct PL/pgSQL body check then deferred
[181 occurrences](2026-12-27-definitions-and-lookups/remaining-plpgsql.tsv).

The [catalog and privilege replay](2026-12-27-catalog-and-privileges/README.md)
decides **37,061 of 37,385** accepted statements (99.1%) with an explicit
empty table list. The 371 new decisions include 136 SELECTs and a SQL
function definition. The [324 remaining statements](2026-12-27-catalog-and-privileges/remaining-by-node.tsv)
include 109 SELECTs. The grammar replay separately defers 410 of 6,204
nonempty generated scripts.

The [window and catalog replay](2026-12-27-window-and-catalog/README.md)
decides **36,690 of 37,385** accepted statements (98.1%) with an explicit
empty table list. The 288 new decisions include 89 EXPLAIN commands and
eight PL/pgSQL blocks. The
[695 remaining statements](2026-12-27-window-and-catalog/remaining-by-node.tsv)
include 245 SELECTs. The separate grammar replay leaves 580 of 6,204
nonempty generated scripts deferred.

The [query and maintenance replay](2026-12-27-query-and-maintenance/README.md)
decides **36,402 of 37,385** accepted statements (97.4%) with an explicit
empty table list. The 193 new decisions include one SQL function and
11 dynamic PL/pgSQL blocks. The
[983 remaining statements](2026-12-27-query-and-maintenance/remaining-by-node.tsv)
include 253 SELECTs and 89 EXPLAIN statements. The separate grammar replay
leaves 700 of 6,204 nonempty generated scripts deferred.

The [utility and procedure replay](2026-12-27-utility-checks/README.md)
decides **36,209 of 37,385** accepted statements (96.9%) with an explicit
empty table list. The 471 new decisions include two SQL procedure bodies.
Among the [1,176 deferred statements](2026-12-27-utility-checks/remaining-by-node.tsv)
are 315 SELECTs and 94 EXPLAIN statements. The separate grammar replay
has 776 deferred cases among 6,204 nonempty generated scripts.

The [expression and catalog replay](2026-12-27-expression-and-catalog-checks/README.md)
decides **35,738 of 37,385** accepted statements (95.6%) with an explicit
empty table list. The 412 new decisions cover 299 SELECTs, 40 collation
declarations and 73 text search declarations and edits. The
[1,647 remaining cases](2026-12-27-expression-and-catalog-checks/remaining-by-node.tsv)
include 315 SELECTs. Among 6,204 nonempty generated scripts, 898 still defer.

The [catalog transition replay](2026-12-27-catalog-transitions/README.md)
decides **35,326 of 37,385** upstream statements (94.5%) with an explicit
empty table list. The 593 new decisions concern roles, object names
and ownership, domains, foreign data wrappers and query destinations.
The [2,059 remaining cases](2026-12-27-catalog-transitions/remaining-by-node.tsv)
include 614 SELECTs. The separate generated replay has 906 deferred
nonempty scripts.

The [binding and DDL replay](2026-12-27-bindings-and-ddl/README.md)
decides **34,733 of 37,385** accepted statements (92.9%) with an explicit
empty table list. Its 910 additional decisions cover SELECT calls, table
definitions, external routines, extensions and ALTER SYSTEM. Every
`CreateStmt` in this population now has a judgment under the stated
conditions. The [2,652 remaining deferrals](2026-12-27-bindings-and-ddl/remaining-by-node.tsv)
include 614 SELECTs.

The [call, cast and routine replay](2026-12-27-calls-casts-and-routines/README.md)
decides **33,823 of 37,385** accepted statements (90.5%) with an
explicit empty table list. Its 1,027 additional decisions cover SELECT
expressions, routine removal, SQL bodies and PL/pgSQL registration.
The reports record which bindings each decision requires. See the
[3,562 deferred statements](2026-12-27-calls-casts-and-routines/remaining-by-node.tsv)
by statement and first diagnostic.

The [extension and definition replay](2026-12-27-extensions-and-definitions/README.md)
decides **32,796 of 37,385** accepted statements (87.7%) with an
explicit empty table list. The additional 817 decisions cover literal
casts, text search, role membership, operators, aggregates and SQL
routine bodies. Both valid and invalid results can depend on catalog
assumptions. See the [4,589 remaining cases](2026-12-27-extensions-and-definitions/remaining-by-node.tsv)
by statement and first diagnostic.

The [query and routine replay](2026-12-27-query-bindings-and-routines/README.md)
decided 31,979 statements. It added conditional output descriptors for
1,882 queries and conditional registration for 425 PL/pgSQL routines.

The [earlier body index](2026-12-27-search-and-privileges/definition-replay.tsv)
records first-use judgments for SQL and PL/pgSQL. The new registration
actions preserve these judgments. The [coverage guide](../../postgresql-16-typed-coverage.md)
explains which catalog each comparison uses.

The [foreign object, enum and privilege replay](2026-12-27-foreign-enum-and-privileges/README.md)
added 368 conditional actions and five refutations. That parser
decided 29,672 of 37,385 accepted upstream statements (79.4%).

The [catalog and lock replay](2026-12-27-catalog-actions/README.md)
added 298 conditional decisions for user mappings, catalog queries,
standalone composites and table locks. With an explicit empty table list
that parser decided 29,299 of 37,385 accepted upstream statements (78.4%).

The [privilege and table constraint replay](2026-12-27-search-and-privileges/README.md)
added 74 conditional decisions with an explicit empty table list.
That brought coverage to 29,001 of 37,385 accepted upstream statements
(77.6%). The same checkpoint compares text search projections, LIKE
sources and PL/pgSQL body calls with additional catalog information.

The [sequence creation and settings replay](2026-12-26-sequence-creation/README.md)
added 129 static decisions with an explicit empty table list. The checker
decided 28,927 of 37,385 accepted upstream statements (77.4%).
All 53 distinct accepted examples across three syntax probes now have
typed trees.

The [identity sequence and role replay](2026-12-23-sequences-and-roles/README.md)
added 159 conditional role assignments and brought the earlier total to
28,798 decisions. That replay covered 19 previous syntax misses and
identified the 11 mixed ALTER TABLE and label-qualified cursor examples
covered on December 26.

The [object removal replay](2026-12-23-object-removal/README.md) adds 388
conditional decisions with an explicit empty table list. This brings
the total to 28,639 of 37,385 accepted upstream statements (76.6%).
A separate [closed type inventory](../../closed-type-drop.md) resolves 127 of
131 type and domain removals, or 130 with two more accessible namespaces.
These populations overlap.

The [destination replay](2026-12-23-destinations/README.md) covers all seven failures
from the previous 40-function comparison and 26 additional failures
in adjacent cases. PostgreSQL reproduced the original results for all
68 rendered functions. With only an empty table list, the checker
decides 28,251 of 37,385 accepted upstream statements (75.6%), including
184 new conditional judgments for named cursors.

The [qualified loop replay](2026-12-23-qualified-loops/README.md) covers the eight remaining
FOR headers in the preceding comparison and ten additional PL/pgSQL
cases. The [nested destination comparison](2026-12-23-qualified-loops/frontier/README.md)
found seven failures at that checkpoint in 40 functions, including two incorrect
renderings. With an empty table list the checker decides 28,067 of 37,385
upstream statements (75.1%), up by 227. The [SELECT](2026-12-23-qualified-loops/combined.json)
and [registration](2026-12-23-qualified-loops/registration.json) comparisons use separate
catalogs.

The [record-loop replay](2026-12-23-record-loops/README.md) covers all 54 cases in the
previous comparison plus 26 adjacent cases. With an empty table list,
the checker decides 27,840 of 37,385 accepted upstream statements (74.5%),
up by 261. The [SELECT comparison](2026-12-23-record-loops/combined.json) uses separate
routine and type inventories.

The [procedural mutation replay](2026-12-22-procedural-mutations/README.md)
covers all 108 accepted mutation and read examples, including the
38 PL/pgSQL cases missed below. A [separate test](2026-12-22-procedural-mutations/loops/README.md)
found 12 record-loop gaps at that checkpoint. The checker decides 27,579 of 37,385
accepted upstream statements with an empty table list, up by 227.

The [COPY and SELECT replay](2026-12-22-copy-and-signatures/README.md) resolves the ten
COPY parsing gaps below. It adds 132 static decisions with an empty
table list, for 27,352 of 37,385 accepted upstream statements.
[Combined mutation tests](2026-12-22-copy-and-signatures/combined/README.md) identified 38
PL/pgSQL examples that lacked typed trees.

The [field assignment replay](2026-12-22-field-targets/README.md)
decides 27,220 of 37,385 accepted statements with an explicit empty
table list. The 265 new decisions cover table registration and SELECT
inputs. Typed ASTs now cover all 14 previously missed MERGE and PL/pgSQL
examples. A new comparison finds ten gaps inside COPY.

The [declaration and relation replay](2026-12-22-anchored-declarations/README.md)
decides 26,955 of 37,385 accepted statements with an explicit empty
table list. Its 814 new decisions cover table registration, SELECT
dependencies and schema checks. The PL/pgSQL parser now handles all 16
previously missed declarations. A separate test records 12 accepted
assignments to fields of array elements that failed typed parsing then.
Two more examples failed on field targets in the INSERT arm of MERGE.

The [set operation and relation replay](2026-12-22-perform-sets/README.md)
decides 26,141 of 37,385 accepted statements with an explicit empty
table list. The 554 new decisions cover table creation, cursors,
sequences and publications. The parser now handles seven direct PERFORM
and eight SELECT INTO examples that previously failed. A separate
declaration test identifies 16 PL/pgSQL blocks that lacked typed ASTs at that point.

The [assignment and object lookup replay](2026-12-22-written-assignments/README.md)
decides 25,587 of 37,385 accepted statements with an explicit empty
table list. The 539 new decisions include eight guarded skips. Two
separate tests add 29 PL/pgSQL parses. Seven blocks using direct set
operations in PERFORM failed typed parsing in that replay.

The [cursor and relation target replay](2026-12-22-cursor-targets/README.md)
adds 1,064 decisions with an explicit empty table list. Of the 37,385
accepted statements, 25,048 now have a verdict. A separate PL/pgSQL
comparison adds 64 typed cursor examples and checks which child rows
PostgreSQL changes when the target includes or excludes descendants.

The [positioned write and missing target replay](2026-12-22-positioned-writes/README.md)
adds 865 decisions under an explicit empty table list. It covers 460 DROP
commands, 389 trigger declarations and 16 SQL routines. The cursor
tests exercise longer PL/pgSQL examples outside that population.

The [alteration and foreign key replay](2026-12-22-alter-targets/README.md)
decides another 1,202 distinct statements with an explicit empty table list.
These include 1,074 ALTER TABLE commands, 107 table definitions with
foreign keys and 21 SQL routine definitions. The separate body comparison
adds 22 SQL and three PL/pgSQL decisions under their reported type profiles.

The [table, index and routine replay](2026-12-22-stored-targets/README.md)
decides 1,937 more distinct statements under an explicit empty table list.
Of these, 1,116 require a missing parent and 791 require an absent index
or statistics target. The 31 new SQL body judgments account for 30
distinct statements. Two more PL/pgSQL bodies have record proofs.

The [privilege, replication and routine replay](2026-12-22-signatures/README.md)
decides 116 more distinct statements under an explicit empty table list.
It checks the procedure identities of 55 inquiries and rules out 42
replication declarations. The 21 new SQL body decisions account for 19
distinct statements. Seven more PL/pgSQL bodies have return proofs.

The [aggregate and table replay](2026-12-22-aggregate-scopes/README.md)
decides another 396 statements with an empty table list. It also checks
the effect of session commands in SQL functions and four PL/pgSQL returns
after argument resolution.

The [supplied-table replay](2026-12-22-supplied-scopes/README.md) resolves
93 more upstream statements with an explicit empty table list. It also
separates SQL composite descriptors from PL/pgSQL invocation checks.

The [adjacent grammar replay](2026-12-22-pair-boundary/README.md) adds 93 fragments and compares typed grouping against PostgreSQL on 774 ordinary statements.

The [setting and routine replay](2026-12-22-setting-hooks/README.md) measures how often a statement or body can be checked with only an empty table list. It also checks the effect of adding catalog facts.

The [transaction mode replay](2026-12-22-running-modes/README.md) checks running transaction characteristics, role statements with existing catalog inventories, SQL aggregate support functions and PL/pgSQL sequence caches.

The [time zone replay](2026-12-22-time-zone-offsets/README.md) checks decimal offsets in sessions and role defaults, sequence inventories, SQL function calls stored in views and prepared statements with parameter references in PL/pgSQL.

The [membership replay](2026-12-22-membership-identities/README.md) checks changes of session identity, ALTER TABLE lookups using rule metadata, EXPLAIN on polymorphic SQL calls and temporary view inspection in PL/pgSQL.

The [numeric defaults replay](2026-12-22-role-numbers/README.md) checks numeric settings on roles, optional LIKE copies, numeric ranges in SQL calls and PL/pgSQL errors in PREPARE and CREATE TEMP VIEW.

The [client encoding replay](2026-12-22-client-encoding/README.md) checks session and role settings, typed tables and LIKE, range constructors in SQL calls and dynamic commands in PL/pgSQL.

The [role enum replay](2026-12-22-role-enums/README.md) checks persistent defaults, sequence dependencies for identity columns, SQL helpers and PL/pgSQL aggregate calls.

The [session settings replay](2026-12-22-fixed-settings/README.md) checks settings fixed during a session, routine planner attributes, SQL calls with table inputs and PL/pgSQL scalar inputs.

The [cursor cardinality replay](2026-12-22-cursor-cardinality/README.md) checks forward-only cursors, routine ownership, independent SQL calls and composite PL/pgSQL inputs.

The [role defaults replay](2026-12-22-role-booleans/README.md) checks persistent Boolean settings, DROP dependency graphs, polymorphic SQL calls and PL/pgSQL domain initialization.

The [system type replay](2026-12-22-system-types/README.md) checks system type names and arrays, ALTER TABLE with ownership information, SQL function lookup and partially observed PL/pgSQL scans.

The [cursor session replay](2026-12-22-cursor-sessions/README.md) checks cursor phase and movement, role changes, mixed NULL inputs to SQL calls and partially observed PL/pgSQL series.

The [transaction control replay](2026-12-22-transaction-control/README.md) checks lock lookup, constraint timing, relation renames and routine decisions with partial inputs.

The [session identity replay](2026-12-22-identity-actions/README.md) checks role resets, extension addresses, aggregate queries and PL/pgSQL aggregate calls.

The [transaction mode replay](2026-12-22-transaction-modes/README.md) checks transaction settings, table creation, grouping in SQL functions and inherited domain constraints in PL/pgSQL.

The [settings and pagination replay](2026-12-22-stock-values/README.md) checks numeric and enum values, search paths, DateStyle changes, role actions, pagination and PL/pgSQL helper calls.

The [stock settings and calls replay](2026-12-21-stock-settings/README.md) checks session settings, database-specific role changes, DISTINCT ON and PL/pgSQL composite arithmetic.

The [session and routine replay](2026-12-21-session-actions/README.md) checks role actions, schema changes, extension privileges, signature order, polymorphic sorting and PL/pgSQL arrays.

The [routine lookup and assignment replay](2026-12-21-routine-lookup/README.md) covers routine identity, extension placement, column grants, function filters and composite row assignment.

The [schema move and routine replay](2026-12-21-relocations/README.md) compares namespace and privilege changes, Boolean expressions over polymorphic results and PL/pgSQL row streams.

The [dependency and projection replay](2026-12-21-dependencies/README.md) checks extension membership and comments, role changes, projected function results and PL/pgSQL scans.

The [object and routine replay](2026-12-21-object-paths/README.md) measures decisions with partial inventories, positional procedure calls and PL/pgSQL targets.

The [type lookup and polymorphic call replay](2026-12-21-type-paths/README.md) checks ownership, grants by non-owners and expression and table results.

The [prepared command and routine replay](2026-12-21-execution/README.md) checks session plans, owner revocations, SQL functions in FROM and protected PL/pgSQL loops.

The [registration and execution replay](2026-12-21-registrations/README.md) checks destination creation, grants and revocations, variadic SQL and PL/pgSQL result rows.

The [destination and routine replay](2026-12-21-destinations/README.md) checks query destinations, role and privilege lookup, SQL record descriptors and PL/pgSQL dynamic commands.

The [named call and catalog replay](2026-12-21-literals/README.md) checks polymorphic arguments, SQL overloads, domain constraints and SET SCHEMA with supplied catalogs.

The [compilation and call replay](2026-12-21-compilation/README.md) resolves eight initial PL/pgSQL compiler failures and tests named SQL and PL/pgSQL calls, row conversions, sequence loops and DROP privileges.

The [cursor and DDL replay](2026-12-21-portals/README.md) checks partial portal inventories, read-only transactions, role lookups, table alterations, positional SQL calls and PL/pgSQL compilation.

The [routine attributes and argument replay](2026-12-21-attributes/README.md) checks table creation, routine properties, SQL and PL/pgSQL signatures, polymorphic calls and domain constraints.

The [name resolution and handler replay](2026-12-21-resolutions/README.md) checks raw type names, ALTER targets, polymorphic calls and PL/pgSQL exception handlers.

The [identity and invocation replay](2026-12-21-identities/README.md) checks role declarations under session settings, alternate object inventories, polymorphic arguments and PL/pgSQL control flow.

The [transition replay](2026-12-21-transitions/README.md) checks cursor movement, DROP lookup without a dependency graph, omitted SQL arguments and mutable PL/pgSQL variables.

The [binding replay](2026-12-21-bindings/README.md) decides six more generated role changes and checks supplied type identities, overloaded SQL calls, PL/pgSQL arithmetic and character field assignments.

The [routine input replay](2026-12-21-routine-inputs/README.md) checks SQL overloads and relation dependencies with supplied catalogs. It also follows PL/pgSQL record fields across loop iterations and detects integer overflow on the executed path.

The [statement registration replay](2026-12-19-registrations/README.md) adds 108 rejections and 279 conditional judgments. All 2,474 deferred scripts in the 6,204 nonempty generated scripts now have structured prerequisites.

The [object lookup, settings and COPY replay](2026-12-19-lookups/README.md) adds three acceptances, 113 rejections and 257 conditional judgments. Among 6,204 nonempty generated scripts, 387 still lack structured prerequisites.

The [privileges and registrations replay](2026-12-19-privileges/README.md) adds 110 rejections and 392 conditional judgments across nine families. Among 6,204 nonempty generated scripts, 760 remain deferred without structured prerequisites.

The [object lookup and rename replay](2026-12-19-renames/README.md) adds 133 rejections and 448 conditional judgments on generated scripts with an empty table list. An explicit empty PL/pgSQL variable list now yields the same decisions, diagnostic codes and conditional judgments.

The [relation and settings replay](2026-12-19-settings/README.md) adds 148 rejections and 252 conditional judgments on the generated scripts. The explicit table list now gives 243 decisions and 191 conditional judgments for the 434 SQL declarations.

The [type and table replay](2026-12-19-types/README.md) adds 26 table creation rejections and three type modifier rejections. All 349 deferred type names and all 225 deferred direct PL/pgSQL inputs now have conditional judgments under the tables-only snapshot.

The [conversion and caller replay](2026-12-19-locals/README.md) records 45 additional rejections on generated statements, 44 more conditional PL/pgSQL judgments, and comparisons of sequence successors under supplied catalogs.

The [routine results replay](2026-12-19-rows/README.md) records 160 new decisions on generated index, statistics and large object privilege statements. It also covers 33 more conditional PL/pgSQL judgments and separate DROP checks with supplied catalogs.

The [domain replay](2026-12-19-domains/README.md) measures registration requirements, object addresses, domain and composite arguments, polymorphic NULLs and PL/pgSQL execution. It separates 362 new decisions on generated statements from 22 new conditional judgments on PL/pgSQL programs.

The [namespace replay](2026-12-16-namespaces/README.md) compares table commands, type and callable prerequisites, policy and trigger predicates, trigger firings and routine settings. The [contextual literal replay](2026-12-16-contexts/README.md) checks predicates, pagination, CYCLE marks, SQL utilities and PL/pgSQL first use. The [lookup and execution replay](2026-12-16-lookups/README.md) separates SQL field and function resolution, PL/pgSQL local type and cursor checks, CTE planning, and prepared statement effects. The [overload and invocation replay](2026-12-16-overloads/README.md) gives separate comparison counts for supplied arguments, schemas, keys and memberships. The [trigger and handler replay](2026-12-16-triggers/README.md) also compares the explicit empty catalog with first-use results for all 585 PL/pgSQL programs.

The typed parser accepted **276 of 276** pinned application inputs, covering all 260 distinct SQL texts. Matching each input by ID and SHA-256 against v0.36 gives 257 preserved acceptances, 19 gains and zero regressions. The change also adds 19 distinct SQL texts. The three input fixture digests and all 276 raw-parser outcomes match the preceding checkpoint. [v0.36 checkpoint](../values-queries-v0.36/README.md) · [Audit](audit.json) · [Per-input results](results.jsonl)

The gains comprise both TPC-H Q15 view statements, BenchBase Twitter's DEFAULT-valued insert, 15 River commands and Temporal's membership-pruning DELETE. River exercises writable common table expressions, a window inside a CASE, nominal casts, BIT(8), and index inference predicates. Temporal uses an array-valued subquery with ANY. The application syntax cohort contains 104 BenchBase, 56 River and 116 Temporal inputs. [Typed contract coverage](../../postgresql-16-typed-coverage.md)

The default PostgreSQL 16.15 grammar replay also preserved every expected disposition on its existing cohort. It produced 12,975 acceptances and three expected rejections on 12,978 inputs (12,844 distinct SQL texts), passed 44 protocol checks, and observed 125 outer statement families and 2,398 distinct reductions. The 54 fixture digests and the checker match base revision `ad15c585155ff7fc2c5fc4c9746905e4959ff5eb`. The separate production-witness population is outside this comparison. [Grammar replay with input hashes](grammar.json) · [v0.36 grammar counts](../../values-query-contract-v0.36.md)

The industrial syntax runner used `--assurance syntax` and pglast 7.21 with its PostgreSQL 17.7 raw parser. The grammar runner checked source-preserving derivations against the pinned PostgreSQL 16.15 grammar.

The static replay installed 15 hash-checked schema files in a private PostgreSQL 16.15 cluster. PostgreSQL described 270 of the 276 statements. SQLean certified **268**, comprising 100 BenchBase, 55 River and 113 Temporal statements. All 268 matched the server’s column count, ordered names and types, including type modifiers. Parameters used the server-inferred types and were declared nullable. PostgreSQL’s row descriptions omit expression nullability. [Per-input certificates and native results](application-contracts.json)

The two remaining described statements are TPC-H Q15’s CREATE VIEW, whose definition contains an external parameter, and DROP VIEW, whose target is absent in the replay database. SQLean reports both invalid. A separate native gate executes the two exact inputs and observes SQLSTATEs `42P02` and `42P01`. Six other inputs fail PostgreSQL’s Parse step in the pinned environment. [Q15 execution checks](../../../scripts/check_view_cli.py) · [Pinned schemas](../../../fixtures/external_postgresql/contract_schemas.json)

The family gate registers a positive independent certificate for **124 of 125** outer statement families. PostgreSQL 16.15 unconditionally rejects the remaining family, CREATE ASSERTION. The family witness identifies one derivation in each positive family. [Family witnesses](families.json) · [Assertion rejection rule](../../../SQLean/AssertionContract.lean)

```sh
lake build --wfail
python3 -m venv .lake/corpus-venv
.lake/corpus-venv/bin/python -m pip install -r scripts/requirements-corpus.txt
.lake/corpus-venv/bin/python scripts/audit_postgresql_corpus.py --output .lake/industrial-v037
python3 scripts/check_postgresql_grammar_cli.py --report-json .lake/grammar-v037.json
.lake/corpus-venv/bin/python scripts/audit_application_contracts.py \
  --local-bin /path/to/postgresql-16.15/bin --report-json .lake/application-contracts.json
```

The source-production suite exercised all 3,283 source-reachable grammar productions in six modes on 2,581 witnesses. Rule 148 requires a lookahead token the lexer cannot produce there. The separate default-mode typed replay accepts 1,251 of 1,305 generated SQL texts and certifies 132 under an empty table catalog. It observes 1,840 distinct reductions in typed inputs and 256 in positive certificates. [Raw production inventory](raw-productions.json) · [Typed production replay](typed-productions.json)

Across the 54 grammar fixtures the typed parser accepts **12,589 of 12,978** inputs. With no declared tables or parameters, 1,678 receive positive static certificates, 2,733 are classified invalid and 8,178 reach a contract boundary. The typed parser rejects 389. Typed inputs contain 2,333 distinct grammar reductions, of which 670 occur in at least one positive certificate. [Per-fixture and per-family results](typed-corpus.json)

The unchanged PostgreSQL PL/pgSQL corpus has 254 definitions and DO statements. The typed parser accepts 252. PostgreSQL rejects the two remaining source definitions with SQLSTATE `42601`. Lean checks that the offending fragments have no grammar derivation, and the native gate checks the error locations. [Rejection checks](../../../scripts/check_plpgsql_rejections_cli.py)

In the empty catalog, 70 receive positive certificates, 72 are classified invalid and 110 reach a contract boundary. [Individual PL/pgSQL body results](pl-bodies.json)

All 195 captured native workflow commands passed locally on PostgreSQL 16.15, using the same frozen executable as the application and family audits (`df8049c6bf19`). Both Lean test executables passed, including 4,144 binding and depth comparisons. The Python suite passed 1,393 tests. The compiled trust audit examined 82,098 project declarations. [Checks, executable and source inventory hashes](native-ci.json)
