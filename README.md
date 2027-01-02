# SQLean

The planned **0.0.1-alpha** release is held until full PostgreSQL contract
coverage is complete. APIs and proof profiles remain experimental; the
[coverage and release checklist](docs/releases/0.0.1-alpha.md) records the
current assurance levels and outstanding obligations.

A Lean 4 SQL parser with public AST interfaces, canonical SQL rendering, and proof-carrying static validation. It supports SELECT with joins, grouping, aggregates, derived tables, ordinary and recursive CTEs, UNION/UNION ALL, and queries without FROM, plus INSERT, UPDATE, DELETE and PostgreSQL 16 MERGE. PostgreSQL extensions include DISTINCT ON, aggregate FILTER, casts, LIKE/ILIKE, IN/BETWEEN, NULLS ordering, and mutation RETURNING. The advanced statement interface also supports correlated IN/EXISTS and scalar subqueries, LATERAL, USING/NATURAL joins, INTERSECT/EXCEPT, ON CONFLICT, INSERT SELECT, NULL, exact decimal/exponent literals, typed parameters, and table DDL. The project uses Lean **4.34.0**, with no external Lean package dependencies.

The independent proof tier covers a growing set of typed statements. The
[PostgreSQL 16 bootstrap checkpoint](docs/postgresql-16-typed-coverage.md)
describes the SELECT, mutation, table DDL, transaction, utility and embedded
language rules, their native checks, and the remaining typed coverage. The typed parser accepts all 276 statements in the [pinned application syntax cohort](docs/corpus/typed-coverage-v0.37/README.md).
The public CLI selects a statement-specific profile with `--assurance contract`. PostgreSQL 16.15 described 270 of those inputs. SQLean certified 268 matching output descriptors and identified both Q15 view errors. The frozen replay also records one positive certificate for every executable statement family.

The [production-pair replay](docs/postgresql-16-typed-coverage.md#production-pairs) checks 18,429 generated inputs across the six PostgreSQL parser modes. The public parser handles all 16,453 native successes. The [adjacent rule audit](docs/production-pair-boundary.md) adds 93 accepted fragments. Across both generated sets, 20,985 positional pairs have grammar witnesses, including 19,624 seen on PostgreSQL-accepted inputs. With the stated fresh catalog, stock types and empty PL/pgSQL environment, all 16,450 nonempty inputs receive static decisions. Three scripts are empty. A [separate replay](docs/corpus/typed-coverage-v0.37/2026-12-23-sequences-and-roles/fresh-static-replay.json) gives static decisions for every nonempty success among 12,413 distinct raw-action inputs and 2,512 production witnesses in those contexts. The full-source replay produces typed ASTs for all 37,385 native-accepted statements among 37,807 distinct SQL slices from 286 upstream files. The initial catalog decides all 37,385 of those statements, with 9,570 positive judgments and 27,815 rejections. The [body comparison](docs/postgresql-16-typed-coverage.md#sql-and-plpgsql-definitions) separates registration, first use and conditional judgments. [Whole-source results](docs/postgresql-16-typed-coverage.md#whole-source-replay)

The [routine body replay](docs/corpus/typed-coverage-v0.37/2027-01-02-routine-bodies/README.md)
checks two upstream SQL wrappers with their row-field helper installed.
The separate PL/pgSQL controls add 33 first-use decisions for trigger
arrays and exception handlers. All 69 functions still register.
The [failure replay](docs/corpus/typed-coverage-v0.37/2027-01-02-body-failures/README.md)
checks both wrappers with incompatible helpers. It also settles ten
more PL/pgSQL first uses, including early returns and errors raised
inside handlers.
The [trigger and handler replay](docs/corpus/typed-coverage-v0.37/2027-01-02-trigger-rows/README.md)
settles the remaining 15 first uses in this set. With the specified
inputs, 27 succeed and 42 fail. A separate firing test changes
`NEW.i` to check which branch runs.
The [PL/pgSQL assignment replay](docs/corpus/typed-coverage-v0.37/2027-01-02-query-assignments/README.md)
settles ten FETCH and SELECT INTO controls. A bigint count can
be assigned to a smallint, with overflow checked at execution.

The [installed helper replay](docs/corpus/typed-coverage-v0.37/2027-01-02-installed-helpers/README.md)
also checks ten upstream EXPLAIN statements over a PL/pgSQL identity
and a cursor limit returned by a stable SQL function.

The [constraint rename comparison](docs/corpus/typed-coverage-v0.37/2026-12-31-constraint-renames/README.md)
carries one detailed catalog through ADD, RENAME and DROP for a CHECK
and both ways of renaming a UNIQUE key. It settles 21 additional
statement and catalog pairs, with 12 successes and nine rejections.
The [direct DROP INDEX checks](docs/corpus/typed-coverage-v0.37/2027-01-01-constraint-index-drop/README.md)
also reject removal of a UNIQUE constraint’s backing index before and
after the rename.
The [CHECK validation replay](docs/corpus/typed-coverage-v0.37/2027-01-02-check-validation/README.md)
uses stored integer comparisons and complete column values. It
decides 14 populated validations, with nine successes and five
`23514` violations.

The [installed aggregate replay](docs/corpus/typed-coverage-v0.37/2027-01-02-installed-aggregates/README.md)
checks six upstream SELECTs against their aggregate declarations
and transition functions, including both forms of `newcnt`.

The [temporary sequence replay](docs/corpus/typed-coverage-v0.37/2027-01-02-temporary-sequences/README.md)
checks three SELECTs and two EXPLAINs with both fresh and exhausted
counters in the active PostgreSQL session.

The [installed plan filters](docs/corpus/typed-coverage-v0.37/2027-01-02-explain-filters/README.md)
check 18 SELECTs and the commands inside three PL/pgSQL helpers.
They also cover int4 inference for a generic plan's parameter.

The [parallel function replay](docs/corpus/typed-coverage-v0.37/2027-01-02-parallel-functions/README.md)
checks four upstream EXPLAIN statements and their SELECT children
with the PL/pgSQL functions installed at each source location.

The [whole-row replay](docs/corpus/typed-coverage-v0.37/2027-01-02-lateral-projections/README.md)
checks three upstream SELECTs and three EXPLAINs with their SQL
helpers installed. It resolves an implicit lateral reference to a
named table row and checks the result through both wrapper bodies.

The [membership replay](docs/corpus/typed-coverage-v0.37/2027-01-02-identity-membership/README.md)
derives the Boolean or NULL result of 15 upstream IN and NOT IN
queries with their PL/pgSQL identity functions installed.

The [routine DROP replay](docs/corpus/typed-coverage-v0.37/2027-01-02-stock-routine-drops/README.md)
settles 64 additional signatures with an explicitly empty public
routine registry. Of 354 upstream routine drops, 12 still need
type or schema facts with an empty table list. A separate replay
supplies those facts and checks the resulting decisions.

The [grouped join replay](docs/corpus/typed-coverage-v0.37/2027-01-02-joined-records/README.md)
checks the type and fields of an aliased join row in 18 generated
INNER and RIGHT JOIN cases. The two upstream LEFT JOIN queries
still defer because PostgreSQL 16.15 reports an internal error.

The [cursor opening replay](docs/corpus/typed-coverage-v0.37/2027-01-02-cursor-openings/README.md)
adds 53 conditional DECLARE judgments. Of 572 upstream non-SELECT
statements mentioning one of nine supplied tables, 521 receive a
static decision with tables alone and 565 with an explicitly empty
public routine registry. The latter leaves six constraint operations
and one view over a standalone type undecided. An opening describes
which sessions can bind the cursor. The caller still supplies the
session to get a concrete successor.
In an [active read-only session](docs/corpus/typed-coverage-v0.37/2027-01-02-read-only-cursors/README.md)
with the empty public registry, all 55 declarations receive a
decision, including the JOIN USING and FETCH WITH TIES queries.

The [registered view replay](docs/corpus/typed-coverage-v0.37/2026-12-31-structured-views/README.md)
certifies an upstream view that casts a table row to a previously
created composite type. It requires the post-registration catalog
and preserves the row type's identity. Across 48 statement and
catalog combinations it adds ten valid definitions and four
alias errors.

The [maintenance replay](docs/corpus/typed-coverage-v0.37/2026-12-31-maintenance/README.md)
raises static decisions from 458 to 468 of 572 upstream non-SELECT
statements with nine supplied tables and from 501 to 511 with an
explicitly empty public routine registry. The ten new decisions
preserve the distinction between performing maintenance and skipping
the table with a permission warning.

The [index definition replay](docs/corpus/typed-coverage-v0.37/2026-12-31-index-definitions/README.md)
raises static decisions from 442 to 458 of 572 upstream non-SELECT
statements with nine supplied tables. With an explicitly empty public
routine registry the count rises from 485 to 501. The additions cover
12 ordinary B-tree definitions, three partial indexes and a hash index.

The [table and composite creation replay](docs/corpus/typed-coverage-v0.37/2026-12-31-supplied-table-creation/README.md)
raises static decisions from 438 to 442 of 572 upstream non-SELECT
statements with nine supplied tables, and from 481 to 485 with an
explicitly empty public routine registry. The four additions cover
temporary shadowing, a 16-column `LIKE` copy, a composite attribute
and an array of table rows.

The [PL/pgSQL registration replay](docs/corpus/typed-coverage-v0.37/2026-12-31-plpgsql-registration/README.md)
raises static decisions from 466 to 481 of 572 upstream non-SELECT
statements with nine tables and an explicitly empty public routine
registry. PostgreSQL installs 13 of the newly decided functions and
rejects two cursor argument lists. With tables alone, 438 statements
have decisions.

The [routine and rule target replay](docs/corpus/typed-coverage-v0.37/2026-12-31-closed-targets/README.md)
raises static decisions from 464 to 466 of 572 upstream non-SELECT
statements with nine supplied tables and an explicitly empty public
routine registry. The parser now rejects a missing function taking
the `onek` row type and a rule whose event relation is absent.
With tables alone, the count remains 438.

The [UNIQUE replay](docs/corpus/typed-coverage-v0.37/2026-12-31-unique-constraints/README.md)
decides 11 previously deferred additions on detailed table snapshots.
It also checks removal of a constraint and its backing index when
the catalog supplies their dependency. A separate 375-case comparison
covers integer limits, duplicate keys and NULL treatment.

The [integer CHECK replay](docs/corpus/typed-coverage-v0.37/2026-12-31-alter-checks/README.md)
decides 12 previously deferred cases on detailed table snapshots.
For populated tables the parser can also use complete column values
to test a named integer constraint. Compact table counts are unchanged.

The [parallel worker replay](docs/corpus/typed-coverage-v0.37/2026-12-31-parallel-workers/README.md)
adds seven valid `ALTER TABLE` decisions. With nine supplied public
tables the parser decides 438 of 572 upstream non-SELECT inputs.
Adding an explicitly empty public routine registry brings that count
to 464, leaving 108 deferred.

The earlier [SQL and PL/pgSQL body replay](docs/corpus/typed-coverage-v0.37/2026-12-31-utility-bodies/README.md)
adds three valid judgments for a composite procedure output, a table
creation function and a block of literal dynamic commands. Of 572
upstream non-SELECT inputs, 431 have static decisions with nine supplied
tables. An explicitly empty public routine registry brings that count
to 457, leaving 115 deferred.

The earlier [table creation replay](docs/corpus/typed-coverage-v0.37/2026-12-31-table-as/README.md)
resolves all 15 remaining `CreateTableAsStmt` cases in the 572 upstream
non-SELECT inputs. Nine supplied tables give 428 static decisions. An
explicitly empty public routine registry brings that count to 454,
leaving 118 deferred.

The earlier [composite and temporary view replay](docs/corpus/typed-coverage-v0.37/2026-12-31-composite-views/README.md)
adds three valid definitions. Across 572 upstream non-SELECT inputs,
413 have static decisions with nine supplied tables. An explicitly
empty public routine registry brings the count to 439, leaving 133
deferred.

The earlier [view and wrapper replay](docs/corpus/typed-coverage-v0.37/2026-12-31-missing-routine-calls/README.md)
checks an ordered aggregate view and three missing routine calls. Of
572 upstream non-SELECT inputs, 410 have decisions with nine supplied
tables. An explicitly empty public routine registry brings that count
to 436, leaving 136 deferred.

The [prepared statement replay](docs/corpus/typed-coverage-v0.37/2026-12-31-parameter-inference/README.md)
resolves five PREPARE statements on nine supplied tables. With an
empty public routine registry, two SQL functions that read composite
arguments also gain decisions. This brings the totals to 409 and 432
decisions, respectively, on the same 572 non-SELECT inputs.

The [routine body replay](docs/corpus/typed-coverage-v0.37/2026-12-31-row-and-cursor-bodies/README.md)
checks SQL functions returning named table rows and PL/pgSQL cursors
that fetch a bigint into an integer variable. It compares static
judgments with registration and first calls on PostgreSQL 16.15.

The [index and maintenance replay](docs/corpus/typed-coverage-v0.37/2026-12-31-indexes-and-maintenance/README.md)
decides all 16 regression index definitions with a fresh index inventory
and a tablespace layout. With privilege and access facts, it also checks
all ten maintenance statements for both owners and non-owners.

The [plan replay](docs/corpus/typed-coverage-v0.37/2026-12-31-plan-inputs/README.md)
decides 303 of 327 EXPLAIN statements with nine supplied tables and
all 327 when the caller also supplies an empty user routine registry.
With that registry and an explicit transaction state, the
[cursor replay](docs/corpus/typed-coverage-v0.37/2026-12-30-plans-and-bodies/README.md)
decides all 55 cursor declarations. A separate check resolves 197 PL/pgSQL body
occurrences with empty table and variable lists.

The [supplied-table replay](docs/corpus/typed-coverage-v0.37/2026-12-29-regression-scopes/README.md)
checks 557 PostgreSQL regression SELECTs. SQLean decides 506 with nine
table descriptors and 554 when the caller also declares an empty user
routine registry. Both counts refer to the same queries. The three
remaining cases in the second configuration involve a named composite
type and two PostgreSQL internal errors on grouped joins.

The [standalone target replay](docs/corpus/typed-coverage-v0.37/2026-12-29-installed-targets/README.md)
adds 2,360 static decisions for calls in SELECT lists, calls over
VALUES and EXPLAIN queries with supplied functions. It also corrects
14 cases where an option error hid a failure in the query being
explained. The replay checks which function PostgreSQL selects when
a supplied function shares a name with a built-in.

The [installed function replay](docs/corpus/typed-coverage-v0.37/2026-12-29-installed-queries/README.md)
adds 13,894 decisions for standalone SELECTs over SQL and PL/pgSQL
functions in FROM. The checker follows the visible columns through
filters, grouping, ordering and pagination. It distinguishes a call
skipped by `LIMIT 0` from a call that raises an error.

A standalone SELECT or CALL can use a supplied routine registry to
check supported polymorphic SQL and PL/pgSQL calls. The
[caller replay](docs/corpus/typed-coverage-v0.37/2026-12-29-polymorphic-callers/README.md)
resolves 2,467 previously unsupported query and registry combinations.
It checks the argument types and output columns of each call separately.

The [field-notation replay](docs/corpus/typed-coverage-v0.37/2026-12-29-field-notation/README.md)
adds 3,192 static decisions, including 1,350 SQL and PL/pgSQL bodies.
PostgreSQL 16.15 confirms 947 acceptances and 2,245 rejections.
The checker now follows partial column aliases, resolves duplicate
field names and checks grouping when a projected call uses a derived row.

The [correlated call replay](docs/corpus/typed-coverage-v0.37/2026-12-29-correlated-calls/README.md)
adds 1,040 static decisions, including 432 SQL and PL/pgSQL bodies.
The checker distinguishes physical system columns, ordinary fields and
functions applied to whole rows. It uses the query that owns a
`count` argument to check whether the aggregate is allowed there.
PostgreSQL 16.15 agrees with 398 acceptances and 642 rejections.

The [correlated query replay](docs/corpus/typed-coverage-v0.37/2026-12-29-correlated-system/README.md)
adds 3,168 static decisions for `EXISTS` and `NOT EXISTS` in queries,
SQL routines and PL/pgSQL bodies. Each resolved system-column argument
identifies its relation and the number of query levels to its owner.
These results assume supplied tables, routines and search paths.

The [comma join replay](docs/corpus/typed-coverage-v0.37/2026-12-29-join-lists/README.md)
adds 1,512 decisions across direct queries and SQL and PL/pgSQL bodies.
The PostgreSQL parser now retains comma-separated `FROM` items in the typed AST and
printed SQL. This preserves the distinction between an ambiguous system
column in `FROM t a, t b` and a missing one in `FROM t a CROSS JOIN t b`.

The [join replay](docs/corpus/typed-coverage-v0.37/2026-12-29-system-joins/README.md)
adds 5,616 static decisions for calls on system columns, including 2,592
SQL and PL/pgSQL bodies. PostgreSQL 16.15 accepts 2,814 and rejects
2,802 with matching SQLSTATEs. The checker tracks which table supplies
each argument and which fields can be null after an outer join.

The [window and FILTER replay](docs/corpus/typed-coverage-v0.37/2026-12-29-system-windows/README.md)
adds 5,198 static decisions for calls on system columns, including 2,592
SQL and PL/pgSQL bodies. PostgreSQL 16.15 accepts 2,626 of these cases
and rejects 2,572 with matching SQLSTATEs.

The [grouping sets and DISTINCT replay](docs/corpus/typed-coverage-v0.37/2026-12-29-grouping-sets/README.md)
resolves 6,108 additional static checks with supplied catalogs. PostgreSQL
16.15 accepts 3,190 and rejects 2,918. These include 2,592 SQL and PL/pgSQL
bodies. The checker tracks which expressions appear in every grouping
set and when a primary key permits a reference to another column.

The [grouping replay](docs/corpus/typed-coverage-v0.37/2026-12-29-system-grouping/README.md)
resolves 7,680 previously unsupported checks, including 2,268 SQL and
PL/pgSQL bodies. It tracks selected functions and input columns across
grouping keys, output aliases, aggregate arguments and sort expressions.

The [system column overload replay](docs/corpus/typed-coverage-v0.37/2026-12-29-system-applications/README.md)
resolves 16,190 previously unsupported checks, including 1,260 SQL and
PL/pgSQL bodies. It covers application routines competing with built-ins,
function-style casts and polymorphic returns. The grouping replay resolves
all 18 separate `GROUP BY` controls from that checkpoint.

The [system column replay](docs/corpus/typed-coverage-v0.37/2026-12-29-system-arguments/README.md)
resolves 30,178 previously unsupported static checks, including 1,044 SQL
and PL/pgSQL bodies. It covers all six system columns as single arguments
to 3,104 stock routine or type names. The later overload replay resolves
the 14 controls involving application signatures and shadowed types.

The [row projection and record replay](docs/corpus/typed-coverage-v0.37/2026-12-29-row-projections/README.md)
resolves 10,547 previously unsupported contexts, including all eleven
controls left open by the two row call replays below. The checker
distinguishes a projected column from a routine call and validates
anonymous record arguments against the selected table type. The later
system column replay resolves the 11,198 calls left open here.

The [built-in row call replay](docs/corpus/typed-coverage-v0.37/2026-12-29-stock-row-calls/README.md)
checks all 2,694 PostgreSQL 16.15 routine names with a single table row
as the argument. It resolves 12,386 previously unsupported static checks
across queries and nine forms of SQL and PL/pgSQL bodies. A call such as
`pg_catalog.array_agg(m.*)` retains the table identity in its array result.

The [explicit row call replay](docs/corpus/typed-coverage-v0.37/2026-12-29-composite-calls/README.md)
resolves 86,672 previously unsupported static checks on 32,561 distinct SQL
texts with supplied tables and routine registries. In `f(m)`, a column
named `m` takes priority over the table alias. In `f(m.*)`, the argument
is the whole row. These checks include 360 SQL and PL/pgSQL body contexts.

The [composite argument tests](docs/corpus/typed-coverage-v0.37/2026-12-29-composite-lookup/README.md)
resolve 22,441 previously unsupported checks, including 3,258 routine
body checks. When `m` names a table with no exposed `to_json` column,
an application function accepting that table's row type can outrank
the polymorphic `pg_catalog.to_json`. SQLean now checks the table
identity, selected declaration and enclosing expression together.

The [whole-row lookup tests](docs/corpus/typed-coverage-v0.37/2026-12-29-row-lookup/README.md)
resolve 43,589 previously unsupported static checks, including 21,686
in SQL, PL/pgSQL and `DO` bodies. For example, `m.to_json` reads a
column named `to_json` if one is visible. Otherwise the checker can
resolve it as a call to `to_json(m)` using the supplied catalog.

The [nested call tests](docs/corpus/typed-coverage-v0.37/2026-12-29-expression-lookup/README.md)
resolve 203,072 previously unsupported cases across two routine search
paths. These include 202,630 generated query cases and 442 focused
examples, with 207 decisions in SQL, PL/pgSQL and `DO` bodies. The
checker now uses inner results to select outer overloads and checks
table columns, predicates and sort labels in the same query.

The [implicit cast and multiple call tests](docs/corpus/typed-coverage-v0.37/2026-12-29-implicit-lookup/README.md)
and a full replay of the generated cast inputs resolve 69,318 previously
unsupported cases across two search paths, including 210 SQL, PL/pgSQL
and `DO` body decisions. The parser now
checks the selected signature before converting a string literal and
uses the result of each call to check enclosing expressions.

The [variadic lookup replay](docs/corpus/typed-coverage-v0.37/2026-12-29-variadic-lookup/README.md)
resolves 158 previously unsupported cases with competing array and JSON
functions, including 91 SQL, PL/pgSQL and `DO` bodies. A separate test
of 175 function names caught 47 incorrect return types and 18 false
rejections across two search paths. With bare `NULL`, 7,138 generated
queries now match the PostgreSQL binding or ambiguity on each path.

The [search path replay](docs/corpus/typed-coverage-v0.37/2026-12-29-visible-overloads/README.md)
resolves 716 previously unsupported cases with competing scalar routines,
including 294 SQL, PL/pgSQL and `DO` bodies. A separate test of 989
built-in signatures caught 17 incorrect return types when application
routines came first on the search path. All 3,888 cases in that test now
match PostgreSQL 16.15.

The [catalog call replay](docs/corpus/typed-coverage-v0.37/2026-12-28-catalog-coercions/README.md)
checks 84,354 generated programs, including 36,732 SQL and PL/pgSQL
definitions. It resolves 69,470 deferrals in the fresh database and
67,328 with the explicit empty table list. The parser matches
PostgreSQL on all 17,950 calls in the two untyped NULL samples.

The [scalar coercion replay](docs/corpus/typed-coverage-v0.37/2026-12-28-scalar-coercions/README.md)
compares 5,244 programs. It resolves 3,530 deferrals in a fresh
database and 2,943 with an explicit empty table list, including 616
PL/pgSQL body checks in each profile. It also corrects five malformed
literals that passed through COLLATE and were previously accepted.

The [fixed scalar replay](docs/corpus/typed-coverage-v0.37/2026-12-28-scalar-variadic/README.md)
covers 13,967 distinct programs. In each stock catalog profile, the parser
now decides 8,433 previously deferred statements and 3,260 PL/pgSQL
bodies. A separate [coercion screen](docs/corpus/typed-coverage-v0.37/2026-12-28-scalar-variadic/coercion-screen.json)
originally recorded 160 deferrals among 192 programs.

The [JSON key and array replay](docs/corpus/typed-coverage-v0.37/2026-12-28-json-variadic/README.md)
covers 5,544 distinct programs. The parser resolves 3,436 previous
deferrals in the fresh catalog and 3,434 with an explicit empty schema.
Each total includes 864 PL/pgSQL body checks. All 38 previously open
`jsonb_delete` cases now have decisions. A [separate screen](docs/corpus/typed-coverage-v0.37/2026-12-28-json-variadic/fixed-scalar-screen.json)
identified the 192 VARIADIC calls resolved in the fixed scalar replay.

The [array and JSON replay](docs/corpus/typed-coverage-v0.37/2026-12-28-array-json/README.md)
covers 2,824 distinct programs. In each of two stock catalog profiles,
the parser now decides 1,633 previously unsupported statements and 614
PL/pgSQL bodies.

The [array and scalar comparison](docs/corpus/typed-coverage-v0.37/2026-12-28-scalar-inputs/README.md)
checks 25,323 distinct programs against PostgreSQL 16.15. In each of two
catalog profiles the parser resolves 22,242 statement deferrals and 168
PL/pgSQL body deferrals. It also corrects 86 previous results for
floating-point inputs, calendar fields and timestamp limits.

The [numeric and temporal range replay](docs/corpus/typed-coverage-v0.37/2026-12-28-range-formats/README.md)
covers 30,441 distinct source texts in each of two catalog profiles.
The parser resolves 3,976 prior statement deferrals and 52 PL/pgSQL
body deferrals. PostgreSQL 16.15 accepts 984 and rejects 3,044 at the
corresponding stage. The [generated range sample](docs/corpus/typed-coverage-v0.37/2026-12-28-range-formats/range-formats.json)
now has decisions for all 28,363 inputs, including the 1,997 previously
unsupported spellings.

The [range and text-search replay](docs/corpus/typed-coverage-v0.37/2026-12-28-literal-inputs/README.md)
checks 6,564 distinct queries on PostgreSQL 16.15. In each of the fresh
and explicit empty catalogs, the parser resolves 6,236 prior deferrals.
PostgreSQL accepts 2,033 of them and rejects 4,203 with matching SQLSTATEs.

The [array and parameter replay](docs/corpus/typed-coverage-v0.37/2026-12-28-declared-arrays/README.md)
covers `ANY`, `ALL`, `SOME` and array constructors with parameters.
Of [4,274 generated queries](docs/corpus/typed-coverage-v0.37/2026-12-28-declared-arrays/quantified-parameters.json),
679 previously unsupported cases now have decisions in each stock
catalog. PostgreSQL accepts 208 of them and rejects 471. With
[369 declared type vectors](docs/corpus/typed-coverage-v0.37/2026-12-28-declared-arrays/declared-predicates.json),
the contract resolves 94 earlier deferrals and corrects eight false
rejections. The independent checker accepts 122 more valid cases.

Both catalog profiles decide all [11,026 outer statements](docs/corpus/typed-coverage-v0.37/2026-12-28-declared-arrays/literal-contexts.json)
and each separately reported body. The [78 caller-dependent occurrences](docs/corpus/typed-coverage-v0.37/2026-12-28-declared-arrays/open-statements.json)
still need invocation inputs. The [145 supplied contexts](docs/corpus/typed-coverage-v0.37/2026-12-28-declared-arrays/supplied-invocations.json)
retain their decisions and 116 separately validated registrations.
A [separate routine replay](docs/corpus/typed-coverage-v0.37/2026-12-28-declared-arrays/visible-invocation.json) checks 95
invocation contexts, including eight PL/pgSQL registrations with
additional visible routines. These samples overlap.

The [fixed catalog sample](docs/corpus/typed-coverage-v0.37/2026-12-27-stock-ddl/README.md)
retains decisions for 2,801 typed inputs and 27 separately reported
bodies in both profiles. The 169 utility and settings controls also
retain their earlier results.

The [isolation replay](docs/corpus/typed-coverage-v0.37/2026-12-27-isolation/README.md)
covers 2,339 statements from 124 PostgreSQL specifications. Both catalog
profiles decide all 1,401 distinct SQL texts and the 22 separately
reported body occurrences under their stated conditions. Commands are
checked independently of concurrent test schedules.

The [installation SQL replay](docs/corpus/typed-coverage-v0.37/2026-12-27-views/README.md)
records typed ASTs and static decisions for all 753 statements from five
PostgreSQL files in both catalog profiles. The separate
[extension replay](docs/corpus/typed-coverage-v0.37/2026-12-27-extension-routines/README.md)
now decides all 3,121 occurrences from 161 PostgreSQL 16.15 extension
scripts in both profiles. Each command starts independently. Earlier
commands in a script do not populate the catalog for later ones.
The [registration examples](docs/installed-privileges.md)
cover stock permissions, internal signatures, domains and rules. The
[stock text search contracts](docs/stock-text-search.md) decide all 201
Snowball statements when checked independently after initialization.

The [syntax replay](docs/corpus/typed-coverage-v0.37/2026-12-26-sequence-creation/README.md#typed-syntax-and-routine-bodies)
now produces typed trees for all 53 distinct accepted examples across
three probes. Five newly covered examples combine [ALTER TABLE
actions](docs/mixed-alter-settings.md) and six use [label-qualified
PL/pgSQL cursors](docs/labelled-cursors.md). Longer combinations and
other embedded bodies remain open.

The [PL/pgSQL destination replay](docs/corpus/typed-coverage-v0.37/2026-12-23-destinations/destinations/README.md)
now matches PostgreSQL execution on 68 functions, including all seven
failures in the previous nested-block test. Among these 68 functions,
20 previously had no typed tree and 13 had a rendering that failed on
PostgreSQL. A separate [body check](docs/plpgsql-scoped-destinations.md)
verifies the declarations and fields used by 92 functions in two catalogs.

With [an explicit empty table list](docs/corpus/typed-coverage-v0.37/2026-12-27-definitions-and-lookups/README.md),
the checker decides **all 37,385 upstream statements** accepted by
PostgreSQL 16.15. It reports 15,881 valid and 21,504 invalid under
the stated catalog and session assumptions. The 324 decisions in that replay
include 109 SELECTs, [cursor declarations](docs/cursor-declaration.md)
and [SQL and PL/pgSQL bodies](docs/body-lookup.md).

The [generated catalog replay](docs/corpus/typed-coverage-v0.37/2026-12-27-generated-catalog/README.md)
now decides all 6,204 nonempty accepted scripts and all 462 accepted
type names under the reported standalone assumptions. Supplying an
[open type catalog](docs/raw-type-requirements.md) preserves unresolved
lookups. The [raw and witness replay](docs/corpus/typed-coverage-v0.37/2026-12-27-raw-catalog/README.md)
also decides all 12,413 accepted distinct raw fixtures and 2,510 nonempty
accepted production witnesses with empty table and variable lists.

The [body replay](docs/corpus/typed-coverage-v0.37/2026-12-27-installed-bodies/README.md)
now gives a decision for each of 585 direct PL/pgSQL programs and 434
SQL declarations in both the default profile and the explicit empty
table profile. Some decisions depend on a specific installation, argument
or trigger. For example, the [installed body examples](docs/plpgsql-installed-bodies.md)
preserve a fresh database's registration error alongside the result after
adding a missing schema. These counts cover the pinned programs under
their stated conditions. Other programs and catalogs can remain unresolved.

The previous [catalog replay](docs/corpus/typed-coverage-v0.37/2026-12-27-catalog-and-privileges/README.md)
added 371 decisions covering [system relations](docs/system-sources.md),
[table functions](docs/table-source-lookup.md), [privileges and ownership](docs/privilege-lookup.md),
[event triggers](docs/event-registration.md), [routine attributes](docs/routine-attributes.md),
[cluster commands](docs/cluster-lookup.md) and [session settings](docs/session-lookup.md).

The [window and catalog replay](docs/corpus/typed-coverage-v0.37/2026-12-27-window-and-catalog/README.md)
added 288 decisions covering [window inputs and EXPLAIN](docs/window-sources.md),
[type operations](docs/type-transitions.md), [casts and transforms](docs/conversion-transitions.md),
[foreign servers](docs/foreign-server-lookup.md), [transactions](docs/transaction-lookup.md),
[handler registration](docs/handler-registration.md) and
[PL/pgSQL local types](docs/inline-types.md).

The [query and maintenance replay](docs/corpus/typed-coverage-v0.37/2026-12-27-query-and-maintenance/README.md)
added 193 decisions covering [scalar operands](docs/scalar-operands.md),
[catalog maintenance](docs/catalog-maintenance.md),
[schema moves and routine dependencies](docs/move-transitions.md),
[prepared table sources](docs/prepared-projection.md) and
[dynamic PL/pgSQL blocks](docs/inline-catalog.md).

The [utility replay](docs/corpus/typed-coverage-v0.37/2026-12-27-utility-checks/README.md)
added 471 decisions covering [procedure calls and routine removal](docs/procedure-transitions.md),
[replication](docs/replication-transitions.md), [object addresses](docs/address-transitions.md),
[operators and aggregates](docs/operator-transitions.md) and
[operator classes and families](docs/family-transitions.md).
Two of those decisions resolve calls inside SQL procedure bodies.

The [expression replay](docs/corpus/typed-coverage-v0.37/2026-12-27-expression-and-catalog-checks/README.md)
added 299 SELECT decisions involving
[routine arguments](docs/call-bindings.md), [casts and named types](docs/type-bindings.md)
or [collations](docs/collation-bindings.md). It also covered 113 statements involving
collation registration and [text search declarations and edits](docs/search-bindings.md).

The [catalog changes](docs/corpus/typed-coverage-v0.37/2026-12-27-catalog-transitions/README.md)
include [roles](docs/role-transitions.md), [ownership](docs/object-transitions.md),
[domain defaults](docs/domain-transitions.md), [foreign data wrappers](docs/wrapper-transitions.md)
and [query destinations](docs/materialization-transitions.md).

The checker decides all 3,514 [ordinary CREATE TABLE statements](docs/table-declaration-actions.md)
in that corpus. Other additions cover [polymorphic and variadic calls](docs/call-resolution.md),
[functions in FROM](docs/range-actions.md), [extension updates and configuration files](docs/package-file-actions.md)
and [external routine registration](docs/external-actions.md).

The reports describe the [function signatures](docs/call-actions.md)
and [cast targets](docs/cast-actions.md) needed for SELECT, the
[overloads and dependencies](docs/routine-drop-actions.md) needed to
remove routines, and the [type layouts for PL/pgSQL registration](docs/plpgsql-signature-actions.md).

The checker describes the required bindings for [named literal casts](docs/type-projection.md),
[text search](docs/search-projection.md), [role membership](docs/membership-actions.md),
[operators and aggregates](docs/callable-actions.md) and
[SQL routines with application types](docs/sql-signature-actions.md).
It also separates [PL/pgSQL registration](docs/plpgsql-creation-actions.md)
from the first invocation.

Other conditional results include [functions in FROM](docs/range-projection.md),
[extension expressions](docs/extension-projection.md), [scalar calls](docs/function-projection.md),
[enum changes](docs/enum-prerequisites.md),
[foreign server changes](docs/server-actions.md),
[foreign table creation](docs/foreign-table-creation.md),
[routine, large object and parameter grants](docs/extended-acl-actions.md),
[user mappings](docs/mapping-actions.md),
[catalog queries](docs/catalog-projection.md),
[composite type creation](docs/composite-creation.md),
[table lock requests](docs/lock-actions.md),
[owner grants and revocations](docs/direct-acl-actions.md),
[exclusion constraints](docs/create-table-copy-and-exclusion.md),
[sequence creation](docs/sequence-creation.md),
[session settings](docs/parameter-effects.md),
[named role assignments](docs/named-identity-effects.md),
[cursor operations](docs/cursor-scan-effects.md) and
[object removals](docs/object-removal-effects.md). For example, a
conditional DROP describes the required authority and dependency checks.
With a [closed type inventory](docs/closed-type-drop.md), the checker can
instead establish a missing-type error or a guarded skip.

The full PostgreSQL target is pinned to **16.15**, commit
`f0595c3d839debdb140903621c1b44a4f4d86256`. A separate
[grammar API](fixtures/postgresql_grammar/README.md) imports every upstream
context-free production and returns a concrete syntax tree with an independent
Lean derivation. Its UTF-8 lexer retains exact source spelling and byte offsets,
and its source renderer carries an exact reconstruction proof. This API is
available as `SQLean.PostgresGrammar.parse`, `sqlean --postgres-grammar`, and
`sqlean_pg_grammar` (including JSONL batch input). Use `parseMode` in Lean
or `--mode` on either CLI to select any of PostgreSQL's six raw parser entry
modes. For example, `sqlean_pg_grammar --mode type-name 'numeric(10,2)[]'`
certifies a `Typename` derivation over those source tokens. PL/pgSQL expressions
and assignments have their own fragment derivations. The report explicitly keeps
PostgreSQL's C semantic actions and static SQL validity unchecked. Full grammar
data does not expand the typed AST or certify every PostgreSQL statement.

The [PostgreSQL 16.15 definition replay](docs/postgresql-16-typed-coverage.md#sql-and-plpgsql-definitions) compares all 434 SQL declarations, 505 PL/pgSQL declarations and 82 anonymous PL/pgSQL blocks in the pinned sources. It checks creation or inline compilation separately from invocation. The full language and arbitrary catalog states remain open.

Use `sqlean --postgres-typed` to inspect a typed script. Each top-level statement has its UTF-8 byte span, structured AST, canonical SQL and a static result. For a named PL/pgSQL routine without a creation catalog, the script reports creation as unsupported and includes the body check separately. The direct `--assurance contract` command checks the body in that case. [Creation and invocation](docs/routine-body-contract.md) describes the required snapshots. Pass a schema with `--schema`. For a script whose catalog changes, supply a `statementContexts` array with one schema snapshot per statement. The report identifies whether it used per-statement snapshots or a shared snapshot. The five fragment modes expose typed type names, expressions and assignment paths. [Script and fragment API](docs/postgresql-16-typed-coverage.md#typed-scripts-and-fragments)

At the preceding checkpoint, the [v0.36 VALUES increment](docs/values-query-contract-v0.36.md) adds
VALUES query bodies and PostgreSQL 16 anonymous derived sources to independent
validity and renderer preservation. Fifty authored queries and fifty unchanged
source queries pass their finite gates; all fifty sources have complete
certificates with 65 ordered output columns. The sources' 54 internal VALUES
body descriptors are preregistered but not separately certified. The
[industrial replay](docs/corpus/values-queries-v0.36/README.md) remains at
257 of 276 accepted statements. All 56 local integration gates pass, along
with 1,385 Python tests and 89 offline fixture/provenance checks from a clean
export. Full PostgreSQL release obligations remain open.

The [v0.35 quantified-query increment](docs/quantified-subquery-contract-v0.35.md)
adds independent scalar and flat-row `ANY`/`SOME`/`ALL` validity and renderer
preservation. It includes fifty authored queries per class and eighteen
operator-direction controls. With v0.36 VALUES support, all seventeen previously
deferred inputs activate unchanged: the authentic population now has 101
queries, fifty scalar and 51 row. Ninety-seven receive complete certificates
with 110 ordered columns; all 101 receive rendering checks. This closes the
v0.35 authentic row-example shortage.

The [v0.34 row-IN increment](docs/row-in-subquery-contract-v0.34.md) adds
independent validity and renderer preservation for flat row-valued
`IN (SELECT …)` comparisons. It retains fifty authored and fifty unchanged
source examples, with twelve preregistered source certificates. It also repairs
the signed-literal and array-coercion collation counterexamples constructed by
the first six-reviewer [release preflight](docs/releases/review-closure-ladder.md).
That preflight is a failed historical candidate, not release approval.

The [v0.33 expression-subquery increment](docs/subquery-contract-v0.33.md)
adds independent validity for uncorrelated scalar subqueries, EXISTS and scalar
IN-subquery comparisons, including child output labels, types, collation and
complete-statement parameter preservation. Each class has fifty authored and
fifty unchanged source examples. A fixed, independently reviewed subset of
78 source queries has complete static certificates under its declared
environment; all 150 sources receive checked rendering. Scalar cardinality and
evaluation remain runtime obligations. Correlation remains a separate milestone.

The [v0.32 collation increment](docs/collation-contract-v0.32.md) adds explicit
`COLLATE` syntax and independent collation provenance through scalar expressions,
joins, derived tables, CTEs and set operations. Exact recursive output collation
agreement replaces the earlier uniform-default restriction. A caller-declared
catalog snapshot keeps object identity separate from locale behavior.
Fifty authored and fifty unchanged PostgreSQL queries have preregistered
static expectations; source contexts distinguish written declarations from an
observed isolated test catalog. SQLite COLLATE rendering retains an explicit
coverage boundary.

The [v0.31 recursive CTE increment](docs/recursive-cte-contract-v0.31.md) adds
independent anchor/step typing, exact result modifiers, scoped self-reference
rules and lexical parameter preservation. It includes fifty authored and fifty
unchanged source queries; 21 sources have preregistered complete static schemas.
That checkpoint required independent uniform-default evidence for collatable
recursion; v0.32 supplies explicit provenance. Forward dependencies and other
PostgreSQL contracts remain release obligations; static validity does not
establish termination.

The [v0.30 set-operation increment](docs/set-operations-contract-v0.30.md) adds
independent `UNION`, `INTERSECT` and `EXCEPT` validity, including `ALL`, contextual
NULL/string types, exact modifiers, nested operands and compound sorting.
Each factor has fifty authored and fifty unchanged source examples. A fixed
source subset has 62 complete certificates; all 150 sources receive checked
rendering. Static coercion evidence remains separate from successful literal
conversion, native analysis and query execution.

The [v0.29 ordinary CTE increment](docs/cte-contract-v0.29.md) adds independent
nonrecursive SELECT CTE validity: sequential lexical visibility, nested
shadowing, positional output aliases and exact column types. CTE definitions
contribute parameters once in written order, including unused definitions.
References retain a distinct namespace origin without fabricating catalog
tables. Fifty authored queries and thirteen unchanged sources receive complete
certificates; all fifty sources receive checked rendering. Native observations
keep PostgreSQL and SQLite scoping differences explicit. The remaining
PostgreSQL contracts still gate the alpha release.

The [v0.28 null-predicate increment](docs/null-predicates-contract-v0.28.md)
adds `IS [NOT] DISTINCT FROM`, postfix `ISNULL`/`NOTNULL`, and flat-row
null tests. Independent rules distinguish raw NULL shortcuts, exact scalar
equality, pairwise row equality and field-sensitive row null tests; every
admitted predicate returns nonnullable BOOL. Each of the two factors has
fifty authored and fifty unchanged source queries. The fixed authentic
population has 47 complete certificates with 59 ordered output positions;
other source queries receive rendering evidence with their dependencies stated.
SQLite scalar rendering has separate precedence and value expectations,
including documented string/numeric and CHAR-padding differences. The
[industrial replay](docs/corpus/null-predicates-v0.28/README.md) remains at
257 of 276 accepted statements.

The [v0.27 keyword-function increment](docs/keyword-functions-contract-v0.27.md)
admits PostgreSQL keyword names in ordinary function calls, including `LEFT`
and `RIGHT`, while retaining their restrictions as bare identifiers.
Two exact TEXT/INTEGER signatures preserve nullability and output labels.
Fifty authored queries and 49 unchanged source queries receive full
certificates; the catalog-dependent River example receives rendering
certificates. The [industrial replay](docs/corpus/keyword-functions-v0.27/README.md)
accepts 257 of 276 statements. A recorded source/native-binary discrepancy
for `RIGHT` at the minimum INTEGER count is excluded from portable value
expectations.

The [v0.26 named-argument increment](docs/named-arguments-contract-v0.26.md)
adds `=>` and `:=` function arguments while retaining their lexical order.
Independent binding rules check positional prefixes, exact names, unique
slots and declared defaults. `make_interval` has a complete seven-slot
declaration; unregistered named routines retain rendering-only assurance.
The factor includes fifty authored queries and fifty unchanged PostgreSQL/sqlc
queries. Seven source certificates include two parameterized queries whose
input declarations come from pinned generated sqlc interfaces.
The [industrial replay](docs/corpus/named-arguments-v0.26/README.md) accepts
256 of 276 statements; the three newly accepted River statements remain in
the broader DML assurance tier.

The [v0.25 context-value increment](docs/context-values-contract-v0.25.md)
adds seven SQL context forms, six session functions and PostgreSQL's exact
`NAME` type. Directional casts, NAME comparisons and arrays retain native
type identities; context values retain their distinct output labels and
session-dependent nullability. Fifty authored queries and 13 unchanged source
queries receive full certificates, while all 50 sources receive rendering
certificates. Native checks also exercise role changes, session authorization
and empty search paths. The [industrial replay](docs/corpus/context-values-v0.25/README.md)
accepts 253 of 276 statements.

The [v0.24 JSONB existence increment](docs/json-existence-contract-v0.24.md)
adds `?`, `?|` and `?&` with exact native signatures, outer-NULL propagation,
and the geometric-overload ambiguity of two unknown `?|` operands.
Fifty authored queries and 44 unchanged source queries receive full static
and rendering certificates; six catalog-dependent sources retain rendering
certificates. Anonymous placeholders are distinguished from question operators
by their syntactic role, preserving compact templates and numbered bindings.
The [industrial replay](docs/corpus/json-existence-v0.24/README.md) accepts
249 of 276 statements, including River's `JobGetCancelRequested`.

The [v0.23 schema-qualified name increment](docs/qualified-names-contract-v0.23.md)
adds separate schema, table and column components, exact relation identities,
and explicit unqualified visibility metadata. Relation lookup precedes column
lookup, aliases hide original paths, and row-lock targets retain PostgreSQL's
ordered selection rule. Fifty authored queries receive full static and
rendering certificates. Fifty unchanged PostgreSQL, sqlc and Hatchet queries
receive rendering certificates; their application catalogs are not invented.
Database-qualified paths, dynamic search-path resolution, `pg_temp` alias
resolution and composite whole-row typing remain explicit coverage gaps.
The [industrial replay](docs/corpus/qualified-names-v0.23/README.md) accepts
248 of 276 statements and records the remaining 28 syntax rejections.

The [v0.22 SUBSTRING increment](docs/substring-contract-v0.22.md)
adds all five SQL-standard keyword forms and six concrete TEXT/BYTEA
declarations, including regex extraction. The contract distinguishes
FOR-only's explicit INTEGER conversion from positional overload resolution,
preserves lexical parameter order in reversed FOR/FROM forms, and marks
regex results nullable even for non-NULL inputs. BIT/VARBIT declarations
remain separate type coverage work.
Fifty synthetic queries and 50 unchanged source queries receive full
certificates. Its [industrial replay](docs/corpus/substring-v0.22/README.md)
accepted 246 of 276 statements, including TPC-H Q22.

The [v0.21 interval qualifier increment](docs/interval-fields-contract-v0.21.md)
adds all 13 field/range forms, including `YEAR TO MONTH` and
`DAY TO SECOND(p)`, to literals, casts, array types and catalog declarations.
Fifty synthetic and 42 unchanged source queries receive full static and
rendering certificates. Eight further unchanged sources roundtrip and fail
interval input conversion with `22007` during PostgreSQL analysis.
Exact field masks and precision survive in output metadata. PostgreSQL
parameter declarations erase them until an explicit cast.
Rendering preserves the different interpretations of unknown strings, typed
TEXT and interval arrays. Precision above six remains an explicit coverage
gap because PostgreSQL warns and clamps it.
The [industrial replay](docs/corpus/interval-fields-v0.21/README.md) now accepts
245 of 276 statements, closing seven further TPC-H syntax failures.

The [v0.20 EXTRACT increment](docs/extract-contract-v0.20.md)
adds temporal field extraction with all six PostgreSQL declarations and exact
NUMERIC results. Fifty synthetic queries and 50 unchanged PostgreSQL source
queries receive full static and rendering certificates. Nullable results
account for infinite dates/timestamps. Explicit temporal literal casts are
checked at analysis. Field units still require evaluation. Decoded field strings retain their
contents through canonical rendering.
Native checks cover 112 value/type observations, 112 SQL NULL observations,
130 exact result descriptors and 18 expected errors. The updated
[industrial corpus replay](docs/corpus/extract-v0.20/README.md) accepts
238 of 276 statements, closing all three original EXTRACT syntax failures.

The [v0.19 array-predicate increment](docs/array-predicates-contract-v0.19.md)
adds array containment (`@>`, `<@`) and overlap (`&&`) with matching element
types and strict outer-NULL propagation. Separate inventories retain the three
generic operators and nineteen supported element-equality mappings. Each
factor has 50 synthetic queries with full static and rendering certificates,
plus 50 unchanged source queries. Eleven of the source queries also receive
full static certificates; 89 table-dependent queries retain rendering-only
assurance. Native checks cover 200 value/type observations, 218 descriptors,
and 18 expected errors.
JSON arrays remain Unsupported because they lack element equality; JSONB
arrays are covered. Ranges and geometric overloads remain separate work.

The [v0.18 array-concatenation increment](docs/array-concatenation-contract-v0.18.md)
adds array concatenation, append and prepend with exact common-element types
and separate NULL rules for their three native declarations. All 50 synthetic
queries and 50 unchanged source queries receive full static and rendering
certificates. Native checks cover 100 value/type observations, 100 SQL NULL
observations, 112 prepared result descriptors and 14 expected runtime errors.
Concatenation of incompatible array dimensions can still fail at runtime.

The [v0.17 JSONB containment increment](docs/json-containment-contract-v0.17.md)
adds `@>` and `<@` with exact JSONB signatures, unknown-input disambiguation
and strict NULL propagation. Fifty synthetic queries and 42 of the 50
unchanged source queries receive full static certificates; all 50 sources
receive rendering certificates. Native checks cover 100 value/type observations,
112 result descriptors, two operator declarations and eight expected errors.
Array containment is covered by v0.19; range and geometric containment remain
separate typed-contract work.

The [v0.16 JSON extraction increment](docs/json-extraction-contract-v0.16.md)
adds `->`, `->>`, `#>` and `#>>` with all twelve JSON/JSONB signatures.
Both the 50 synthetic queries and 50 unchanged source queries receive full
static and rendering certificates. Native checks cover 100 value/type
observations, 100 separate SQL NULL observations, 118 result descriptors,
12 operator declarations and ten expected errors. Missing values, JSON null,
SQL NULL and text extraction remain distinct. SQLite JSON translation is
explicitly outside this increment's rendering contract.

The [v0.15 pattern-matching increment](docs/pattern-matching-contract-v0.15.md)
adds independent ILIKE and regex (`~`, `~*`, `!~`, `!~*`) contracts, retaining
CHAR-subject overloads and nullable results. Each factor has 50 synthetic
certificates and 50 unchanged source examples. Native PostgreSQL checks cover
200 value/type observations, 216 descriptors, 12 expected errors and 12
operator declarations. SQLite explicitly excludes these PostgreSQL operations.
The PostgreSQL lexer also rejects unsupported maximal operator tokens such as
`||-`, preserving native token boundaries instead of silently splitting them.

The [v0.14 concatenation increment](docs/concatenation-contract-v0.14.md)
adds exact scalar `||` signatures for text conversion, JSONB and BYTEA.
It preserves operator selection, nullable metadata and dialect-specific
precedence. Fifty synthetic certificates and 50 unchanged sources accompany
100 PostgreSQL value/type observations, 110 descriptors, five native
overload checks, ten expected errors and 40 separate SQLite observations.
Array concatenation has a separate contract in v0.18.

The [v0.13 row-comparison increment](docs/row-comparisons-contract-v0.13.md)
adds all six comparison operators between explicit `ROW(...)` or implicit
tuple constructors. Independent derivations retain each field's selected
operator and lexical parameter order. Fifty synthetic certificates and 50
unchanged sources accompany 100 PostgreSQL value/type observations, 112
descriptors, 198 B-tree operator checks, 10 expected errors, and 66 separate
SQLite observations. The [row-milestone industrial audit](docs/corpus/row-comparisons-v0.13/README.md)
accepts 233 of the original 276 statements; all seven row-comparison failures
are now parsed. Standalone and nested record typing remain separate obligations.

The [v0.12 subscript increment](docs/array-subscripts-contract-v0.12.md)
adds array element extraction, slices with omitted bounds, and mixed
multidimensional groups. Independent derivations retain element modifiers and
check assignment conversions for each bound. Fifty synthetic certificates and
50 unchanged source examples accompany 100 native value/type observations,
270 exact descriptors and 10 expected execution errors. It also corrects
inferred cast, CASE and subscript labels, checked against 85 native examples.
SQLite explicitly rejects PostgreSQL array subscripts.

The [v0.11 quantified-comparison increment](docs/array-quantified-contract-v0.11.md)
adds the six scalar comparison operators with `ANY`, `SOME` and `ALL` arrays.
Independent derivations retain the selected scalar operator and conservatively
nullable Boolean result. Fifty synthetic certificates and 50 unchanged
source examples accompany 100 native value/type observations, 106 exact
descriptors, 10 expected execution errors and 192 native operator checks.
The source corpus contains authentic ANY/ALL examples; no SOME spelling was
found in that pinned population. Synthetic examples cover all three spellings.

The [v0.10 constructor increment](docs/array-constructors-contract-v0.10.md)
adds `ARRAY[...]`, nested bracket shorthand, common element-type inference and
contextual direct casts, including typed empty arrays. Independent judgments
and parameter-translation proofs cover the new syntax. Fifty synthetic
certificates and 50 unchanged source examples accompany 112 native value/type
observations, 120 exact result descriptors and 14 expected runtime errors.
SQLite explicitly rejects these constructors. Array subqueries remain a
separate increment; indexing and slicing are covered by v0.12.

The [v0.9 array-type increment](docs/array-types-contract-v0.9.md)
adds built-in array types, repeated unsized suffixes, casts, catalog columns and
typed parameters. Exact element types remain distinct while declared dimension
counts normalize. It also corrects parameter modifier inference: PostgreSQL
ignores modifiers on prepared parameter declarations, while explicit casts
preserve them. Fifty synthetic certificates and 50 unchanged source examples
are checked, with 126 native value/type observations and 126 exact prepared
result descriptors.

The [v0.8 derived-source increment](docs/derived-contract-v0.8.md)
adds recursively nested non-LATERAL SELECT sources and positional column
renaming. Independent derivations retain exact output types, modifiers,
nullability and duplicate labels, and check parameter notation once over the
complete query. It includes 50 synthetic full-query certificates and 50
unchanged source rendering examples. Uncorrelated expression subqueries are
covered by v0.33; correlation and outer locking of derived sources remain
separate obligations.

The [v0.7 merged-join increment](docs/merged-joins-contract-v0.7.md) adds
USING and NATURAL joins with independent rules for merged columns, qualified
original columns, common types and modifiers, output order and nullability.
Each factor has 50 synthetic complete-query certificates and 50 unchanged
source rendering examples. SQLite has separate native expectations because
its wildcard order and RIGHT/FULL merged-key values can differ from PostgreSQL.

The [v0.6 join increment](docs/joins-contract-v0.6.md) promotes base-table
CROSS and INNER/LEFT/RIGHT/FULL JOIN ON queries to independent static validity.
Its rules derive exact scopes, unique relation aliases, Boolean ON predicates,
outer-join nullability, lock eligibility and parameter order. It includes 50
synthetic full-query certificates and 50 unchanged source rendering examples.

The [v0.5 locking increment](docs/locking-contract-v0.5.md) adds PostgreSQL row
locking, target aliases, wait policies and both LIMIT/OFFSET orders. Basic
SELECT certificates include lock-target validity; identity/PostgreSQL renderer
certificates retain the exact locking AST and parameter order. Joins and nested
queries retain their existing, separate assurance levels.

The [v0.4 scalar forms increment](docs/scalar-forms-contract-v0.4.md) adds
ordinary function calls, CASE, COALESCE, NULLIF, GREATEST and LEAST. Independent
static validity uses a closed inventory of 44 built-in names with explicit
overload rules. Each of the function and conditional factors has 50 synthetic
full-query certificates and 50 unchanged source rendering examples.

The [v0.3 scalar increment](docs/extended-types-contract-v0.3.md) adds concrete
numeric, temporal, UUID, JSON/JSONB, BYTEA and character types, preserving their
supported modifiers. It includes 50 synthetic full SELECT certificates, 50
unchanged source statements with rendering checks, and 100 separately bound
PostgreSQL source/rendered value-and-type observations.

The [v0.2 pagination contract](docs/pagination-contract-v0.2.md) adds expression-valued
LIMIT/OFFSET, including parameters, to this basic proof profile and the checked
renderers. It separates full-query validity from bounds-only evidence for
broader application queries, and leaves value-dependent execution obligations
explicit. Its 50 synthetic and 50 concrete source statements have separate
assurance scopes. The pagination suite passed 204 SQLite executions and 212
PostgreSQL PREPARE/EXECUTE cases, including expected runtime errors.

The [SELECT renderer contract](docs/SELECT_render_contract.md) also has an
initial implementation. It adds a separate checked serialization boundary for
the expanded SELECT AST, exact reconstruction certificates, and explicit
parameter transport. A second iteration proves general parameter-translation
and serialization laws, then adds a SQLite rendering profile alongside
PostgreSQL. Independent database semantic preservation remains an open
obligation; static validity and rendering assurance are separate APIs.

The [name/scope contract](docs/SELECT_scope_contract.md) adds an independent
fragment for source tables, aliases, CROSS JOIN, and nested correlated EXISTS.
Its resolver has kernel-checked soundness, completeness, uniqueness, and
failure/refutation theorems. It checks names only; the bridge to the production
checker is currently tested on finite cases, not proved generally. Its
PostgreSQL-oriented alias visibility rules are separate from SQLite rendering
and do not expand the public validity tier. Import
`SQLean.ScopeContract.Embedding` to use the fragment API.

Build and test from the repository root:

```sh
lake build
lake exe sqlean_tests
lake exe sqlean_scope_tests
python3 scripts/check_assurance_cli.py
python3 scripts/check_render_cli.py
python3 scripts/check_renderer_corpus.py
python3 scripts/check_lean_trust.py
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/generate_crud_examples.py --check
python3 scripts/check_crud_cli.py
python3 scripts/generate_relational_examples.py --check
python3 scripts/check_relational_cli.py
python3 scripts/generate_industrial_examples.py --check
python3 scripts/check_industrial_cli.py
python3 scripts/generate_postgresql_examples.py --check
python3 scripts/test_postgresql_results.py
python3 scripts/generate_advanced_examples.py --check
python3 scripts/generate_dialect_examples.py --check
python3 scripts/check_dialect_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/generate_pagination_examples.py --check
python3 scripts/extract_pagination_corpus.py --check
python3 scripts/check_pagination_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_extended_types_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_scalar_forms_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_locking_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_join_contract_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_merged_join_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_derived_contract_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_array_types_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_array_constructors_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_array_quantified_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_array_subscripts_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_row_comparisons_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_concatenation_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_pattern_matching_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_json_extraction_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_json_containment_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_interval_fields_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_substring_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_qualified_names_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_json_existence_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_context_values_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_named_arguments_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_keyword_functions_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_null_predicates_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_cte_contract_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/inventory_postgresql_grammar.py --check
python3 scripts/generate_postgresql_grammar.py --check
python3 scripts/check_postgresql_grammar_cli.py
```

[GitHub Actions CI](.github/workflows/ci.yml) runs on pushes, pull requests, and
manual dispatch. A Python job runs all offline regression tests and checks all
the generated corpora. A second job builds the library, CLI, and test executable
from scratch using `lean-toolchain`, runs the Lean and SQLite suites, then runs
both PostgreSQL corpora and the actual parameter-execution check against
PostgreSQL 16, including the rendering and dialect checks. Both jobs use Ubuntu
24.04 and Python 3.12. Before building Lean, the integration job generates the
27 libc UTF-8 locales in the [bootstrap profile](SQLean/InitialCatalog/Collations.lean)
and checks the initial PostgreSQL catalog in a temporary private cluster.
Even with `--no-locale`, `initdb` imports available system collations.
The database option and setting domain checks run in a separate Bash step
with `ulimit -Ss 8192` before starting PostgreSQL. This sets the 8 MiB soft
stack limit assumed by the `max_stack_depth` checks. PostgreSQL checks use
temporary private clusters and require no database secrets. New runs cancel
superseded runs for the same branch or pull request.

The renderer CI replay sends **1,237 SELECT queries from the compatibility
corpora** through `--render-assurance identity` and `postgres`, then checks
canonical rerendering and parameter maps. The inventory includes the original SELECTs, CRUD reads,
joins, grouping, derived tables, ordinary/recursive CTEs, set operations, and
the SELECT portions of the PostgreSQL and advanced corpora. Non-SELECT
statements remain in their existing mutation/DDL suites. Missing fixtures or
unexpected renderer rejections fail the replay.
The 200 dialect fixtures retain their separate checked-rendering suite.

The same replay checks **400 portable SELECTs** with the SQLite renderer and
executes source/rendered pairs on empty and seeded databases. It compares
column counts, duplicate-preserving rows, and ordered results where specified.
SQLite-generated expression labels differ in
[54 explicitly recorded cases](fixtures/renderer_label_expectations.json);
the remaining cases also require equal labels. These exceptions do not disable
row or column-count checks, and new label differences fail CI.
Separate native witnesses cover DISTINCT ON, richer aggregates and FILTER,
USING/NATURAL joins, set multiplicities, nested CTE scope, and correlated
subqueries. SQLite and PostgreSQL use their own expected results. These are
finite observations alongside Lean reconstruction proofs, not a universal
database-semantic equivalence claim.

An [external PostgreSQL corpus audit](docs/corpus/postgresql-2026-10-20/README.md)
covers 276 statements from River, Temporal, and six BenchBase workload
families. At the recorded baseline, 161 parsed and 115 were rejected. The report preserves every failure,
pinned upstream sources, extraction rules, and a prioritized syntax backlog.
Separate probes document accepted PostgreSQL special forms that SQLean
currently interprets incorrectly. These syntax observations do not extend
the validity or rendering assurance tiers.

The project-wide trust audit rejects proof placeholders, project-defined axioms,
native proof shortcuts, user-authored unsafe/partial declarations, and kernel-check bypasses.
It inventories every Lean source module, including private declarations, and
checks transitive axiom dependencies. The only allowed foundational axioms are
Lean's `propext`, `Classical.choice`, and `Quot.sound`; this is explicitly **not**
a claim that Lean uses no logical foundations. Negative probes test that the
audit actually rejects forbidden declarations. Lean-generated executable
recursion helpers are permitted only when attached to a safe kernel definition
or safe opaque declaration,
and their axiom dependencies are still audited. Offline tests
guard the specification's import boundary: it may depend on its normative
profile, immutable syntax/catalog definitions, and `Std`, but not on executable
validators. Rendering admissibility similarly cannot import the parser,
renderer, or static checker. The assurance, rendering, and dialect CLI suites
run in the integration job.

To run the PostgreSQL oracle, supply a directory containing `initdb`, `pg_ctl`,
and `psql` (for example, the output of `pg_config --bindir`):

```sh
python3 scripts/check_postgresql_cli.py --local-bin /usr/lib/postgresql/16/bin
```

The checker starts a temporary PostgreSQL cluster with Unix sockets only, tests
original and rendered statements on empty and seeded tables, and removes the
cluster afterward. RETURNING checks compare both result rows and table contents
after each mutation, with savepoint rollbacks between runs. PostgreSQL 16 was
used for this corpus. Alternatively, `--dsn` uses a fresh random schema inside a
rolled-back transaction on a supplied test database; `--psql` selects its client.

The PostgreSQL transport uses `COPY ... CSV FORCE_QUOTE *`: quoted fields are
text (including the literal NULL marker), and only an unquoted marker is SQL
NULL. Offline decoder regressions require neither PostgreSQL nor Lean. Result
arity, row ordering, and RETURNING state comparisons retain their existing
representation. These finite database checks are not a proof of execution
equivalence for arbitrary database states. Run `--local-bin` as a non-root user
(as required by `initdb`).

The Lean test executable checks syntax, expression precedence, schema and type errors, certificates, and SQL round trips. The Python checks use only the standard library. The generators check that example files match their deterministic source; the CRUD, relational, and industrial CLI checks independently compile each example and its rendered SQL using SQLite `EXPLAIN`, without executing mutations. The relational and industrial checks also compare SELECT results on empty and seeded SQLite databases. Recursive examples use finite data or explicit bounds, and the industrial checker caps SQLite execution work. The PostgreSQL checker performs 600 source/canonical result comparisons, 100 RETURNING mutation-state comparisons, and 36 independently specified result checks.

The compatibility corpora contain **50 examples per added query category**, 50 per CRUD category, and the original 100 SELECT examples. The 750 advanced examples are listed later in this README. The latest [dialect corpus](fixtures/dialects) adds 200 examples: 50 each for SQLite numbered parameters, SQLite compound queries, SQLite comma-style LIMIT, and PostgreSQL NUMERIC scales above precision. Its JSON metadata supplies independent expected rows, labels, and bound values.

| Category | Examples | New functionality |
| --- | --- | --- |
| DISTINCT ON | [50 examples](fixtures/postgresql/distinct_on.sql) | First row per key, expressions, aliases, ordinals, and grouping. |
| Aggregate FILTER | [50 examples](fixtures/postgresql/aggregate_filter.sql) | Conditional COUNT/SUM/AVG/MIN/MAX in projections, HAVING, and sorting. |
| Casts | [50 examples](fixtures/postgresql/casts.sql) | PostgreSQL `::` and standard CAST, with explicit scalar targets. |
| Predicates | [50 examples](fixtures/postgresql/predicates.sql) | LIKE/ILIKE, IN lists, BETWEEN, and their NOT forms. |
| NULLS ordering | [50 examples](fixtures/postgresql/null_ordering.sql) | FIRST/LAST with ascending/descending, outer joins, aggregates, and compounds. |
| RETURNING | [50 examples](fixtures/postgresql/returning.sql) | INSERT/UPDATE/DELETE result projections, wildcards, aliases, and scalar expressions. |
| Recursive CTEs | [50 examples](fixtures/industrial/recursive_ctes.sql) | Bounded sequences, employee hierarchies, graph reachability, and bills of materials. |
| Unions | [50 examples](fixtures/industrial/unions.sql) | UNION/UNION ALL, multiple arms, global ordering/pagination, unions inside CTEs and derived tables. |
| SELECT without FROM | [50 examples](fixtures/industrial/source_free.sql) | Constant projections, arithmetic, predicates, aggregate results, and constant seed relations. |
| Joins | [50 examples](fixtures/relational/joins.sql) | INNER, LEFT, RIGHT, FULL, CROSS, aliases, qualified columns, wildcards, null checks. |
| Grouping and aggregates | [50 examples](fixtures/relational/grouping.sql) | GROUP BY, HAVING, COUNT/SUM/AVG/MIN/MAX, DISTINCT aggregates, aliases and ordinals. |
| Derived-table subqueries | [50 examples](fixtures/relational/subqueries.sql) | SELECT in FROM or JOIN, nested queries, named outputs, aggregate results. |
| Nonrecursive CTEs | [50 examples](fixtures/relational/ctes.sql) | WITH, multiple bindings, column lists, nested WITH, references to earlier bindings. |
| Read / SELECT | [50 examples](fixtures/crud/select.sql) | `*`, `DISTINCT`, sorting, pagination, boolean literals and unary expressions. |
| Create / INSERT | [50 examples](fixtures/crud/insert.sql) | Implicit/explicit target columns, reordered columns, multiple rows, constant expressions. |
| Update / UPDATE | [50 examples](fixtures/crud/update.sql) | One or several assignments, column-based expressions, optional filters. |
| Delete / DELETE | [50 examples](fixtures/crud/delete.sql) | Optional filters, comparisons, boolean combinations. |
| Original SELECT MVP | [100 examples](fixtures/queries.sql) | Regression coverage for the original expression grammar and API. |

The original and compatibility corpus statements are parsed, certified against their schemas, rendered, and reparsed with equal ASTs using the corresponding APIs. The new dialect corpus instead checks exact rendering certificates and native database results; it does not claim stronger static-validity coverage. The original PostgreSQL SELECT corpus uses the uniform `parseRelQuery` interface, since normalized BETWEEN expressions can also fit the legacy grammar. The advanced corpus uses `Advanced.parse` and `Advanced.render` to keep its AST interface stable. Each line is a separate input; passing an entire corpus file to the single-statement CLI is an error. Regenerate fixtures with the corresponding `scripts/generate_*_examples.py` script.

Use the CLI with one SQL argument, a file containing one statement, or standard input:

```sh
lake exe sqlean 'SELECT * FROM users ORDER BY age DESC LIMIT 10 OFFSET 20'
lake exe sqlean --ast 'UPDATE users SET age = age + 1 WHERE id = 7'
lake exe sqlean --schema fixtures/crud/schema.json \
  "INSERT INTO users (id, age, name, city) VALUES (1, 30, 'Ada', 'London'), (2, 25, 'Grace', 'Paris')"
lake exe sqlean --schema fixtures/crud/schema.json 'DELETE FROM users WHERE age < 18'
lake exe sqlean --schema fixtures/relational/schema.json \
  'SELECT u.name, o.amount FROM users u LEFT JOIN orders o ON u.id = o.user_id'
lake exe sqlean --file statement.sql
printf '%s\n' 'SELECT id FROM users' | lake exe sqlean
```

The CLI prints canonical SQL; `--ast` selects AST output. `--schema` additionally validates the statement and reports selected/RETURNING output types (or the mutation category when no rows are returned). Syntax/validation failures exit with status 1; invalid CLI arguments exit with status 2. Parsing or certifying SQL does not execute it. DDL validation reports an in-memory catalog transition without changing a database.

Choose an assurance tier explicitly when a machine-readable report is needed.

- `--assurance contract` uses `sqlean-basic-select-v0.37` for queries and a statement-specific
  profile for other supported forms.
  `valid` carries an independent declarative derivation in the Lean API.
  `invalid` reports a violated profile condition, `unsupported` reports a
  missing rule or excluded feature, and `inconclusive` reports budget exhaustion.
- `--assurance checked` uses the existing expanded static checks. Success is
  named `checked`, with `checker-acceptance` evidence and coarse type families.
  A rejection is named `rejected`, not a refutation of the independent contract.
  This tier retains joins, grouping, subqueries, CTEs, set operations, dialect
  extensions, and mutation/DDL checking.
- `--assurance syntax` reports `parsed` without checking catalog bindings or
  types. It does not read a supplied schema or infer parameter types.

Assurance mode emits exactly one JSON report, without canonical SQL. The
`assurance` field identifies the requested tier; `evidence` is `none` on every
failure. Successful SELECT reports include ordered `outputColumns` with names,
types, and nullability. A contract report also includes ordered
`outputCollations`, containing exact declared identity labels or `null`.
A contract report uses `typePrecision: "exact"`; the
expanded tier uses `"family"`. The JSON is a report, not a serialized Lean proof.
Contract certificates are indexed by the exact profile, catalog, parameter
environment, and advanced query AST, and expose a catalog-preservation theorem.
There is no automatic fallback from a failed contract check to weaker evidence.

```sh
lake exe sqlean --assurance contract --schema fixtures/crud/schema.json \
  'SELECT name, id FROM users WHERE age >= 18 ORDER BY id'
lake exe sqlean --assurance contract --param-types 'int?' \
  'SELECT $1 AS value WHERE $1 IS NOT NULL'
lake exe sqlean --assurance checked --schema fixtures/advanced/schema.json \
  'SELECT COUNT(*) AS total FROM users'
lake exe sqlean --assurance syntax 'SELECT unknown FROM absent'
```

Exit status is 0 for `valid`/`checked`/`parsed`, 1 for
`invalid`/`rejected` or a parse error, 2 for invalid CLI options, 3 for
`unsupported`, and 4 for `inconclusive`. Parse errors remain separate from
AST-validity outcomes and are printed on stderr. `--max-depth N` changes the
SELECT checking budget (default 1,024); zero is inconclusive, not invalid SQL.
The declarative tier also accepts a custom budget for mutation and DDL checks. Assurance mode cannot be combined with `--ast` or `--postgres`.

The current independent profile has the following explicit boundary:

- Source-free SELECT, base tables or nested non-LATERAL derived sources
  with CROSS/INNER/LEFT/RIGHT/FULL JOIN,
  using ON, USING or NATURAL matching,
  optional table aliases, nonempty projection,
  expression aliases, `*` and qualified wildcards, WHERE, ordinary DISTINCT,
  ORDER BY, and expression-valued LIMIT/OFFSET. Top-level duplicate labels
  retain their positions; sorting by an ambiguous label is invalid. Table
  aliases hide the original name. Projection aliases are unavailable to WHERE
  and sibling projection expressions.
- Each JOIN ON sees its two child scopes before that join's NULL extension.
  Outer joins make the appropriate result columns conservatively nullable.
  Relation aliases must be unique. USING keys appear first in their listed
  order, followed by left and right nonkeys; NATURAL keys follow left-output
  order. Qualified wildcards retain each relation's original columns and types.
  Missing or ambiguous keys are invalid, and merged keys use explicit
  equality/common-type rules with conservative nullability.
  SELECT parameter occurrences precede FROM/ON, WHERE, ORDER BY and pagination.
- Derived sources expose only their certified output under the declared alias.
  Column-alias lists rename a positional prefix; remaining labels are retained.
  Duplicate labels remain legal but ambiguous when referenced by name.
  A derived child cannot see a parent or sibling source. Parameter identities
  continue across query boundaries. Explicit outer row locks targeting derived
  sources remain unsupported; locking a nonnullable base sibling is covered.
- Concrete SMALLINT, INTEGER, BIGINT, NUMERIC, REAL, DOUBLE PRECISION, TEXT,
  VARCHAR, CHAR, BOOLEAN, temporal types, UUID, JSON/JSONB and BYTEA, including
  supported modifiers. Integer magnitudes choose INTEGER, BIGINT or NUMERIC;
  decimal/exponent literals have exact NUMERIC type. All supplied metadata
  must be supported, including unused declarations.
- Arrays of the concrete built-in types support unsized `[]` suffixes,
  casts, projections, typed bindings, NULL tests and covered comparison or
  conditional signatures. Element modifiers are preserved for columns and
  casts. A parameter expression has the unmodified OID type, for scalar and
  array declarations alike. Array NULL elements do not make the outer value
  nullable. SQLite rejects array types.
- `ARRAY[...]` constructors infer a common element type and preserve lexical
  parameter order through nested brackets. A direct array cast supplies
  element coercions and permits empty constructors. This context reaches raw
  nested constructors only. Constructors produce nonnullable arrays even when
  elements are NULL; incompatible runtime dimensions remain execution errors.
- `=`, `<>`, `<`, `<=`, `>` and `>=` with `ANY`/`SOME`/`ALL` arrays resolve a
  scalar operator against the array element type. Unknown string/NULL inputs
  can receive contextual array types. Result nullability is conservative
  because array types do not track member nullability or cardinality.
- Explicit PostgreSQL scalar tables govern arithmetic, casts, comparisons,
  LIKE, IN and BETWEEN. JSON lacks comparison operators while JSONB admits
  them. The closed function inventory and CASE/COALESCE/NULLIF/
  GREATEST/LEAST rules are documented in the v0.4 increment.
- An [ordinary cast of an unknown string](SQLean/SelectContract/LiteralInput.lean)
  must satisfy the [modeled input rules](docs/extended-types-contract-v0.3.md#current-profile-and-unknown-string-input)
  during analysis. For example, `'x'::int`
  fails with `postgresql.22P02`, including inside a discarded EXISTS projection.
  The explicit TEXT value in `'x'::text::int` defers conversion to evaluation.
  Unrepresented spellings return `unsupported` with code `literal_input`.
  [Set operations](docs/set-operations-contract-v0.30.md) apply the same
  check after choosing each column's common type. Other implicit coercions
  and runtime values still have separate obligations.
- A bare NULL has unknown type until context supplies one. A matching concrete
  operand can supply that context; NULL cannot reconcile two incompatible types.
  All-NULL comparisons use TEXT, and a projected unconstrained NULL becomes
  nullable TEXT. NULL Boolean operands are contextual BOOLEAN. Unknown arithmetic
  and unary signs without a concrete numeric type are rejected. Null tests return
  non-null BOOLEAN. Other expressions conservatively propagate nullable inputs;
  WHERE does not refine output nullability.
- Numbered parameters denote positive declared identities and may repeat.
  Anonymous parameters must occur as 1,2,... in source order; mixing styles is
  invalid even for manually constructed ASTs. Contract parameter declarations
  retain concrete `Advanced.DataType` values, rather than `SqlType` families.
- Ordinary sorting permits input expressions, unique bare output names, and
  one-based output positions. Output names take precedence over input names;
  repeated labels are also admitted when their projection expressions are
  syntactically identical, selecting the first target. Other possible
  transformed-expression equivalences remain Unsupported.
  Aliases are not substituted inside larger expressions. DISTINCT sorting is
  currently certified only by output names or positions. Other DISTINCT sort
  expressions return Unsupported pending a projected-expression identity rule.
  PostgreSQL's raw integer constants, including folded unary-minus chains,
  denote positions. Bare noninteger constants are rejected; unary plus and
  explicit casts remain ordinary expressions. The INT4 token boundary is
  retained even when a standalone numeric literal has a wider SQL type.
- Pagination expressions are typed in an empty local scope: input columns and
  output aliases are unavailable. Supported numeric types use explicit
  assignment conversion to PostgreSQL's `int8` row-count target; an untyped NULL
  acquires that context. Negative results, overflow, division by zero and failed
  casts remain execution obligations. Both LIMIT/OFFSET orders retain parameter
  occurrence order.
  The separate `checkPaginationBounds` API certifies only the outer bounds of
  a query and cannot establish full-query validity or parameter notation.

Set operations merge corresponding output positions with independent common-type
and coercion rules. Only UNION ALL bypasses grouping equality. Unknown literal
outputs remain contextual until a branch-local sort/DISTINCT or a complete
CTE/derived/set-query boundary resolves them. Compound ORDER BY permits only
unambiguous result labels and ordinals; direct set/operand locks are invalid.

Recursive SELECT CTEs require a self-reference-free anchor, one permitted
recursive reference and exact agreement between anchor and complete UNION
result types, modifiers and stored collation identities. Recursive bindings conservatively expose nullable
columns. Definitions without actual recursion retain ordinary type resolution.
Collation derivations retain native coercions and query-boundary behavior.
Forward dependencies remain Unsupported.

Uncorrelated scalar subqueries, EXISTS and scalar IN-subqueries reuse the complete
child-query judgment under the visible CTE environment. Child row scopes do not
inherit parent columns. Scalar output is nullable; IN uses the child's finalized
single-column type. Flat row-valued IN checks positive and matching arity and
an equality overload for each output position, merging collations per field.
Scalar and flat-row ANY/SOME/ALL queries retain exact child output types,
requested comparison operators and per-field comparison collations.
VALUES query bodies resolve each column across all rows, retaining default
column labels, post-coercion modifiers, collation and conservative nullability.
Their complete query context supports CTEs, set operands, sorting and pagination.
Anonymous derived sources expose unqualified columns without inventing a visible
qualifier. Outer locking of a derived source remains Unsupported, including base-table
children.
Independent rules for grouping/aggregates, correlation and LATERAL remain future
milestones.
The independent PostgreSQL DISTINCT ON rule accepts keys and sort items that denote
unique projected labels or in-range ordinals. Keys need known sortable types and
determinate collations. An initial ORDER BY may permute or omit keys until the
first tie-breaker, which requires all keys to have appeared. The expanded checker
also covers expression keys and grouped queries. The contract draft remains the
target for the general SELECT family; the first implementation does not claim
complete coverage or completeness of its checker.

The implementation separates [normative profile tables](SQLean/SelectContract/Profile.lean),
[inductive validity judgments](SQLean/SelectContract/Spec.lean), and a
[proof-producing checker](SQLean/SelectContract/Checker.lean).
`SelectContract.checkQuery_sound` connects success to `SelectContract.SelectValid`;
the latter does not call an executable validator or inference procedure.
[Assurance APIs](SQLean/Assurance.lean) wrap the four contract outcomes and expose
the expanded check as a separate tier. For example:

```lean
import SQLean.Assurance
open SQLean

def contractQuery : Advanced.Query := {
  body := .select { items := [.expression (.literal (.int 1)) (some "one")] } }

#eval (SelectContract.checkQuery .basicV32 [] [] contractQuery).map
  (fun certificate => certificate.output)

example (certificate : SelectContract.Certificate profile catalog params query) :
    SelectContract.SelectValid profile catalog params query certificate.output :=
  certificate.valid

example (certificate : SelectContract.Certificate profile catalog params query) :
    certificate.outputCatalog = catalog := certificate.catalog_unchanged
```

The earlier declarative certificates retain their original profiles. They are
not automatically certificates for this new contract. None of these tiers
establishes parser/renderer correctness, runtime cast or arithmetic safety,
subquery cardinality, recursive termination, authorization, or transaction
execution. Database comparisons remain finite test evidence.

Checked SELECT rendering uses the uniform `Advanced.Query` AST. It requires no
schema: `SELECT missing FROM absent` can serialize faithfully while failing a
separate validity check. Existing `render`, `renderPostgres`, and legacy APIs
retain their signatures and syntax coverage; arbitrary ASTs passed to those
unchecked APIs do not receive a rendering certificate.

```sh
lake exe sqlean --render-assurance identity 'SELECT missing FROM absent'
lake exe sqlean --render-assurance postgres \
  'WITH c(x) AS (SELECT ?) SELECT ?, (SELECT ?), x FROM c'
lake exe sqlean --render-assurance sqlite \
  'SELECT ?2 AS second, ?1 AS first UNION ALL SELECT ?1, ?2 LIMIT 0, 2'
python3 scripts/check_render_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_dialect_cli.py --local-bin /usr/lib/postgresql/16/bin
```

`--render-assurance identity` selects `sqlean-select-render-v0.1`, preserving
numbered markers and anonymous `?` markers. This identity profile is a SQLean
parameter dialect, not a claim that PostgreSQL accepts `?` directly.
`--render-assurance postgres` selects `postgresql-16-select-render-v0.1` and
translates anonymous ordinal `i` to `$i`. These two profiles fix UTF-8 client/server
encoding, `standard_conforming_strings=on`, a 63-byte identifier limit, and the
same catalog/search path/namespace interpretation. These are required target
assumptions, not settings the renderer silently changes. See PostgreSQL 16's
[lexical rules](https://www.postgresql.org/docs/16/sql-syntax-lexical.html).

`--render-assurance sqlite` selects `sqlite-3.39-select-render-v0.1`.
It emits explicit `?NNN` markers, preserving slot indices and repeated references.
SQLite `$name` markers are named bindings allocated in encounter order, so this
profile rejects them rather than treating `$2` as slot 2. Bare `?` input uses
global occurrence order; mixing bare and numbered markers is excluded.
The profile assumes SQLite 3.39 or later, UTF-8 input, a variable limit of at
least 32766, and unchanged database/namespace/collation settings. It retains
the common 63-byte identifier restriction as a conservative profile boundary.
See SQLite's [parameter rules](https://www.sqlite.org/lang_expr.html#parameters)
and [SELECT syntax](https://www.sqlite.org/lang_select.html).

`Advanced.parseSQLiteQuery` and `Advanced.parseSQLite` select SQLite's
left-associative, equal-precedence set operations and recognize `LIMIT offset,
count`. They also associate comma joins and explicit JOINs from left to right,
preserve unquoted identifier spelling, and use non-nesting block comments.
Default parsing retains PostgreSQL's INTERSECT/JOIN precedence, unquoted-name
folding, and nested block comments.
The SQLite-oriented parser shares other expression syntax with the expanded
parser: for example, it accepts `::` input and renders standard CAST. It is a
conversion interface, not an exact recognizer of native SQLite source syntax.
`Advanced.renderSQLite` is the total unchecked query printer; use
`RenderContract.check .sqliteV01` to obtain a certificate.

Successful JSON reports have `status: "rendered"`, `assurance:
"checked-roundtrip"`, SQL, a binding map, the profile/mode, and named theorem
obligations. `semanticPreservation` is explicitly false: full SQL semantics have
not been established. Each map entry identifies the original parameter style
and index and its target slot. Repeated numbered references share one entry;
anonymous references must occur exactly as 1..N across CTEs, DISTINCT ON,
projection, sources/joins, predicates, grouping, ordering, LIMIT, and OFFSET. Mixed styles
return `unsupported`. PostgreSQL mode limits slots to 1..65535, matching the
[PostgreSQL 16 parameter limit](https://www.postgresql.org/docs/16/limits.html);
SQLite mode limits them to 1..32766. Supply parameter
values and concrete declared types separately, using the same returned map.
`translateParameters_idempotent` proves, for every finite advanced query, that
applying this parameter-only AST translation a second time makes no further change.

The [independent admissibility specification](SQLean/RenderContract/Admissibility.lean)
checks every represented field before rendering. It rejects empty/NUL/overlong
identifiers, NUL text, malformed decimal tokens, contradictory DISTINCT flags,
a recursion marker with no CTE, empty projections/IN/USING lists, invalid join
condition combinations, and FILTER on a nonaggregate. Decimal and exponent
spelling is retained without floating-point conversion. Identifiers remain
quoted exact names; text retains quotes, backslashes, newlines, and Unicode.
The supported cast modifier subset is `VARCHAR(1..10485760)`,
`NUMERIC(1..1000)`, and `NUMERIC(p,s)` with `1 <= p <= 1000` and
`0 <= s <= 1000`. This includes scales above precision supported by
[PostgreSQL 16](https://www.postgresql.org/docs/16/datatype-numeric.html).
Negative scales remain outside the natural-number modifier AST. A singleton
IN-list whose only element is a scalar
subquery is also `unsupported`: its serialization is ambiguous with the distinct
IN-subquery constructor. The renderer does not insert an artificial cast or
arithmetic expression to disambiguate it.

The separate [SQLite coverage rules](SQLean/RenderContract/SQLiteAdmissibility.lean)
exclude ILIKE, DISTINCT ON, LATERAL, relation-alias column lists, INTERSECT ALL,
EXCEPT ALL, and OFFSET without LIMIT. Compound queries must associate to the
left, with no operand-local WITH, ORDER BY, LIMIT, or OFFSET. Global clauses
remain available. These restrictions preserve the AST without inserting wrapper
SELECTs to emulate parentheses that SQLite does not accept.
SQLite's native typing, casts, NULL behavior, and identifier resolution still
apply: numeric type modifiers do not acquire PostgreSQL precision semantics,
division by zero can yield NULL, and visible columns named TRUE/FALSE can shadow
those literals. The execution tests record these differences explicitly.

The [checked boundary](SQLean/RenderContract/Checker.lean) returns either an
indexed `Certificate profile query` or a structured failure:
`invalid` means an inadmissible representation; `unsupported` means a stated
profile gap; `inconclusive` means the requested depth budget was exceeded;
`mismatch` means a renderer/parser reconstruction disagreement.
Failures publish no SQL. Exit codes are respectively 1, 3, 4, and 1; successful
rendering exits 0 and argument errors exit 2. `--max-depth` defaults to 1024 and
checks inspected AST depth before serialization/reparsing. Inspection itself is
total and is not an operating-system memory/time bound. Process failure or
external resource exhaustion must still be handled by the caller.

```lean
import SQLean.RenderContract
open SQLean

def renderedQuery : Advanced.Query := {
  body := .select {items := [.expression (.parameter (.anonymous 1)) (some "value")]} }

#eval (RenderContract.check .postgres16V01 renderedQuery).map
  (fun certificate => (certificate.sql, certificate.parameterMap))

example (certificate : RenderContract.Certificate profile query) :
    RenderContract.parseRendered profile certificate.sql =
      .ok (RenderContract.expectedQuery profile query) :=
  certificate.roundTrip

example (profile : RenderContract.Profile) (query : Advanced.Query) :
    RenderContract.renderSql profile (RenderContract.expectedQuery profile query) =
      RenderContract.renderSql profile query :=
  RenderContract.render_expected_stable profile query
```

The certificate proves exact full reparsing with Lean equality over **every AST
field**, canonical rerendered bytes, and the independently specified
admissibility conditions. Parameter-map completeness, injectivity on referenced
bindings, and transport of separately supplied values/types have separate
theorems. `identity_validity_preserved` transfers an existing independent
validity derivation, including its ordered output schema, to the reconstructed
identity-mode AST. This is not a schema theorem about PostgreSQL execution.
The mathematical renderer now uses total structural recursion over finite ASTs;
there is no fuel or replacement-SQL fallback.

The second proof iteration adds universal structural results in
[SerializationProofs](SQLean/RenderContract/SerializationProofs.lean),
[SQLiteSerializationProofs](SQLean/RenderContract/SQLiteSerializationProofs.lean),
and [ValidityPreservation](SQLean/RenderContract/ValidityPreservation.lean).
For every finite query AST, parameter translation leaves PostgreSQL and SQLite
rendered bytes unchanged; `render_expected_stable` supplies canonical stability
directly to certificates. `translateParameters_valid` preserves any existing
basic-SELECT validity derivation and its exact ordered output schema under the
same index-keyed parameter environment. `translated_validity_preserved` transfers
that derivation to the reconstructed target AST. These are AST theorems, not
claims that the two databases execute the query identically.

Full reconstruction remains certified per successful checked instance. A theorem that **every**
admissible query passes the round-trip boundary remains open, as do independent
target-grammar fidelity, name-resolution preservation under target semantics,
and the contract's complete behavioral equivalence (bags, ordering ties,
permitted LIMIT outcomes, errors, and divergence). Source-to-rendered semantics
also requires a separate parser theorem. Hand-built AST regressions and fixed
SQLite/PostgreSQL observations supply finite evidence, including hostile lexical data,
deep nesting, actual parameter execution, duplicates/NULLs, and modeled errors;
they do not close those universal obligations.
For reproducible trust evidence, run
`python3 scripts/check_lean_trust.py --evidence-json .lake/trust-audit.json`.
The manifest records the Git revision, dirty state, hashes of the exact
source/configuration inventory and compiled artifacts, and the Lean version.
CLI rendering JSON names its profile and renderer version; associate deployment
reports with this build manifest to identify the exact code. The manifest
attests the trust audit, not independent SQL semantics.

Schemas are supplied externally as JSON:

```json
{"tables":[{"name":"flags","columns":[{"name":"id","type":"int"},{"name":"enabled","type":"bool"},{"name":"label","type":"text"}]}]}
```

The original `parseSchemaJson` interface accepts JSON types `int`, `text`, `bool`, and `real`; columns may specify `"nullable": true` and otherwise default to non-null. Table/column names must be nonempty and unique in their scope, and tables must have columns. Schema names are exact; ordinary unquoted SQL identifiers normalize to lowercase. [The CRUD schema](fixtures/crud/schema.json) contains `users`, `inventory`, and `flags`; [the relational schema](fixtures/relational/schema.json) contains users, orders, departments, employees, and flags. These compatibility fixtures contain only required, non-null columns without defaults, so their INSERT statements must supply every column. `parseSchemaJson` returns the original `Schema` interface; `Advanced.parseCatalogJson` additionally preserves defaults and key metadata, as described with the advanced catalog API below. The CLI uses that catalog decoder and selects advanced validation when the schema needs its richer metadata.

For example, join orders before grouping customers and filter by their number of matching orders:

```sql
SELECT u.id, u.name, COUNT(o.id) AS order_count, SUM(o.amount) AS total
FROM users AS u
LEFT JOIN orders AS o ON u.id = o.user_id
GROUP BY u.id, u.name
HAVING COUNT(o.id) >= 1
ORDER BY total DESC;
```

A derived table names the result of a nested SELECT. Its alias is required:

```sql
SELECT totals.user_id, totals.total
FROM (
  SELECT user_id, SUM(amount) AS total
  FROM orders
  GROUP BY user_id
) AS totals
WHERE totals.total > 100;
```

WITH gives a query result a name usable by later bindings and the main SELECT:

```sql
WITH totals (customer_id, total) AS (
  SELECT user_id, SUM(amount) FROM orders GROUP BY user_id
), large_orders AS (
  SELECT customer_id, total FROM totals WHERE total > 100
)
SELECT u.name, large_orders.total
FROM users u
JOIN large_orders ON u.id = large_orders.customer_id;
```

In the original relational API, CTEs are checked sequentially: each can use earlier bindings and the outer schema. A binding shadows an outer relation with the same name; duplicate names in one WITH list are rejected. Derived tables and CTEs may nest. They expose the natural names of selected columns and explicit result aliases. Computed outputs at these boundaries require `AS name` (or a bare alias); a CTE's explicit column list can instead supply all output names. The column list must match the result arity. Duplicate output names are rejected at a derived-table/CTE boundary, so alias columns when a joined projection would otherwise repeat a name. This original API does not allow references to enclosing FROM aliases; the advanced API adds correlated subqueries and LATERAL sources.

Recursive CTEs support an anchor followed by one recursive step. For example, a bounded integer sequence works with an empty schema:

```sql
WITH RECURSIVE sequence(n) AS (
  SELECT 1
  UNION ALL
  SELECT n + 1 FROM sequence WHERE n < 10
)
SELECT n FROM sequence ORDER BY n;
```

The same pattern follows a hierarchy using a join in the step:

```sql
WITH RECURSIVE team(id, manager_id, name, depth) AS (
  SELECT id, manager_id, name, 0 FROM employees WHERE id = 1
  UNION ALL
  SELECT e.id, e.manager_id, e.name, t.depth + 1
  FROM employees e JOIN team t ON e.manager_id = t.id
  WHERE t.depth < 20
)
SELECT name, depth FROM team ORDER BY depth, name;
```

The supported recursive shape is `anchor UNION [ALL] step`. The anchor cannot refer to its own CTE. The recursive body cannot carry a top-level WITH, ORDER BY, LIMIT, or OFFSET; place final sorting and pagination on the outer SELECT. The step must reference the CTE exactly once directly in FROM or JOIN; it may use INNER/CROSS joins and filters. Recursive steps cannot contain aggregates, GROUP BY, HAVING, DISTINCT, nested sources/CTEs, or further unions. Anchor and step outputs must have identical type vectors, including nullability, and the CTE's output names come from its explicit column list or the anchor. Earlier CTEs are visible; forward and mutual recursion are rejected. Under WITH RECURSIVE, names of current and later bindings are reserved rather than resolved to equally named physical tables. Ordinary CTEs are also allowed in a WITH RECURSIVE list.

`UNION` removes duplicate rows, while `UNION ALL` preserves them when executed by a database. Any number of nonrecursive arms can be combined. The original relational validator requires equal arity and identical output types, including nullability. The advanced validator also computes supported common numeric/nullable types for set operations; it does not model every PostgreSQL coercion. Output names come from the first SELECT. A compound query's final ORDER BY accepts an unambiguous output name or a positive integer literal denoting a one-based output position; arbitrary expressions and source-qualified names are rejected. Final ORDER BY, LIMIT, and OFFSET apply to the whole compound. The original API requires an aliased derived table to sort or limit an individual input. Advanced set operations also accept parenthesized operands with their own sorting and pagination.

SELECT without FROM uses an empty column scope. Constants, expressions, filters, and supported aggregate expressions can be checked; unbound columns and wildcards are rejected. This supplies constant anchors and seed relations without requiring a physical table.

This portable recursive shape follows the shared anchor/step structure documented by [PostgreSQL](https://www.postgresql.org/docs/current/queries-with.html) and [SQLite](https://www.sqlite.org/lang_with.html). Static certification does not establish termination or detect data cycles. A recursive query can be well typed and run indefinitely; callers must choose appropriate predicates or a suitable deduplicating UNION for their data.

PostgreSQL's DISTINCT ON keeps the first row for each key. For deterministic choices, provide enough ORDER BY keys to break ties:

```sql
SELECT DISTINCT ON (user_id) user_id, id, amount
FROM orders
ORDER BY user_id, amount DESC, id;
```

DISTINCT ON keys are resolved like ORDER BY keys, including aliases and output positions. The initial ORDER BY keys must come from DISTINCT ON; all DISTINCT ON keys must have appeared before an unrelated sort key. Permutations, repeated keys, and shorter all-matching initial orders are accepted. Omitting ORDER BY is permitted but does not select a predictable representative. DISTINCT ON keys also obey expression typing and grouping rules; ordinary DISTINCT and DISTINCT ON cannot coexist in a hand-built AST. See PostgreSQL's [SELECT documentation](https://www.postgresql.org/docs/current/sql-select.html).

FILTER selects the input rows for one aggregate:

```sql
SELECT user_id,
       COUNT(*) FILTER (WHERE status = 'paid') AS paid_orders,
       SUM(amount) FILTER (WHERE status = 'paid') AS paid_total
FROM orders
GROUP BY user_id
ORDER BY paid_total DESC NULLS LAST, user_id;
```

FILTER attaches directly to COUNT(*) or COUNT/SUM/AVG/MIN/MAX, including DISTINCT arguments. Its predicate must be boolean and cannot contain aggregates. It does not change the aggregate's output type or make a nullable aggregate non-null. NULLS FIRST/LAST is stored independently of ASC/DESC and works on ordinary and compound query ordering. FILTER follows PostgreSQL's [aggregate-expression syntax](https://www.postgresql.org/docs/current/sql-expressions.html#SYNTAX-AGGREGATES).

In the original relational API, `expr::type` and `CAST(expr AS type)` accept INT/INTEGER, TEXT, BOOL/BOOLEAN, REAL, and DOUBLE PRECISION. `CastType` preserves REAL versus DOUBLE PRECISION so rendering preserves the requested precision; both belong to the static `SqlType.real` family. Supported conversions are identity, conversions to/from text, integer/real conversions, and integer/boolean conversions. Casts preserve nullability. Certification checks that a conversion is supported, not that textual values parse or numeric values fit at execution time. The advanced API adds BIGINT, VARCHAR, NUMERIC, and supported length/precision/scale modifiers through `Advanced.DataType`. Arrays and user-defined cast targets remain unsupported.

Both expression APIs and RETURNING projections accept LIKE/ILIKE, nonempty IN expression lists, BETWEEN bounds, and their NOT variants. LIKE/ILIKE require text operands and propagate nullability. IN remains a dedicated AST node and renders as IN, preserving PostgreSQL's common-type coercion across its operands. The original `RelExpr` normalizes BETWEEN into two inclusive comparisons joined by AND. `Advanced.Expr` keeps a dedicated BETWEEN node, preserving parameter identity and nested expressions during rendering. Advanced expressions also support IN subqueries. BETWEEN SYMMETRIC, explicit ESCAPE clauses, and volatile functions remain unsupported. PostgreSQL documents LIKE/ILIKE in [pattern matching](https://www.postgresql.org/docs/current/functions-matching.html).

Mutation RETURNING exposes the affected row through the same rich projection syntax:

```sql
UPDATE users SET age = age + 1 WHERE id = 7
RETURNING id, age, name ILIKE 'a%' AS starts_with_a;

DELETE FROM orders WHERE status = 'cancelled'
RETURNING orders.*, CAST(amount AS TEXT) AS amount_text;
```

The statement certificate validates the complete mutation before checking RETURNING. Projection names resolve against the target table and any joined mutation sources. Wildcards, qualified columns, aliases, and scalar expressions are supported. Aggregates are forbidden, and the projection must be nonempty. Bare mutations still return an empty output-type list; RETURNING statements report their projection types. The legacy mutation constructors retain their existing expression grammar. The advanced statement constructors add target aliases, ON CONFLICT, rich mutation expressions, and RETURNING subqueries. The independent mutation contract supports UPDATE FROM and DELETE USING. Stored-row effects and old/new row alias syntax are outside this PostgreSQL 16 profile. The library does not execute mutations or model trigger effects. See PostgreSQL's [RETURNING documentation](https://www.postgresql.org/docs/current/dml-returning.html).

The original relational and CRUD grammar remains available through the compatibility APIs. Its grammar is:

```ebnf
statement = (select | insert | update | delete) [";"] ;
select    = [WITH [RECURSIVE] cte {"," cte}]
            selectCore {UNION [ALL] selectCore}
            [ORDER BY orderItem {"," orderItem}]
            [LIMIT integer [OFFSET integer]] ;
selectCore = SELECT [DISTINCT [ON "(" exprList ")"]] selectItem {"," selectItem}
             [FROM source {join}]
             [WHERE expr] [GROUP BY exprList] [HAVING expr] ;
cte       = identifier ["(" identifier {"," identifier} ")"] AS "(" select ")" ;
source    = identifier [[AS] identifier] | "(" select ")" [AS] identifier ;
join      = [INNER] JOIN source ON expr
          | (LEFT | RIGHT | FULL) [OUTER] JOIN source ON expr
          | CROSS JOIN source ;
selectItem = "*" | identifier "." "*" | expr [[AS] identifier] ;
insert    = INSERT INTO identifier ["(" identifier {"," identifier} ")"]
            VALUES row {"," row} [returning] ;
row       = "(" exprList ")" ;
update    = UPDATE identifier SET assignment {"," assignment} [WHERE expr] [returning] ;
assignment = identifier "=" expr ;
delete    = DELETE FROM identifier [WHERE expr] [returning] ;
returning = RETURNING selectItem {"," selectItem} ;
orderItem = expr [ASC | DESC] [NULLS (FIRST | LAST)] ;
exprList  = expr {"," expr} ;
expr      = orExpr ;
orExpr    = andExpr {OR andExpr} ;
andExpr   = notExpr {AND notExpr} ;
notExpr   = {NOT} cmpExpr ;
cmpExpr   = addExpr [("=" | "<>" | "!=" | "<" | "<=" | ">" | ">=") addExpr
                    | IS [NOT] NULL | [NOT] (LIKE | ILIKE) addExpr
                    | [NOT] IN "(" exprList ")" | [NOT] BETWEEN addExpr AND addExpr] ;
addExpr   = mulExpr {("+" | "-") mulExpr} ;
mulExpr   = unaryExpr {("*" | "/") unaryExpr} ;
unaryExpr = {"+" | "-"} primary ;
primary   = atom {"::" castType} ;
atom      = identifier ["." identifier] | integer | string | TRUE | FALSE
          | "(" expr ")" | CAST "(" expr AS castType ")"
          | aggregate [FILTER "(" WHERE expr ")"] ;
aggregate = COUNT "(" "*" ")"
          | (COUNT | SUM | AVG | MIN | MAX) "(" [DISTINCT] expr ")" ;
castType  = INT | INTEGER | TEXT | BOOL | BOOLEAN | REAL | DOUBLE PRECISION ;
```

In this compatibility grammar, qualification, PostgreSQL scalar expressions, IS NULL, and aggregates extend SELECT; RETURNING supports the scalar subset. Legacy INSERT values and UPDATE/DELETE clauses retain their original unqualified expression grammar. Advanced mutations use `Advanced.Expr`, including NULL, decimals, parameters, and subqueries. Aggregates take one expression, except COUNT(*). COUNT(DISTINCT *) is rejected. Ordinary columns named `count`, `sum`, `avg`, `min`, or `max` remain usable without parentheses. Nested SELECTs cannot contain semicolons.

Postfix casts bind before unary signs, followed by multiplication/division, addition/subtraction, the predicate/comparison tier, NOT, AND, and OR. Binary chains associate left. This subset uses a single nonchainable tier for comparison operators, LIKE/ILIKE, IN, BETWEEN, and IS NULL; use parentheses for mixed forms such as `(name LIKE 'a%') = TRUE`. It does not implement PostgreSQL's complete operator precedence table. Comparison chains such as `a < b < c` are rejected. Integers are arbitrary-precision decimal numerals; a leading sign is a separate unary AST node. The original compatibility grammar takes unsigned integer LIMIT/OFFSET literals. The advanced grammar accepts expression bounds, including parameters and casts, with either LIMIT/OFFSET order or OFFSET alone. PostgreSQL `LIMIT ALL` produces an explicit NULL limit in the typed AST and renders as `LIMIT NULL`. SQLite comma-style LIMIT remains literal-only and requires LIMIT before OFFSET. See the [pagination contract](docs/pagination-contract-v0.2.md) for static and runtime obligations.

GROUP BY and ORDER BY accept expressions, whole-key result aliases, or one-based selected-column positions. Zero, negative, and out-of-range positions are rejected by validation. GROUP BY prefers an input column when its name conflicts with a result alias; ORDER BY prefers the output name. Output-name lookup includes natural bare-column names and explicit aliases; repeated names must denote identical expressions after column resolution. Aliases inside larger expressions and aliases in HAVING are not substituted. With DISTINCT, sort expressions must occur in the selected projection after alias/ordinal expansion. Wildcards expand in FROM/JOIN column order.

An aggregate query's SELECT, HAVING, and ORDER BY expressions must use grouping keys, constants, aggregates, or expressions built from them. GROUP BY expressions are compared structurally after resolving column names, so an unqualified column and its uniquely resolved qualified form agree. Functional dependencies, such as assuming another column is determined by a grouped primary key, are not inferred. Aggregates are forbidden in WHERE, ON, GROUP BY, and arguments to other aggregates. HAVING also creates an aggregate query when GROUP BY is absent.

The public typed AST covers all 125 outer PostgreSQL statement families to varying depths. The source-production and corpus reports track syntax acceptance and static contracts for each family. Open forms include recursive SEARCH/CYCLE, general window frames, SQL/JSON and XML expressions, and database-qualified query relations. Table DDL includes checked foreign keys, CHECK constraints, identity and generated attributes, inheritance and partitions in the registered catalog profiles. Indexes, sequences, privileges, schemas and views have their own static contracts. The typed CLI accepts one statement with an optional trailing semicolon. [Typed coverage and remaining work](docs/postgresql-16-typed-coverage.md) · [Frozen corpus replay](docs/corpus/typed-coverage-v0.37/README.md)

Keywords are case-insensitive. Unquoted identifiers begin with ASCII letters or `_`, followed by ASCII letters, digits, or `_`; the advanced lexer also permits `$` after the first character. Double-quoted identifiers preserve spelling and allow reserved words. The original reserved-word policies are in `Parser.crudReservedWords` and `Parser.relationalReservedWords`; advanced syntax has its own reserved-word set. Escape quotes by doubling them: `'O''Brien'` and `"a""b"`. Empty quoted identifiers are rejected. Strings and quoted identifiers support Unicode. Both lexers accept `--` line comments and `/* ... */` comments; the advanced lexer additionally supports nested block comments. Parse errors carry a zero-based character offset and one-based line/column positions.

Import `SQLean` to use the library:

```lean
import SQLean
open SQLean

def users : Schema := [
  { name := "users", columns := [⟨"id", .int⟩, ⟨"age", .int⟩] }
]

#eval (parseStatement "SELECT * FROM users ORDER BY age DESC LIMIT 10").map toSql
#eval (parseAndValidateStatement users "UPDATE users SET age = age + 1 WHERE id = 7").map
  (fun checked => checked.certificate.outputTypes)  -- Except.ok []
#eval (parseAndValidateStatement users
  "SELECT age, COUNT(*) AS n FROM users GROUP BY age ORDER BY n DESC").map
  (fun checked => checked.certificate.outputTypes)  -- Except.ok [SqlType.int, SqlType.int]
#eval (parseAndValidateStatement users
  "UPDATE users SET age = age + 1 WHERE id = 7 RETURNING id, age::TEXT").map
  (fun checked => checked.certificate.outputTypes)  -- Except.ok [SqlType.int, SqlType.text]
#eval (parseAndValidateRelQuery users
  "SELECT COUNT(*) FILTER (WHERE age >= 18) AS adults FROM users").map
  (fun checked => checked.certificate.outputTypes)  -- Except.ok [SqlType.int]

-- Request the relational AST even for a simple SELECT.
#eval (parseRelQuery "SELECT id FROM users").map toSql
#eval do
  let query ← (parseRelQuery "SELECT AVG(age) AS mean_age FROM users").mapError toString
  (checkRelQuery users query).mapError toString  -- Except.ok [SqlType.nullable SqlType.real]

-- A uniform relational AST and its certificate, including recursive CTEs.
#eval (parseAndValidateRelQuery []
  "WITH RECURSIVE s(n) AS (SELECT 1 UNION ALL SELECT n + 1 FROM s WHERE n < 5) SELECT n FROM s").map
  (fun checked => checked.certificate.outputTypes)  -- Except.ok [SqlType.int]

-- The original API still accepts the original, strict SELECT MVP grammar.
#eval (parseQuery "SELECT id FROM users").map toSql
#eval (parseAndValidate users "SELECT id FROM users WHERE age >= 18").map
  (fun checked => checked.certificate.outputTypes)  -- Except.ok [SqlType.int]
```

| Interface | Purpose |
| --- | --- |
| `Statement`, `Mutation`, `SelectQuery`, `InsertQuery`, `UpdateQuery`, `DeleteQuery` | Public CRUD and RETURNING syntax constructors. |
| `Projection`, `OrderBy`, `Assignment`, `Expr`, `BinOp`, `UnOp`, `Value` | Public syntax components. |
| `RelQuery`, `RelExpr`, `CastType`, `TableRef`, `Join`, `JoinKind`, `SelectItem`, `RelOrderBy`, `AggregateFn`, `CTE`, `UnionBranch` | Public syntax for relational SELECTs, PostgreSQL expressions, nested sources, and compounds. |
| `Schema`, `TableDef`, `ColumnDef`, `SqlType` | External table and column definitions. |
| `parseStatement` | `String → Except ParseError Statement`; consumes the complete input. |
| `parseRelQuery` | `String → Except ParseError RelQuery`; always returns the relational AST. |
| `ToSql` / `toSql` | SQL rendering with escaped identifiers/strings and explicit parentheses. |
| `certifyStatement schema statement` | `CertifiedStatement schema statement`, containing `outputTypes` and a validity proof. |
| `checkStatement schema statement` | Output types or a validation error; mutations without RETURNING have no output columns. |
| `parseAndValidateStatement schema source` | A parsed AST and its certificate packaged as `CheckedStatement schema`. |
| `parseAndValidateRelQuery schema source` | A uniform relational AST and its certificate packaged as `CheckedRelQuery schema`. |
| `certifyRelQuery schema query` | `CertifiedRelQuery schema query`, with output types, names, and proofs for the query and its nested sources. |
| `checkRelQuery schema query` | Relational result types or a validation error. |
| `Query`, `parseQuery` / `parse`, `certifyQuery`, `checkQuery`, `parseAndValidate` | The original SELECT API, retained for compatibility. |

The original `parseQuery` source parser retains its strict MVP grammar and reserved-name policy, including mandatory FROM. `parseStatement` tries the legacy SELECT grammar first, returning `.select` there and `.relational` for richer SELECT syntax, then falls back to `.extended` for the advanced syntax. RETURNING is reserved in the statement grammar; quote existing identifiers with that name. INSERT/UPDATE/DELETE constructors remain available, and `Statement.returning` wraps a `Mutation` and its output items. Use `parseRelQuery` or `parseAndValidateRelQuery` for the original consistent relational AST, or `Advanced.parse` for the uniform advanced AST. The low-level legacy token APIs retain their original grammar and expect lexer-produced tokens with exactly one final EOF. Shared original syntax types now live in `SyntaxBase.lean`, re-exported by `AST.lean`. The compatibility `certifyStatement schema statement` API checks `.extended` statements with an empty parameter environment and a catalog converted from the original schema. Use `parseAndValidateAdvanced` when parameters, defaults, key metadata, or resulting catalog transitions are needed.

The advanced corpus adds **750 examples, 50 per class**: [IN subqueries](fixtures/advanced/in_subqueries.sql), [EXISTS](fixtures/advanced/exists.sql), [LATERAL](fixtures/advanced/lateral.sql), [USING](fixtures/advanced/using_joins.sql), [NATURAL](fixtures/advanced/natural_joins.sql), [INTERSECT](fixtures/advanced/intersect.sql), [EXCEPT](fixtures/advanced/except.sql), [UPSERT](fixtures/advanced/upsert.sql), [INSERT SELECT](fixtures/advanced/insert_select.sql), [NULL](fixtures/advanced/nulls.sql), [decimal/exponent numbers](fixtures/advanced/floating.sql), [parameters](fixtures/advanced/placeholders.sql), [CREATE TABLE](fixtures/advanced/create_table.sql), [ALTER TABLE](fixtures/advanced/alter_table.sql), and [DROP TABLE](fixtures/advanced/drop_table.sql). Each has independent output-type expectations; parameterized cases also declare parameter types and test values.

Run their database comparisons with PostgreSQL binaries available locally:

```sh
python3 scripts/check_advanced_cli.py --local-bin /usr/lib/postgresql/16/bin
```

The checker performs 1,500 source/canonical result/status comparisons (including 1,180 row-result comparisons), 526 mutation/DDL state comparisons, and 61 independent result/catalog oracles on empty and populated databases. DDL state checks include table/column names, types, defaults, nullability, constraints, and rows. Parameter cases use PostgreSQL PREPARE/EXECUTE as well as COPY result capture; question marks inside quoted text remain text. The script uses temporary databases and the NULL-preserving COPY decoder.

For parameterized statements, `check_advanced_cli.py` currently discards the
PREPARE/EXECUTE output and captures results from typed literal substitution.
Its parameter result oracles therefore directly cover the literal path only.
The separate bounded check below captures actual SQL EXECUTE rows through a
typed PL/pgSQL set-returning bridge and the same NULL-preserving COPY protocol:

```sh
python3 scripts/test_parameter_execution.py  # offline wiring/oracle tests only
python3 scripts/check_parameter_execution.py --local-bin /usr/lib/postgresql/16/bin
# Or: python3 scripts/check_parameter_execution.py --dsn "$TEST_DATABASE_URL"
```

It selects 12 historical placeholder fixtures (2, 17, 22–25, 27, 42, 47–50)
and adds one fixed NULL/marker-text/empty-string case without changing the
historical corpus. On empty and seeded tables, each execution path must match
handwritten expected rows and arity; RETURNING cases also compare database
snapshots after each path. Each path starts from the same savepoint state.
Repeated/out-of-order `$n`, quoted `?`, anonymous parameters, INSERT, UPDATE,
DELETE and UPSERT RETURNING are included. The bridge issues the actual SQL
`EXECUTE sqlean_parameters (...)`; it does not interpolate the prepared query.
Offline tests do not establish PostgreSQL execution success. A successful database
run would establish only these finite source-SQL checks, not CLI canonicalization,
wire-protocol binding, arbitrary SQL adapter correctness, or general semantic
equivalence. Use the local-cluster command as a non-root user.

Advanced queries support correlated IN, NOT IN, EXISTS, NOT EXISTS, and scalar subqueries. IN and scalar subqueries require one output column; scalar subquery results are conservatively nullable, and the checker does not prove at-most-one-row cardinality. Inner scopes shadow outer names. A LATERAL derived table can see preceding sources; ordinary derived tables cannot see sibling sources. LEFT LATERAL joins propagate nullability. USING and NATURAL joins merge unqualified shared columns and wildcard outputs while retaining both qualified original columns. INTERSECT binds more tightly than UNION/EXCEPT; UNION and EXCEPT associate left. ALL variants preserve bag-operation syntax. Parenthesized operands retain their own sorting and pagination.

```sql
SELECT u.id FROM users u
WHERE EXISTS (SELECT 1 FROM orders o WHERE o.user_id = u.id);

SELECT u.id, recent.amount FROM users u
LEFT JOIN LATERAL (
  SELECT amount FROM orders o WHERE o.user_id = u.id ORDER BY id DESC LIMIT 1
) recent ON TRUE;

SELECT id FROM users INTERSECT SELECT user_id FROM orders
EXCEPT SELECT id FROM users WHERE age < 18;

INSERT INTO users (id, age, name, city)
SELECT id + 100, age, name, city FROM users
ON CONFLICT (id) DO UPDATE SET name = excluded.name
RETURNING id, name;
```

NULL is represented independently of text and waits for expression context; a bare selected NULL resolves to nullable text. Decimal and exponent literals retain their exact lexemes, including `.5`, `1.`, and `1.2e-3`; parsing never rounds through a machine float. Decimal/exponent literals and noninteger numeric cast targets use the coarse `SqlType.real` family; integer literals and INT/BIGINT targets use `SqlType.int`. The advanced AST preserves distinctions between NUMERIC, REAL, and DOUBLE PRECISION and retains supported modifiers. Type-name synonyms normalize to canonical SQL names. Numeric range, rounding, overflow, and successful text conversion are runtime concerns.

Both PostgreSQL `$1` parameters and client-style `?` parameters are supported. Anonymous parameters are numbered in source order, starting at one; mixed styles are rejected. Default rendering preserves their style, and `Advanced.renderPostgres` / CLI `--postgres` converts `?` to the corresponding `$n`. A dedicated advanced BETWEEN node prevents parameter duplication during rendering. Validation requires an explicit parameter-type environment; it does not silently guess types for missing bindings.

```sh
lake exe sqlean --param-types int,int,int --postgres 'SELECT ? BETWEEN ? AND ?'
lake exe sqlean --schema fixtures/advanced/schema.json --param-types int \
  'SELECT id FROM users WHERE id = $1'
```

Compatibility parameter types are `int,text,bool,real`; a suffix `?` permits NULL values, for example `int,text?`. Contract parameter input additionally recognizes concrete `bigint`, `double`, `numeric`, and `varchar` declarations so unsupported exact types can be reported without collapsing them. Advanced schema JSON retains concrete `int`, `bigint`, `text`, `bool`, `real`, `double precision`, `numeric`, and `varchar` declarations and an optional `modifiers` array of nonnegative integers. It also accepts a `nullable` Boolean (default false), a `default` SQL-expression string, table `uniqueKeys` arrays, a `primaryKey` column array, and a `namedKeys` object mapping constraint names to column arrays. `Advanced.parseCatalogJson` validates this metadata with the expanded checker; `Advanced.decodeCatalogJson` only decodes its structure, allowing the contract checker to validate the environment independently. ON CONFLICT targets must match a declared unique key or named constraint. DO UPDATE requires a target; its expressions can qualify the target table or `excluded`. Unqualified names shared by both scopes are ambiguous. Omitted INSERT columns require a default or nullable type; INSERT SELECT checks arity and assignment compatibility.

Table DDL supports CREATE TABLE / IF NOT EXISTS, column NULL/NOT NULL and constant DEFAULT expressions, and column/table PRIMARY KEY and UNIQUE constraints. Types include INT/INTEGER, BIGINT, TEXT, VARCHAR with optional length, BOOLEAN, REAL, DOUBLE PRECISION, and NUMERIC with optional precision/scale. ALTER TABLE supports ADD/DROP COLUMN with existence guards, RENAME COLUMN/TO, compatible ALTER COLUMN TYPE, SET/DROP NOT NULL, and SET/DROP DEFAULT. Multiple actions must affect distinct columns; RENAME is standalone. This conservatively avoids PostgreSQL's phase-dependent combinations. DROP TABLE supports IF EXISTS and RESTRICT/CASCADE. The catalog models only tables and local unique/primary constraints, not external dependency graphs or row data.

Use the catalog API to check a DDL sequence and feed each resulting catalog into the next statement:

```lean
import SQLean
open SQLean

def exampleCatalog : Advanced.Catalog := [{
  name := "users"
  columns := [{ name := "id", type := ⟨.int, []⟩, nullable := some false }]
  uniqueKeys := [["id"]] }]

#eval (parseAndValidateAdvanced exampleCatalog [(1, .int)]
  "SELECT EXISTS (SELECT 1 FROM users WHERE id = $1)").map
  (fun checked => checked.result.outputTypes)

#eval do
  let statements ← (["CREATE TABLE items (id INT PRIMARY KEY, label TEXT)",
    "ALTER TABLE items ADD COLUMN price REAL DEFAULT 0.0"].mapM Advanced.parse).mapError toString
  (Advanced.checkStatements [] [] statements).mapError toString
```

Public advanced interfaces include `Advanced.Statement`, `Query`, `Expr`, `From`, `DataType`, `Column`, `Catalog`, `ParameterEnv`, `parse`, `parseQuery`, `parseExpression`, `render`, `renderPostgres`, `checkQuery`, `inferExpr`, `checkStatementDetailed`, `certifyStatement`, and `checkStatements`. `parseAndValidateAdvanced catalog params source` returns the AST, output types, resulting catalog, and a Lean proof that the bounded static checker accepted that result. The advanced certificates attest this algorithmic contract; they are not independent declarative SQL-semantics proofs. The existing declarative proofs remain available for the original constructors.

Advanced validation limits recursive CTEs to the documented portable anchor/step shape and rejects forward references, including physical-table homonyms under WITH RECURSIVE. It conservatively rejects aggregates whose arguments/FILTER refer to an outer query level and some PostgreSQL implicit coercions; explicit casts and local aggregate inputs avoid these cases. Query validation has a depth budget of 1,024 and reports exhaustion as an error. Additional modifiers directly around an already-modified parenthesized query require a derived table. DDL certificates describe schema transitions only: they do not establish that existing rows satisfy a new NOT NULL/unique constraint, that casts succeed, or that a database operation will execute successfully.

In the relational AST, `recursive` records the WITH RECURSIVE modifier, and `unions` holds the subsequent `UnionBranch` arms in order (`all = true` for UNION ALL). The root query owns global sorting and pagination. A source with an empty name, no alias, and no derived query denotes absent FROM. Validation rejects malformed hand-built AST combinations as well as invalid parsed queries.

`RelQuery.distinctOn` holds DISTINCT ON keys and is mutually exclusive with `distinct = true`. `RelOrderBy.nullsFirst` distinguishes the default (`none`), FIRST (`some true`), and LAST (`some false`). `RelExpr.cast`, `pattern`, `filteredAggregate`, and `inList` preserve the corresponding PostgreSQL syntax. `RelExpr.between` supplies the normalized comparison AST; `RelExpr.inValues` builds an IN node whose list must be nonempty for certification.

Contract catalog JSON additionally accepts a table `schema` component and
`exposeUnqualified` Boolean. Schema-bearing entries default to hidden from
unqualified lookup; legacy entries default to exposed. An explicitly exposed
entry represents the caller's resolved connection visibility, not a search-path
algorithm. Full `(schema, name)` identities and exposed basenames must each be
unique. Qualified names preserve component boundaries, including quoted dots.
The older expanded checker rejects schema-aware catalogs rather than erasing
their identity. See the [v0.23 contract](docs/qualified-names-contract-v0.23.md).

Static validity requires a well-formed schema, existing relations, and uniquely resolved, correctly typed expressions. A table alias hides that table's original qualifier and schema path. Unqualified column names must identify exactly one visible column; duplicate relation aliases are rejected. Distinct unaliased tables with the same basename can coexist across schemas, but a reference by that basename is ambiguous even when only one table has the requested column. ON cannot reference a later JOIN. In the original relational API, ON sees preceding relations and the current JOIN source; CROSS JOIN forbids ON and the other join kinds require it. `Advanced.From` preserves join trees and separately represents ON, USING, and NATURAL joins.

Relational arithmetic accepts integer/real operands; ordered comparisons accept numeric pairs or two text operands. Equality accepts matching base types or a numeric pair. Logical operators and predicates require boolean base types. The original CRUD expression checker retains its integer arithmetic/comparison rules. The original INSERT checker requires complete target coverage and checks every row's arity/types in an empty column environment. Advanced INSERT additionally uses catalog defaults/nullability and validates SELECT sources and conflict actions. UPDATE checks unique assignment targets and matching value types against the original table environment, so swaps such as `SET id = age, age = id` typecheck. UPDATE and DELETE without WHERE are valid.

Outer joins make the unmatched side's result types nullable: right for LEFT, left for RIGHT, both for FULL. Arithmetic, comparisons, and logical operators propagate nullable inputs; IS NULL and IS NOT NULL return non-null booleans. Predicates accept nullable booleans. COUNT returns a non-null integer. SUM returns a nullable numeric type, AVG a nullable real, and MIN/MAX a nullable numeric or text type. These are static type annotations; the parser and checker do not evaluate SQL values or use WHERE clauses to narrow nullability.

For the original expression, CRUD, and relational constructors, the declarative typing and validity relations are separate from their executable checkers. Lean checks soundness and completeness equivalences for the original query checker, the relational core, and complete nested queries, including:

```text
inferType_iff:
  inferType columns expr = .ok type ↔ HasType columns expr type
checkQuery_iff:
  checkQuery schema query = .ok types ↔ ValidQuery schema query types
inferRelType_iff:
  inferRelType scope aggregates expr = .ok type ↔ RelHasType scope aggregates expr type
checkRelQueryCore_iff:
  checkRelQueryCore schema query = .ok types ↔ ValidRelQueryCore schema query types
checkRelQuery_iff:
  checkRelQuery schema query = .ok types ↔ ValidRelQuery schema query types
checkStatement_iff:
  checkStatement schema statement = .ok types ↔ ValidStatement schema statement types
```

The full relational certificate composes child query proofs, CTE scope extensions, recursive anchor/step checks, compound output compatibility, output naming checks, and the flat core derivation. `checkRelQuery_iff` establishes that the full checker accepts exactly the queries satisfying `ValidRelQuery` for the supplied schema and AST. The statement certificate API and its equivalence theorem also cover relational SELECTs. The `.extended` constructor embeds the explicitly algorithmic advanced static-check contract described above; it does not add an independent declarative typing derivation for the advanced syntax. These proofs use standard Lean axioms; there are no `sorry` placeholders or custom axioms.

These are static guarantees. The checked SELECT renderer additionally carries
exact instance reconstruction proofs described above; general
grammar-correctness and universal round-trip proofs remain open. The library
does not execute queries or prove row-level constraints, division safety,
recursive termination/cycle safety, write effects, transaction behavior, or
ACID properties. For example, `1 / 0` remains well typed. SQLite and PostgreSQL
checks provide additional test evidence, not a formal semantic equivalence claim.
