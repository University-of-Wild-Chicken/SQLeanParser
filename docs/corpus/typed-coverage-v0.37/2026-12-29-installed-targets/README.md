# Standalone calls in SELECT lists, VALUES and EXPLAIN

The [combined report](installed-target-population.json) records **2,360 new
static decisions** for previously unsupported pairs of SQL text and
routine registry. SQLean accepts 1,588 and rejects 772. Another 14
queries already had rejections, but the error came from the wrong
stage of EXPLAIN. The remaining 1,440 pairs keep their earlier
classification. The 3,814 distinct pairs cover 2,987 SQL texts.

| Input group | New valid | New invalid | Corrected | Retained | Distinct pairs |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Qualified targets](installed-call-targets.json) | 282 | 239 | 0 | 792 | 1,313 |
| [Qualified calls over VALUES](registered-values.json) | 355 | 22 | 0 | 33 | 410 |
| [EXPLAIN](registered-explain.json) | 97 | 68 | 14 | 32 | 211 |
| [SQL source calls and generated examples](installed-source-calls.json) | 60 | 6 | 0 | 120 | 186 |
| [Unqualified targets and VALUES](installed-unqualified.json) | 823 | 437 | 0 | 463 | 1,723 |
| Shared generated calls counted twice above | −29 | 0 | 0 | 0 | −29 |
| **Total** | **1,588** | **772** | **14** | **1,440** | **3,814** |

The source replay has 159 original PostgreSQL call sites and 29 generated
examples. Two original sites repeat earlier valid calls with the same
registry. Of the original calls, 37 receive new decisions. PostgreSQL
accepts 31, rejects four in `polymorphism.sql` with `42883` and rejects
two in `rangefuncs.sql` with `42P13`. The record calls ask for a
`point` where the function returns an integer. One fails in planning
and one when the body is executed.

## Examples

Supply each definition separately in `routineRegistry.definitions`,
with `tables` set to `[]` and `routineRegistry.searchPath` set to
`["public"]`. Submit the following queries individually with
`--schema` and `--assurance contract` or `--assurance checked`.

### A strict call can fail in planning

```sql
CREATE FUNCTION public."sum3"("anyelement", "anyelement", "anyelement") RETURNS "anyelement" STRICT LANGUAGE sql AS 'SELECT (($1 + $2) + $3)';
SELECT public."sum3"(v.a,b,v.a) AS result FROM (VALUES (NULL,true),(false,NULL)) AS v(a,b);
SELECT public."sum3"(v.a,b,NULL) AS result FROM (VALUES (NULL,true),(false,NULL)) AS v(a,b);
```

Every row supplies at least one null. With three column arguments the
planner still examines Boolean addition while inlining and reports
`42883`. With a literal null the strict call reduces to null and
PostgreSQL returns two null rows. The [VALUES rule](../../../../SQLean/RoutineContract/RegisteredValues.lean)
keeps the shared column types, each row's null flags and the planning
check separate. The qualified replay records 531 row bindings,
12 skipped bodies and two checks required during planning.

### Child errors take precedence over invalid options

```sql
CREATE OR REPLACE FUNCTION public."array_to_set"("anyarray") RETURNS SETOF "record" IMMUTABLE LANGUAGE sql AS 'SELECT "i" AS "index", ($1)["i"] AS "value" FROM "generate_subscripts"($1, 1) AS "i"';
EXPLAIN (TIMING) SELECT v, missing FROM array_to_set(ARRAY['a']) AS t(i numeric(4,2),v text);
```

The missing column raises `42703` before PostgreSQL checks TIMING.
With the strict definition below, the duplicate name raises `42701`
before PostgreSQL checks WAL.

```sql
CREATE FUNCTION public."array_to_set"("anyarray") RETURNS SETOF "record" STRICT IMMUTABLE LANGUAGE sql AS 'SELECT "i" AS "index", ($1)["i"] AS "value" FROM "generate_subscripts"($1, 1) AS "i"';
EXPLAIN (WAL) SELECT * FROM array_to_set(ARRAY[1]) t(i int,i int);
```

The [EXPLAIN rule](../../../../SQLean/RoutineContract/RegisteredExplain.lean)
checks child binding, options and SQL inlining in that order. The
14 corrections comprise four each of `42703`, `42804` and `42883`,
plus two of `42701`. Another 32 option errors remain option errors.

### Search path and variadic arguments

```sql
CREATE FUNCTION public."concat"(TEXT, VARIADIC "anyarray") RETURNS TEXT IMMUTABLE STRICT LANGUAGE sql AS 'SELECT "array_to_string"($2, $1)';
SELECT concat(','::text);
SELECT concat(','::text, 1);
SELECT concat(','::text, 1,2::bigint);
```

The first and third calls select the built-in function, returning
`,` and `,12`. The middle call selects the supplied function and
returns `1`. The [overload rule](../../../../SQLean/RoutineContract/RegisteredOverload.lean)
records the winning namespace or a failed lookup. The
[unqualified driver](../../../../scripts/check_installed_unqualified_cli.py)
compares both explicitly qualified variants for 31 competing calls.
For successful queries it also checks the function OID in PostgreSQL's
stored view tree. Four additional built-in `unnest` calls keep their
valid contracts and now pass the checked tier.

## Scope and verification

The replay runs PostgreSQL 16.15 with a single supplied routine in
`public` and implicit `pg_catalog` lookup. Its positive contracts
describe binding and result columns. The qualified and unqualified
target groups each contain 12 well-typed calls with execution-only
failures, nine `22003` and three `22000`. These stay separate from
static rejections. General overload sets, other paths, arbitrary body
effects and unrestricted mixtures of functions remain outside these rules.

The [inventory checker](../../../../scripts/check_installed_target_population.py)
reconstructs each pair and verifies the PostgreSQL observations, driver
versions and executable identities. All 29 shared generated examples
are newly valid in both groups. Canonical SQL and assurance tiers serve
as checks of the same input. The previous [standalone population](../2026-12-29-installed-queries/installed-query-population.json)
has no pairs in common with this pass. Four SQL texts recur under
different definitions, three calls to `anyctest` and one to
`least_accum`. Together the replays cover 23,221 pairs
over 19,598 SQL texts, with 9,805 valid and 13,416 invalid decisions.

These totals apply only to the listed registry inputs. The separate
[empty-table comparison](supplied-statements.json) preserves the
37,385 earlier decisions, with 15,881 valid and 21,504 invalid. The
[local verification record](verification.json) includes source and
executable hashes, integration tests and checks after cleanup.

## Remaining calls and queries with supplied tables

A separate [working list](pending-tables.json) uses nine supplied
table definitions without a routine registry. It selects 557 distinct
native-accepted SELECT texts from the vendored replay containing at
least one table name as a whole word, ignoring case. This text filter
does not establish which relations a query actually references. The
input omits functions, views and other objects that might have been
created earlier in a regression script.

The contract accepts 362, rejects 26 and leaves **169 unsupported**.
PostgreSQL Parse and Describe succeed for 100 of the 169 and fail for
69. Source and canonical queries agree on these native observations.
Of the 169, the checked tier accepts 16, rejects 138 and leaves 15
unsupported. A checked-tier rejection alone does not establish a
PostgreSQL error. The largest remaining contract groups are function
signatures (37), lateral sources (20) and aggregates (16). These
results were unchanged by the installed function rules.
