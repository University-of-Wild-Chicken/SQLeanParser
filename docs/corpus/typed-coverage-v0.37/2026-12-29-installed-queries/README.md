# Standalone SELECTs over installed functions

The [replay](installed-queries.json) checks 16,940 distinct pairs of
SQL text and supplied routine registry against PostgreSQL 16.15. The
pairs use 14,678 SQL texts and 105 installed definitions. A query
checked under two different definitions counts twice. The source and
printer forms, assurance levels and repetitions do not add cases.

The [previous executable](prior.json) deferred 13,894 pairs. This pass
accepts 4,771 of those and rejects 9,123 with the PostgreSQL SQLSTATE.
Of the new cases, 10,037 use SQL functions with named or scalar
results, 783 use SQL functions returning anonymous records and 3,074
use PL/pgSQL. The other 3,046 pairs retain identical contract and
checked reports for the supplied text. Across all 16,940 pairs the
checker accepts 6,123 and rejects 10,817.

| Caller generator | Newly accepted | Newly rejected | Retained | Pairs |
| --- | ---: | ---: | ---: | ---: |
| Projection | 172 | 153 | 1,459 | 1,784 |
| Record projection | 0 | 0 | 185 | 185 |
| Filters | 782 | 1,156 | 0 | 1,938 |
| Ordering | 624 | 1,256 | 0 | 1,880 |
| DISTINCT ON | 709 | 1,377 | 0 | 2,086 |
| Grouping | 517 | 1,872 | 0 | 2,389 |
| Aggregates | 1,123 | 1,736 | 12 | 2,871 |
| Pagination | 634 | 1,232 | 0 | 1,866 |
| Predicates | 89 | 193 | 1,390 | 1,672 |
| PL/pgSQL ranges | 121 | 148 | 0 | 269 |

## What the caller checks

The [installed range rule](../../../../SQLean/RoutineContract/RegisteredRange.lean)
retrieves a single visible program and binds its arguments. The
[clause rules](../../../../SQLean/RoutineContract/RangeClauses.lean)
use the range after column aliases and ordinality. The routine body
still sees its original descriptor. Hidden sorting and grouping keys
do not become output fields. The same rules apply when a caller is
submitted alongside CREATE.

For example, supply the following JSON to `--schema` with
`--assurance contract` and submit each SELECT separately.

```json
{
  "tables": [],
  "routineRegistry": {
    "searchPath": ["public"],
    "definitions": [
      "CREATE FUNCTION public.arith(x anyelement) RETURNS anyelement LANGUAGE plpgsql AS $$ BEGIN RETURN x+1; END $$"
    ]
  }
}
```

```sql
SELECT x FROM arith(2147483647) AS t(x) WHERE false;
SELECT x FROM arith(2147483647) AS t(x) LIMIT 0;
SELECT x FROM arith(2147483647) AS t(x) ORDER BY x;
SELECT x FROM arith(2147483647) AS t(x) WHERE absent;
SELECT x, count(*) AS n FROM arith(2) AS t(x) GROUP BY x;
```

The first two have an integer result column and return no rows. Their
reports record a skipped body. The third reaches the addition and
overflows with `22003`. The fourth fails to bind `absent` with `42703`
before reaching the body. The last produces integer `x` and bigint
`n`. PostgreSQL returns one row with values 3 and 1.

## How the replay distinguishes errors

The [input generator](../../../../scripts/check_installed_query_matrix.py)
reuses ten pinned sets of callers from the declaration checks. Here
each submitted statement is a standalone SELECT. Each registry contains
a single qualified definition in public, with pg_catalog implicitly
searched first. The [driver](../../../../scripts/check_installed_queries_cli.py)
checks the typed AST and canonical round trip, compares the script
interface with both assurance levels, and checks the output names,
types and expected collations or the SQLSTATE. Each pair contributes
two typed checks, four assurance checks and two native observations.

The [PostgreSQL probe](../../../../scripts/installed_query_native.py)
installs each definition in a transaction that it rolls back. It
prepares and describes the query before executing it. For a failure
after analysis it uses EXPLAIN without ANALYZE to check whether planning
alone reproduces the error. Source and rendered forms must agree on
the result descriptor, rows, SQLSTATE and phase.

| PostgreSQL observation | New pairs | All pairs |
| --- | ---: | ---: |
| Success | 4,771 | 6,123 |
| Parse or analysis error | 8,690 | 10,364 |
| Planning error | 112 | 116 |
| Execution error | 321 | 337 |

A rejection can describe a known failure of the concrete invocation.
The static checker does not predict arbitrary result values, effects
or runtime failures. The [boundary checks](../../../../scripts/check_installed_query_population.py)
exclude competing definitions, other search paths, mismatched schemas,
extra context fields, joins and set operations from this rule. They
also check the stock lookup result when no user function is visible.
The 11 controls and the examples above are outside the table counts.

## Reproduction and scope

Run the [earlier registry checks](../2026-12-29-polymorphic-callers/README.md)
on the same binaries and write the reports to `.lake`. Then run

```sh
python3 scripts/check_installed_queries_cli.py --local-bin /usr/lib/postgresql/16/bin --report-json .lake/installed-queries.json
python3 scripts/check_installed_query_population.py --local-bin /usr/lib/postgresql/16/bin --reports .lake --report-json .lake/installed-query-population.json
```

Passing `--prior-binary` to the first command also replays both
assurance levels on the predecessor identified in [prior.json](prior.json).
The ordered input digest fixes the indices of the retained intervals,
whose upper endpoints are exclusive. The test compares their complete
report hashes even without the predecessor.

The [combined inventory](installed-query-population.json) finds no
overlap with the preceding 2,467 standalone inputs. Together the two
passes cover 19,407 distinct query and registry pairs over 16,615 SQL
texts. They add 16,361 decisions and retain 3,046. Calls supplied with
CREATE form a separate population. The independent [empty-table replay](supplied-statements.json)
retains all 37,385 earlier decisions. These figures describe the pinned
inputs and catalogs. [Local verification](verification.json) records
the executable and source hashes, checks and post-cleanup replay.
