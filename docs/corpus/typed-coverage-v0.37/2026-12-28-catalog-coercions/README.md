# PostgreSQL 16.15 catalog calls with implicit casts and NULL

This pass compares four disjoint sets of generated source programs under
the fresh stock database and under an explicit schema containing an empty
table list. Each program counts once in each profile. The checks also replay
canonical SQL. A new decision means a former unsupported statement or
PL/pgSQL body now has a valid or invalid judgment.

| Population | Programs | New decisions, fresh | New decisions, explicit |
| --- | ---: | ---: | ---: |
| [Concrete calls](catalog-coercions.json) | 29,672 | 23,008 | 22,413 |
| [SQL definitions and PL/pgSQL bodies](catalog-cast-bodies.json) | 36,732 | 32,742 | 32,742 |
| [Bare NULLs in declared signatures](catalog-nulls.json) | 6,878 | 3,527 | 3,499 |
| [Bare NULLs and mixed input types](catalog-mixed-nulls.json) | 11,072 | 10,193 | 8,674 |
| **Total** | **84,354** | **69,470** | **67,328** |

Of these newly decided cases, 538 in each profile are ambiguous calls.
Two already-decided cases in each profile also received corrected result
collations. The [verification record](verification.json) identifies the
two binaries, implementation files, SQL populations and regression checks.

## Concrete calls

For each of 893 fixed signatures across 760 names, the driver collects
the source types that can supply each declared position by identity or
a direct implicit cast. It lifts those conversions to arrays and takes
the Cartesian product across arguments. The result contains 14,848
distinct name and argument combinations, including 24 zero-argument
calls. All nonempty combinations have both an ordinary and an explicit
`VARIADIC` spelling. The generated catalog excludes names with defaulted
or variadic competitors, so disabling variadic expansion leaves the
fixed declarations eligible.

The resolver ranks compatible declarations by exact input matches, then
by preferred types in the same category. The Lean theorem
`rankedBuiltins_sound` establishes that each surviving candidate is a
catalog entry accepting the complete argument list. PostgreSQL's view
rewrite records independently identify the winning OID, including when
different candidates return the same type. The
[fixture](../../../../fixtures/functions/catalog_coercions.tsv) connects
those OIDs to the selected input and result types in the ordinary and
marked Lean paths. The tests analyze temporary views without reading
them. They make no claim about runtime values or side effects.

For example, PostgreSQL selects a timestamp-with-time-zone input for
`age(date)`. For `to_hex(smallint)`, the integer and bigint overloads
tie. The ten ambiguous statements come from five input combinations
in both spellings. The other 29,662 statements match the server's output
type and collation.

The [one-position survey](catalog-screen.json) rechecks all 6,122
queries from the [earlier inventory](../2026-12-28-scalar-coercions/catalog-screen.tsv).
All 6,116 successful queries and six ambiguous queries match in both
profiles. This survey is separate from the totals because most inputs
also occur in the Cartesian product.

## Language bodies

Each of the 6,122 one-position calls also appears in six definitions.

| Form | Definitions | Newly valid | Newly ambiguous |
| --- | ---: | ---: | ---: |
| SQL function with string body | 6,122 | 5,451 | 6 |
| SQL function with RETURN | 6,122 | 5,451 | 6 |
| SQL procedure with string body | 6,122 | 5,451 | 6 |
| SQL procedure with BEGIN ATOMIC | 6,122 | 5,451 | 6 |
| PL/pgSQL function with RETURN | 6,122 | 5,451 | 6 |
| PL/pgSQL procedure with PERFORM | 6,122 | 5,451 | 6 |

PostgreSQL rejects 24 SQL definitions at registration with SQLSTATE
`42725`. It registers all 12,244 PL/pgSQL definitions. The independent
analysis of the expression inside each PL/pgSQL body identifies 12
ambiguous calls that registration alone would miss. Registration and
body checks remain separate in the parser's reports. No generated
routine was invoked. These tests cover closed expressions, leaving
caller-dependent binding and dynamic execution outside this result.

## Resolving untyped NULLs

Replacing each nonempty subset of declared arguments with bare NULL
gives 6,878 distinct statements. The [index](catalog-nulls.tsv) lists
the SQL, native function OID or diagnostic, result type, type modifier,
collation and both parser judgments. PostgreSQL accepts 6,688 calls and
reports 190 ambiguities. Both profiles match every row.

* For 5,098 calls, the bootstrap catalog has a single declaration at
  that arity and installation SQL cannot introduce another.
* For 1,776 calls, the generator verifies the full set of fixed signatures
  at that arity. This includes declarations installed by SQL when their
  inputs and result prove that they replace existing bootstrap functions.
* Four calls to `quote_literal` and `quote_nullable` use the existing
  preferred-text rule. Their polymorphic declarations keep those names
  outside the new fixed overload rule.

For 73 combinations of function name and argument count, the second
[fixture](../../../../fixtures/functions/catalog_mixed_nulls.tsv)
also allows direct implicit casts at the positions that retain a type.
The actual types come from 23 built-in scalar types. Removing the
1,776 statements already covered above leaves 11,072 additional calls
across 46 names. PostgreSQL accepts 10,752 and reports 320 ambiguities.
Of the successful calls, 2,726 select one of 58 signatures outside the
original catalog. For example, the second argument of
`has_table_privilege(NULL, NULL::smallint, NULL)` coerces to `oid`.

### How the checker decides

The catalog generator includes 62 extra declarations with `oid` or
`xid` parameters. The driver compares each closed set to the stock
server's unfiltered function catalog. It also checks type categories,
preferred types and implicit casts against `pg_type` and `pg_cast`.
The admission rule requires bare NULL in at least one position. A
non-NULL text literal still needs its own input conversion checks.

After ranking the known arguments, the resolver computes a preference
for each unknown position using the same set of surviving candidates.
It prefers strings if available, then the preferred type in an agreed
category. If the choices conflict or their intersection is empty, the
resolver restores the candidates for the final check. If all known
arguments have one type, the checker tries that type for the unknowns
and selects a unique match. This last step selects OID 2041 for
`pg_catalog.overlaps(NULL, NULL, NULL, NULL::timestamp)`. In contrast,
`pg_catalog.age(NULL)` and `pg_catalog.pg_get_viewdef(NULL, NULL)`
are ambiguous when all competitors are considered.

The Lean theorem `resolveRankedBuiltin_sound` proves that a successful
ranked lookup has one surviving declaration, belongs to the applicable
catalog and accepts the argument list. The
[declared-input fixture](../../../../fixtures/functions/catalog_nulls.tsv)
and mixed-input fixture compare selected types and winning OIDs or
ambiguity for 8,975 argument vectors in both spellings.

In `SELECT pg_catalog.convert_from(NULL, NULL) AS v`, the second argument
takes type `name`, whose collation is `C`. The same holds with a typed
`bytea` first argument. The prior fallback returned the default collation
for both queries.

The [additional body checks](catalog-null-bodies.json) place 24 of
these expressions in six forms, giving 144 definitions outside the
totals above. PostgreSQL accepts 112 registrations and rejects 32 SQL
definitions. All 48 PL/pgSQL registrations succeed, and the body checks
separately identify 16 ambiguous expressions. No routine was invoked.

## Visible application functions

The [search path controls](catalog-cast-overloads.json) compare 465
contexts separately. They include 237 accepted results, 52 ambiguous
calls and 176 guarded cases with competing application declarations.
A visible application definition can win even with implicit pg_catalog
precedence when its argument types are an exact match. The parser defers
these cases. Qualified stock calls and registered application calls
have independent controls. The checked tier also consults the exact
query checker for generated calls nested in casts, other calls, filters
and ordering clauses.

With the default search path and an empty public schema, a projection
using `quote_ident(current_schema())` returns text. An exact visible
`public.quote_ident(name)` can instead return Boolean. The regression
checks both outcomes in PostgreSQL. The stock report retains the
fresh-database assumptions, and a supplied competing signature makes
the parser defer on the original and canonical SQL.

## Errors in nested catalog queries

The [extended query tests](../../../../scripts/check_initial_extended_queries_cli.py)
check a projection that combines `quote_ident(current_schema())` with
several catalog subqueries. Resolving the implicit cast from `name` to
`text` lets analysis reach those subqueries. The catalog checker must
derive the full projection before the parser accepts it. Three missing
or incorrectly qualified relations give `42P01`. Putting
`to_hex(1::smallint)` or `CAST('abc' AS int)` first gives `42725` or
`22P02` respectively. PostgreSQL and both parser modes check the source
and canonical spelling of each case.

Aggregates over catalog relations need the same protection. For example,
`pg_char_to_encoding(current_setting('server_encoding'))` resolves by
converting text to `name`. A table-only aggregate check can then stop
at `pg_collation`, which an empty application table list omits. The
checker now requires a catalog projection for the query, including
`pg_namespace` and the assumptions about visibility and competing
overloads. The [catalog SELECT tests](../../../../scripts/check_initial_catalog_select_cli.py)
compare the two JSON aggregates and a JSONB aggregate against PostgreSQL
in both spellings, in both profiles and at both assurance levels.
With the explicit schema, a join of `pg_class` to `public.missing_table`
still fails. Both levels now identify `public.missing_table` as the
missing dependency. PostgreSQL reports `42P01`.

## Changes to existing reports

The [catalog and literal evidence](catalog-call-evidence.json) records
five changes in the catalog sample, six in the
[11,026-statement literal sample](literal-contexts-changes.tsv) and one
in the [parameter sample](parameter-literals-changes.tsv). The verdicts
and SQLSTATEs stayed the same. For example, PostgreSQL gives
`quote_ident(current_database())` collation `C`. Both profiles now report
that collation in place of the default. The basic SELECT contract now
proves ambiguity directly for `gcd(NULL, NULL)`. For
`to_char(NULL, NULL)` the diagnostic wording changed. Both retain
SQLSTATE `42725`. The [supplemental comparison](additional-comparison.json)
includes these two inputs and the mixed integer `gcd` call below, so
these three report changes already appear in the catalog sample.

Some details depend on which rule proves the result. For
`SELECT factorial(5)` with the explicit schema, the basic SELECT report
omits the earlier fallback's `procedureOid` of 1376 and `returnsSet` of
false. The overload fixture checks the selected OID separately.
For `gcd(CAST(1 AS SMALLINT), CAST(1 AS INTEGER))`, the result remains
`int32`. Both profiles now conservatively mark it nullable.

All 37,385 accepted inputs from the vendored PostgreSQL tests kept their
verdicts in both profiles. The [14 fresh database changes](vendored-call-evidence.json)
use the basic SELECT rule and retain their output names, types and
collations. Two of those statements also occur in the raw replay.
The [explicit schema comparison](supplied-statements.json) records the
separate distribution of valid and invalid judgments in that profile.

## Limits

These counts cover the enumerated input types and stock catalog
assumptions. They do not measure the fraction of arbitrary PostgreSQL
programs covered. In the separate [11,026-statement replay](literal-contexts.json),
all outer statements have decisions. Later checks across 78 occurrences
still need caller inputs. That gives 77 deferred checks in a fresh
database and 69 with an explicit empty table list. Other open cases
include competing application overloads and dynamic statements whose
SQL is available only at execution time.

## Reproduction

Use the pinned PostgreSQL 16.15 installation and set `PG_BIN` to its bin
directory. For the comparisons, set `PRIOR` to the executable identified
by `priorBinarySha256` in the verification record. The normal CI runs
the candidate checks without requiring the old binary.

```sh
lake -KwarningAsError=true build sqlean sqlean_pg_grammar sqlean_tests sqlean_scope_tests
.lake/build/bin/sqlean_tests
.lake/build/bin/sqlean_scope_tests
python3 scripts/check_catalog_coercions_cli.py --local-bin "$PG_BIN" --prior-binary "$PRIOR"
python3 scripts/check_catalog_cast_bodies_cli.py --local-bin "$PG_BIN" --prior-binary "$PRIOR" --jobs 2
python3 scripts/check_catalog_nulls_cli.py --local-bin "$PG_BIN" --prior-binary "$PRIOR" --index .lake/catalog-nulls.tsv
python3 scripts/check_catalog_mixed_nulls_cli.py --local-bin "$PG_BIN" --prior-binary "$PRIOR"
python3 scripts/check_catalog_null_bodies_cli.py --local-bin "$PG_BIN"
python3 scripts/check_initial_extended_queries_cli.py --local-bin "$PG_BIN"
python3 scripts/check_initial_catalog_select_cli.py --local-bin "$PG_BIN"
python3 scripts/check_catalog_cast_overloads_cli.py --local-bin "$PG_BIN"
python3 scripts/audit_scalar_catalog_casts.py --local-bin "$PG_BIN"
```
