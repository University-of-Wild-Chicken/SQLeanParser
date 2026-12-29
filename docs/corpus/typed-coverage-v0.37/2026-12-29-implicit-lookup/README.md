# Implicit casts and competing scalar functions

SQLean now decides **69,318 previously unsupported cases** across four
CI tests and a larger local replay. After [removing repeated cases](deduplicated.json),
68,938 are valid and 380 have the same rejection code as PostgreSQL 16.15.
Another eight retain their earlier decisions. These tests extend static
checking for queries whose typed syntax was already available.

## How the search path affects a query

Suppose an application installs this function.

```sql
CREATE FUNCTION public.abs(integer) RETURNS boolean
LANGUAGE SQL AS $$SELECT true$$;
```

| Query expression | Implicit `pg_catalog` before `public` | Explicit `public, pg_catalog` |
| --- | --- | --- |
| `abs(1)` | integer | boolean |
| `abs(1) + abs(2)` | integer | `42883` |
| `abs('1')` | double precision | double precision |
| `abs('bad')` | `22P02` | `22P02` |

For the integer argument, the earlier schema wins between identical
input signatures. On the second path the two boolean results cannot be
added. For the bare strings, the preferred numeric input type wins on
both paths. The parser checks whether each string can be converted only
after choosing that signature.

The [previous boundary cases](boundaries.json) include the winning
signatures and direct contracts for `abs('1')`, `pg_get_viewdef(NULL, 1)`
and `power(1::smallint, NULL)`, together with the failed boolean addition.
The three previously decided controls retain their reports. An independent
[search path regression](visible-scalar-paths.json) preserves 128 results
and now decides all eight of its boundary cases, up from three.

## Four new CI tests

Each case is one input with a registry, an effective search path and a
query or body stage. Rechecking the canonical SQL and the two assurance
levels does not add cases. Each test uses both `["public"]` and
`["public", "pg_catalog"]`. The first gives the system schema implicit
priority. Totals count test cases, so repeated SQL in different contexts
can contribute more than once.

| Test | Cases | Newly valid | Newly invalid | Retained |
| --- | ---: | ---: | ---: | ---: |
| [Additional input types](visible-wider.json) | 5,016 | 4,996 | 20 | 0 |
| [Implicit cast witnesses](visible-implicit.json) | 3,800 | 3,708 | 84 | 8 |
| [Bare strings in queries and bodies](visible-literal-bodies.json) | 192 | 112 | 80 | 0 |
| [Multiple calls in queries and bodies](visible-compound.json) | 68 | 60 | 8 | 0 |
| Total | 9,076 | 8,876 | 192 | 8 |

* The [additional type test](../../../../scripts/check_visible_wider_cli.py)
  installs mirrors of 67 signatures under 19 names. It varies OID arguments
  across OID, three integer widths and bare NULL, varies other arguments
  between a typed and untyped NULL, and checks ordinary and marked calls.
  Among 2,508 queries on each path, ten have ambiguous signatures (`42725`).
* The [implicit cast test](../../../../scripts/check_visible_implicit_cli.py)
  uses 1,900 query and registry pairs with 1,889 distinct SQL strings.
  Its 1,846 generated witnesses cover all 665 eligible names, 721 name
  and arity combinations and 43 eligible substitutions, including arrays.
  Another 54 cases exercise different application signatures, literals
  and missing functions. The new rejections comprise 40 ambiguities and
  44 missing signatures (`42883`). Four earlier valid bindings and four
  ambiguities stay unchanged.
* The [literal test](../../../../scripts/check_visible_literal_bodies_cli.py)
  checks 12 expressions in eight forms. It distinguishes 48 conversion
  errors (`22P02`) from 32 ambiguities.
* The [multiple call test](../../../../scripts/check_visible_compound_cli.py)
  checks nested calls, repeated expressions and labels, multiple targets,
  literal VALUES relations, and arithmetic. The eight errors arise from
  boolean addition on the application-first path.

The last two rows cover 50 standalone SELECTs and **210 body decisions**.
The bodies comprise 120 SQL function or procedure definitions, 60 PL/pgSQL
routines and 30 DO blocks. PostgreSQL checks the SQL definitions at
creation, prepares the tested PL/pgSQL expressions on first use and runs
the DO blocks inline. Of those 210 body judgments, 133 are valid and 77
are invalid. PL/pgSQL registration remains a separate judgment. A registry
of installed signatures alone still leaves `plpgsql.creation_catalog`
unresolved.

## Full replay of the generated cast inputs

The [larger replay](all-implicit.json) checks 31,928 distinct unmarked
queries under both search paths. Each has at least one argument that
needs an implicit cast and at most one bare NULL. The generator starts
with fixed system signatures and substitutes accepted input types,
excluding polymorphic arities and inputs for which any candidate already
matches all known positions exactly. The public schema has a matching
application declaration for each fixed signature of the name under test.

Each path gives 31,822 valid bindings and 106 ambiguities. Every successful
binding switches from `pg_catalog` to `public` when the application
schema takes precedence. The [driver](../../../../scripts/audit_visible_implicit_population.py)
compares both binaries on the original syntax, checks the new canonical
round trip, and uses temporary views for native binding and descriptor
checks. The SQLSTATE comes from PostgreSQL. The list of tied signatures
is checked separately against the live type categories and preference
flags. This matters for `overlaps`, where preferred timestamps can
eliminate candidates even when the remaining signatures are ambiguous.

The CI sample already contains 1,803 of those query and registry pairs.
Replaying those pairs gives 1,791 valid bindings and 12 ambiguities per
path. Removing these 3,606 duplicate cases leaves 69,326 distinct
contexts from 34,645 source strings and 34,663 source and registry pairs.

| Comparison | Newly valid | Newly invalid | Earlier decisions |
| --- | ---: | ---: | ---: |
| Four CI tests | 8,876 | 192 | 8 |
| Full cast replay | 63,644 | 212 | 0 |
| Shared cases counted above twice | 3,582 | 24 | 0 |
| Distinct cases | 68,938 | 380 | 8 |

To reproduce the full cast replay, use the previous parser identified
by `priorBinarySha256` in the report and a local PostgreSQL 16.15 build.

```sh
python3 scripts/audit_visible_implicit_population.py \
  --binary .lake/build/bin/sqlean --prior-binary "$PREVIOUS_SQLEAN" \
  --local-bin "$PG_BIN" --report-json .lake/all-implicit.json
```

## What the checker establishes

The [inventory](visible-candidates.json) checks 1,063 system declarations
under 808 names, 63 type identities and 37 implicit casts against a fresh
PostgreSQL 16.15 cluster. A [second inventory](visible-routine-inventory.json)
checks 195 declarations under 175 other names, including variadic and
defaulted functions. The caller supplies a complete application registry
and effective path for these tests.

The [ranking rules](../../../../SQLean/VisibleScalar/Ranking.lean)
compare effective inputs after expanding variadic arguments and omitting
defaults. The [type rules](../../../../SQLean/SelectContract/ScalarSignatures.lean)
rank applicable signatures by exact positions, preferred types in the
same category, unknown argument categories and agreement among known
arguments. A missing signature requires excluding every candidate.
The [checker](../../../../SQLean/VisibleScalar/Checker.lean) distinguishes
ambiguity, a missing signature and a failed conversion after selection.

The [composition proof](../../../../SQLean/VisibleScalar/Composition.lean)
retains the binding for each occurrence, with inner calls before their
parents. It checks the enclosing expression using a typed NULL only when
the selected result is nullable, has the default collation and survives
a type round trip. This checks static types without evaluating the calls.
The CLI reports `visibleRoutines` for these expressions and
`visibleRoutine` for a single resolved binding.

These rules leave open general polymorphic inference, including nonexact
two-argument `width_bucket` calls, named arguments, arbitrary caller
variables and more general expression trees. Input conversion also
depends on the supported literal formats. Privileges, side effects and
successful execution remain external.

The [next ten examples](next.json) still return `function_signature`.
PostgreSQL accepts seven, including `power(abs(1), 2)`, a call on a
VALUES column and a CASE expression. It rejects one bad string and two
operator applications. These examples record separate outstanding work
and are excluded from the measured gains.

## Regression evidence

The [supplied catalog replay](supplied-statements.json) preserves all
37,385 prior decisions with an explicitly empty table list. The
[verification report](verification.json) identifies the two executables,
the local source changes, PostgreSQL build, test drivers and separate
fresh and supplied catalog counts. The [previous replay](../2026-12-29-variadic-lookup/README.md)
records the earlier results.
