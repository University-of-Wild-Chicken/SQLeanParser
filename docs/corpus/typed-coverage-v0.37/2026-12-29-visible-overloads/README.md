# Scalar calls with competing declarations on the search path

With a complete application routine registry and `{"tables":[]}`, SQLean
can now resolve an exact unqualified scalar call even when a built-in
and an installed routine share a name. This change resolves **716 earlier
deferrals** across three existing test sets. A separate comparison with
PostgreSQL 16.15 found and corrected **17 return types** when `public`
precedes `pg_catalog`.

## A call whose result changes with the path

The [example registry](example.json) declares a zero-argument
`public.current_database()` returning `boolean`. Run from the repository root.

```sh
schema=docs/corpus/typed-coverage-v0.37/2026-12-29-visible-overloads/example.json
echo 'SELECT "current_database"() AS v' | .lake/build/bin/sqlean --schema "$schema" --assurance contract
```

| Supplied path | Selected declaration | Type of `v` | Collation |
| --- | --- | --- | --- |
| `["public", "pg_catalog"]` | `public.current_database()` | `boolean` | none |
| `["public"]` | `pg_catalog.current_database()` | `name` | `C` |

The earlier parser returned `name` for both. PostgreSQL implicitly
searches `pg_catalog` first when the path omits it. An explicit position
takes precedence. SQLean keeps the stock non-null guarantee only for the
built-in and permits nulls from the application declaration.

## What changed in the existing tests

Each row counts a source statement evaluated in one catalog context
at the relevant query or body stage. The counts include repeated SQL
under different registries. Canonical renderings and the two direct
assurance levels are additional checks of those cases.

| Replay | Contexts | Earlier decisions retained | Newly valid | Newly invalid | Still deferred at tested stage |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Fixed scalar](fixed-scalar-calls.json) | 379 | 243 | 132 | 4 | 0 |
| [Scalar coercion](scalar-coercion-calls.json) | 921 | 517 | 400 | 4 | 0 |
| [Catalog casts](catalog-cast-overloads.json) | 465 | 289 | 170 | 6 | 0 |
| Total | 1,765 | 1,049 | 702 | 14 | 0 |

The new decisions comprise 422 SELECT queries and 294 bodies. Twelve
queries select a procedure or window function in an ordinary scalar
call (`42809`). Two pass a boolean result to an enclosing function with
no such overload (`42883`). The 52 earlier ambiguity diagnoses (`42725`)
are unchanged.

The 294 bodies comprise 42 cases in each of seven forms. These are
quoted SQL functions, direct SQL RETURN, quoted SQL procedures, SQL
procedures with BEGIN ATOMIC, PL/pgSQL functions with RETURN, PL/pgSQL
procedures with PERFORM and inline DO blocks. The 84 PL/pgSQL routine
bodies have separate creation results. Without the required installation
catalog the typed report retains `plpgsql.creation_catalog` and carries
the body decision in `bodyAssurance`. The single-statement report places
the creation result in `creationAssurance`.

For both spellings the tests compare the typed reply, direct contract
and executable checker. They check PostgreSQL visibility, describe
queries, and use disposable databases to test routine definitions and
their invocation where applicable. The local comparison replayed the
previous executable. CI verifies the archived reports and fingerprints
of the previous decisions and deferrals.

## Two other checks of routine selection

* [Built-in signatures](visible-scalar-catalog.json) covers 989 fixed
  signatures across 808 names. It checks all 989 ordinary calls and
  955 with an explicit VARIADIC marker under two paths. All 3,888
  contexts now agree with PostgreSQL on binding, output type and
  collation. The two paths each resolve 1,927 previous deferrals. The
  other 17 descriptors stay unchanged with implicit `pg_catalog` and
  change type with `public` first. The [driver](../../../../scripts/check_visible_scalar_catalog_cli.py)
  verifies the OID chosen in a temporary view's rewrite rule for both
  spellings, including when two functions share the same input types.
* [Three schemas](visible-scalar-paths.json) covers six permutations
  of `public`, `alt` and `pg_catalog` plus both implicit catalog paths.
  PostgreSQL accepts 120 of the 128 cases and rejects eight with
  `42809`. Reversing the input declaration list preserves all 128
  results. The [driver](../../../../scripts/check_visible_scalar_paths_cli.py)
  also checks eight cases that still require additional evidence.

These checks have separate input populations. Their counts should
not be added to the three existing test sets.

## Contract and limits

The [stock inventory](../../../../SQLean/VisibleScalar/Stock.lean)
uses the pinned PostgreSQL 16.15 declarations. The [lookup proof](../../../../SQLean/VisibleScalar/Lookup.lean)
checks the full argument type vector after removing type modifiers.
It proves uniqueness of the choice and excludes an earlier exact match.
An earlier coercible declaration does not hide a later exact match.
The [query checker](../../../../SQLean/VisibleScalar/Checker.lean)
derives argument types and collations, reconstructs the query and checks
the surrounding expression against the chosen result. The [body checker](../../../../SQLean/VisibleScalar/Body.lean)
links the body to its source and checks result assignment where required.
The `sqlean-pg16-visible-scalar-v0.1` report records the effective path,
kind, schema, input and result types, explicit marker and stock OID
where applicable.

This rule assumes a complete supplied registry of installed, qualified
signatures, stock types, operators, casts and collations, and no table
dependencies. Privileges and execution are external. With competing
declarations, unknown literals, ranking among non-exact matches,
defaulted or variadic declarations, multiple call sites and queries
with table sources can still require more evidence. The explicit
VARIADIC marker on a fixed signature is handled separately from
expanding a variadic declaration.

The [upstream empty-schema replay](supplied-statements.json) retains
all 37,385 earlier decisions. No application routines are supplied in
that replay. The [verification record](verification.json) pins the
executable hashes, source changes, PostgreSQL revision and regression
checks. The samples measure coverage of those inputs only.

## Remaining caller-dependent checks

The [literal replay](literal-contexts.json) reuses the earlier input
inventory to compare the same 11,026 statement occurrences in a fresh
database and with an explicit empty table list. The outer decisions
are unchanged in both. Across the two profiles, 78 occurrences still
have at least one [deferred invocation stage](literal-contexts-stages.tsv)
without a caller. There are 146 such stage results across both profiles,
including 80 for dynamic SQL and 57 for polymorphic calls. Supplying
specific arguments, dynamic commands, domain or row facts gives
[145 caller contexts](supplied-invocations.json) for those occurrences.
Their 138 valid and seven invalid decisions are unchanged.

Separate [initial catalog](catalog-comparison.json) and
[additional statement](additional-comparison.json) tests retain the earlier
results on 2,801 typed inputs and 5,256 PostgreSQL-accepted inputs,
respectively. The sets can overlap. They exercise fixed catalog
assumptions and do not establish validity for arbitrary databases.

A concrete remaining gap is [JSON deletion and path extraction](json-key-calls.json).
Of 207 overload contexts, the [comparison driver](../../../../scripts/json_delete_overloads.py)
still reports `function_signature` for 43 SELECT queries and 49 bodies.
Those registries include variadic declarations. For example, resolving
an application `jsonb_delete(jsonb, VARIADIC varchar[])` requires
distinguishing expanded arguments from an explicitly supplied array.
These 92 cases belong to a separate test set.
