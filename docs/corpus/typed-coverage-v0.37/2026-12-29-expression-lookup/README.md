# Nested scalar calls in queries and routine bodies

SQLean now decides **203,072 previously unsupported contexts** under two
routine search paths. PostgreSQL 16.15 accepts 202,917 of them and rejects
155. The typed syntax was already available. The new evidence covers
which overload each call selects, how its type affects the surrounding
expression and which error PostgreSQL reports first.

## How an inner call changes the query

The [application registry](boundaries.json) includes
`public.abs(integer) RETURNS boolean` and
`public.power(boolean, integer) RETURNS integer`. With the supplied path
`["public"]`, PostgreSQL implicitly searches `pg_catalog` first.
With `["public", "pg_catalog"]` it searches the application schema first.

| Query | System first | Application first |
| --- | --- | --- |
| `SELECT power(abs(1), 2) AS v` | double precision | integer |
| `SELECT abs(x) AS v FROM (VALUES (1)) AS source(x)` | integer | boolean |
| `SELECT abs(1) AS v WHERE abs(1)` | `42804` | boolean |
| `SELECT abs(1) AS v, abs(2) AS v ORDER BY v` | `42702` | `42702` |
| `SELECT abs(1) AS v, abs(1) AS v ORDER BY v` | two integers | two booleans |

In the first query, the system `abs` returns an integer and the outer
call selects `pg_catalog.power(double precision, double precision)`.
Giving `public` priority changes the inner result to boolean and selects
the application overload of `power`. In the last two queries, resolving
`v` requires comparing the original expressions. Their return types alone
cannot distinguish an ambiguous label from a repeated target.

The [ten earlier deferrals](../2026-12-29-implicit-lookup/next.json)
now give [seven successes and three errors](boundaries.json) on the
original application-first path. They are included in the query tests
below. The [name checks](namespace.json) show seven rejections and two
open cases from the table tests on that path.

## Cases and outcomes

A context consists of source SQL, application definitions, table metadata
and a search path. The [population inventory](population.json) identifies
101,566 different source strings and 101,568 input combinations before
varying the path. The same SQL can be checked with different declarations.
Rendering canonical SQL and checking both assurance levels do not add
contexts.

| Population | Contexts | Newly valid | Newly rejected | Retained valid | Still deferred |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Queries and literal VALUES](visible-expressions.json) | 110 | 63 | 37 | 10 | 0 |
| [Queries over a supplied table](visible-table-expressions.json) | 116 | 84 | 28 | 0 | 4 |
| [Expressions in ten forms](visible-expression-bodies.json) | 280 | 140 | 90 | 50 | 0 |
| [Generated nested calls](trees-all.json) | 202,630 | 202,630 | 0 | 0 | 0 |
| Total | 203,136 | 202,917 | 155 | 60 | 4 |

The three new CI tests cover 506 contexts. They compare both spellings
with PostgreSQL and the typed parser, then request the direct contract
at both assurance levels. The 155 rejections comprise 99 bad literal
conversions (`22P02`), 23 type mismatches (`42804`), 15 unresolved
operators (`42883`), ten missing columns (`42703`), four missing relations
or qualifiers (`42P01`) and four ambiguous output labels (`42702`).

* The [query test](../../../../scripts/check_visible_expressions_cli.py)
  checks 55 queries, including nested calls, repeated targets, predicates,
  `CASE`, `COALESCE` and ordering. When analysis stops, the report contains
  only the bindings reached through the first error.
* The [table test](../../../../scripts/check_visible_table_expressions_cli.py)
  checks 58 queries against `public.measurements(i integer, flag boolean,
  label text, n smallint)`. It includes renamed columns, qualified and
  unqualified references, filters and sort expressions.
* The [body test](../../../../scripts/check_visible_expression_bodies_cli.py)
  checks 14 expressions in ten forms. Its 230 new decisions comprise 23
  standalone queries and **207 body judgments**. Of the latter, 138
  concern SQL functions or procedures, 46 concern PL/pgSQL functions or
  procedures and 23 concern inline `DO` blocks. PostgreSQL accepts 126
  bodies and rejects 81 at the tested stage.

For instance, the literal in `CASE WHEN true THEN length(1) ELSE abs('bad') END`
causes `22P02` during analysis even though execution would never take
that branch. The test checks SQL bodies at definition time, PL/pgSQL
expressions on first use and `DO` blocks inline. The body test supplies
its own registry, where `public.power(boolean,integer)` returns double
precision. PL/pgSQL registration with only a signature registry still
requires `plpgsql.creation_catalog`.

## Generated nested calls

The [local replay](../../../../scripts/audit_visible_expression_trees.py)
starts with 989 fixed system signatures. Of the 1,631 input positions
in 722 multi-argument functions, 1,616 positions in 715 functions accept
the exact result type of at least one function with arguments. There
are 954 eligible inner functions. Each of the 99,886 compatible triples
of outer function OID, argument position and inner function OID occurs
once. Another 714 queries combine sibling calls and 715 reach depth
three. Other arguments are typed nulls.

Each query gets an application declaration for each signature it uses.
Inner declarations keep the system return type. The outer declaration
changes the return type in 100,770 queries. The remaining queries also
use that signature internally. PostgreSQL analyzes temporary views
without executing the expressions. The test reads the stored view rules
and compares function identities, input types, binding order, inferred
column names, output OIDs and collations. Each path covers 205,147 call
occurrences. All 101,315 queries per path previously deferred and now
match. The smaller sample is included once in these totals.

## Static rules and limits

The [invocation judgment](../../../../SQLean/VisibleScalar/Checker.lean)
checks typed arguments in the input scope. The
[composition proof](../../../../SQLean/VisibleScalar/Composition.lean)
checks children before parents, then checks the targets, filter and
optional sort key in order. It substitutes a typed null for a resolved
call only when a separate derivation recovers the same type, nullability
and collation. It preserves the original output names for sorting.
The CLI exposes the ordered bindings as `visibleRoutines`.

These rules assume a complete application registry, the supplied table
catalog and PostgreSQL 16.15 system objects. They cover scalar targets
with no source, a literal `VALUES` source or one ordinary table, with
at most one sort key. Joins in this setting, arbitrary variables,
general polymorphic inference and named arguments remain open.
Privileges, side effects and successful execution are external conditions.

The four deferred table contexts illustrate why a missing field needs
extra checking. PostgreSQL rejects `abs(m.abs)` with `42703` but accepts
`lower(m.to_json::text)` by applying `to_json` to the entire row.
A [separate audit](row-notation.json) tries every one of 2,694 system
routine names in `SELECT lower(m."<name>"::text) AS v FROM measurements AS m`.
On each path, PostgreSQL accepts 31, reports a missing column for 2,654
and reports a wrong object type (`42809`) for nine. SQLean defers all
5,388 contexts in that audit. These separate measurements are excluded
from the totals above.

The [audit driver](../../../../scripts/audit_visible_row_notation.py)
examines all 3,286 stock routines, including aggregates and window
functions. For this fresh table, 40 names have a candidate taking a
record or an applicable polymorphic input. View rules confirm that 24
functions and seven ordinary aggregates receive the entire row on each
path. Four window functions and five ordered-set or hypothetical-set
aggregates account for the nine errors of type `42809`. A general rule
also needs to check the application's overloads and casts before
certifying a missing field.

## Reproduction and regression checks

To check the counts offline, run the [population check](../../../../scripts/check_visible_expression_population.py).
It reconstructs the inputs, checks their hashes against all four reports,
rejects duplicates and compares the generated pairs with the signature inventory.

```sh
python3 scripts/check_visible_expression_population.py \
  --reports docs/corpus/typed-coverage-v0.37/2026-12-29-expression-lookup
```

For a live replay, use a local PostgreSQL 16.15 installation and the
[previous executable](../2026-12-29-implicit-lookup/verification.json)
identified by `priorBinarySha256` in the current [verification report](verification.json).

```sh
python3 scripts/audit_visible_expression_trees.py \
  --binary .lake/build/bin/sqlean --prior-binary "$PREVIOUS_SQLEAN" \
  --local-bin "$PG_BIN" --all-pairs --require-decisions \
  --report-json .lake/trees-all.json
python3 scripts/audit_visible_row_notation.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" \
  --report-json .lake/row-notation.json
```

The [supplied empty table list](supplied-statements.json) preserves all
37,385 upstream decisions, with 15,881 valid and 21,504 invalid.
The separate fresh database profile preserves 9,570 valid and 27,815
invalid decisions for those inputs. The [implicit cast replay](all-implicit.json)
rechecks the previous 63,856 contexts. Its counts and those of the
[previous CI tests](../2026-12-29-implicit-lookup/README.md) are excluded
from the new decisions.
