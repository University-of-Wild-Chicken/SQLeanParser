# Fixed scalar calls in PostgreSQL 16.15

The [paired replay](transitions.json) compares 13,967 distinct programs
on two parser binaries. It checks the original and canonical SQL in
a fresh stock catalog and again with an explicit empty table list.
Both profiles produced the same transitions. Each row counts a program
once per profile, regardless of how many suites exercise it.

| Previously deferred check | Valid | Invalid | Total |
| --- | ---: | ---: | ---: |
| Statement, including SQL routines and DO | 7,984 | 449 | 8,433 |
| PL/pgSQL function or procedure body | 3,108 | 152 | 3,260 |
| **Combined** | **11,092** | **601** | **11,693** |

All 11,693 deferrals in this sample now have decisions. The new
rejections comprise 443 missing overloads (`42883`), 32 ambiguous calls
(`42725`), 103 malformed inputs (`22P02`) and 23 numeric overflows
(`22003`). For a PL/pgSQL routine the replay checks the body separately
and requires its registration report to stay unchanged. For DO it
preserves the inline compilation result. Every original AST and canonical
rendering matched the previous parser.

## Why a fixed function can accept VARIADIC

PostgreSQL suppresses variadic expansion during lookup when the call
supplies the keyword explicitly. Fixed signatures remain eligible.
For example, `SELECT pg_catalog.left('abc', VARIADIC 2)` selects
`left(text, integer)`. SQLean resolves the overload before converting
unknown literals. It also checks the argument limit and whether a
caller-defined routine can change the binding.

The [initial screen](fixed-scalar-calls.json) now accepts the 192
previously deferred calls and retains 192 ordinary calls. Separate
controls cover 379 overload contexts, including 282 embedded bodies,
and 20 calls at 100 or 101 arguments.

| Suite | Source programs | Scope of the PostgreSQL checks |
| --- | ---: | --- |
| [Initial screen](fixed-scalar-calls.json) | 384 | 24 names, ordinary and explicit VARIADIC |
| [Text](fixed-text-variadic.json) | 2,480 | 21 names, 56 declarations, 288 programs shared with the initial screen |
| [Numeric](fixed-numeric-variadic.json) | 1,920 | 17 names, 41 signatures including both network types of `trunc` |
| [Generated catalog](catalog-variadic.json) | 9,471 | 736 names, 869 fixed signatures with at least one argument |

The first three suites use SELECT, quoted SQL functions and procedures,
SQL RETURN, SQL BEGIN ATOMIC procedures, PL/pgSQL functions and
procedures, and DO. They exercise safe calls in a private PostgreSQL
cluster and distinguish a runtime error from an invalid statement.

The generated catalog suite checks 1,353 expressions in seven contexts,
omitting DO. For each spelling it checks 1,353 temporary view definitions
and 8,118 routine registrations with body checking enabled. It inspects
the function OID in the view rewrite tree, result type, type modifier and
collation. It never reads the views or invokes those routines. The
standalone expression check provides evidence for the corresponding
PL/pgSQL expression. Registration alone cannot establish runtime behavior.

## Changes to previously decided programs

Of the remaining 2,274 programs, 1,893 retained identical static reports
and 13 retained the same decision with different evidence. Another 328
generic rejections gained a precise SQLSTATE. One overload family
accounts for the remaining 40 changes.

* `trunc(NULL)` and `trunc('1')` are ambiguous between numeric and
  network types. Sixteen previous acceptances now report `42725`.
* `trunc('bad')` is ambiguous before conversion. Eight reports changed
  from `22P02` to `42725`.
* `trunc(NULL::macaddr)` and `trunc(NULL::macaddr8)` now select the
  corresponding network overloads in 16 previously rejected programs.

The [upstream replay](supplied-statements.json) retained all 37,385
verdicts on PostgreSQL-accepted SQL slices. The only diagnostic change
was `select length(42);` in `text.sql`, which now reports `42883` in
both catalog profiles. The [catalog comparison](catalog-comparison.json)
checks six similar refinements. The [additional inventory](additional-comparison.json)
retained every report in both profiles.

## Remaining work and reproduction

A separate [coercion screen](coercion-screen.json) exercises 192 programs
with implicit argument conversions or contextual literals. PostgreSQL
accepts them all. SQLean accepts 32 and defers 160 per profile, including
96 explicit VARIADIC forms and 64 ordinary forms. For example, the parser
still defers `SELECT pg_catalog.sin(VARIADIC 1)`. The generated signature
table can establish exact matches and preferred text bindings. Missing
entries alone cannot establish that every other overload fails.
These samples do not measure a percentage of the PostgreSQL language.

The [local verification record](verification.json) identifies the two
executables, PostgreSQL source pin, Lean inputs, integration drivers
and reports. With the current and previous binaries available, run
the following from the repository root in the PostgreSQL test environment.

```sh
for suite in fixed_scalar_calls fixed_text_variadic fixed_numeric_variadic catalog_variadic
do
  python3 "scripts/check_${suite}_cli.py" --binary "$CURRENT" --local-bin "$PG_BIN" \
    --report-json "$suite.json"
done
python3 scripts/audit_scalar_variadic_transitions.py --binary "$CURRENT" \
  --prior-binary "$PRIOR" --report-json transitions.json
python3 scripts/audit_scalar_coercion_calls.py --binary "$CURRENT" \
  --local-bin "$PG_BIN" --report-json coercion-screen.json
```

The text, numeric and generated catalog drivers also take
`--prior-binary "$PRIOR"` to repeat their historical comparisons directly.
