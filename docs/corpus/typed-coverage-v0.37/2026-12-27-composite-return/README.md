# PostgreSQL 16.15 composite return checks

The default PL/pgSQL report for parser `4f6e773f` now judges 18 more
bodies under explicit installation and call conditions. All 18 original
CREATE statements still fail with `42704` in the fresh database. The new
[Lean certificate](../../../../SQLean/PLpgSQL/CompositeReturn.lean)
checks registration and compilation of the **unchanged source** in a
second environment with the indicated standalone public composite.

## Source replay

Each occurrence is counted once. The original and canonical spellings
are checked separately. In the default report a conditional result
counts as a decision under the stated premises. The explicit profile
uses `{"tables":[]}` and its own assumptions about supplied types.

| PL/pgSQL profile | Valid | Invalid | Unsupported | Total |
| --- | ---: | ---: | ---: | ---: |
| [Previous default](../2026-12-27-signature-entry/README.md) | 314 | 226 | 45 | 585 |
| Current default | 319 | 239 | 27 | 585 |
| Explicit empty tables, both versions | 340 | 245 | 0 | 585 |

The [18 changed occurrences](upstream-entries.json) retain their
original registration failures, caller requirements and independent
body facts. The [27 remaining occurrences](initial-deferred.tsv) consist
of 17 functions with missing types, three with missing schemas and
seven inline blocks whose local types are unavailable at compilation.

| Execution after installation | Occurrences | Result |
| --- | ---: | --- |
| Construct the requested row or row set | 5 | `00000` |
| Open the standalone composite as a table | 8 | `42809` |
| Return incompatible fields or a scalar | 3 | `42804` |
| Resolve an absent mapping function | 1 | `42883` |
| Look up a missing sequence | 1 | `42P01` |

Two additional examples change identifiers, field names and the
returned value. They are separate from the 18 upstream occurrences.
The [prior observations](row-probe.json) and the
[new replay](plpgsql-composite-return.json) include actual descriptor
and function registrations, validator checks, stored body hashes,
argument values, returned cells and SQLSTATEs. For eleven upstream
functions a change to the supplied type, relation or dependency changes
the result. Ten excluded programs and five name controls remain
outside this rule. The [guide](../../../plpgsql-composite-return.md)
explains the distinction between a composite and a table.

## Line comments and integer fields

A variant of a row constructor exposed a lexer error. In this expression
the escapes show actual carriage return and line feed characters.

```text
ROW(1 -- note\r + 1\n, 'abc'::varchar)
```

The earlier typed parser consumed the addition as part of the comment.
PostgreSQL reads the addition and returns 2. The typed parser and raw
scanner now use the same definitions for whitespace and line breaks.
The [native replay](postgresql-comment-boundaries.json) checks six
comment boundaries in queries, SQL functions, PL/pgSQL scalar functions
and PL/pgSQL composite functions. It also checks form feed between
tokens, six quoted values and both sides of the int4 addition limit.
These tests are separate from the source counts.

## Other populations

The replay of 286 PostgreSQL files contains 37,807 distinct statements.
PostgreSQL accepts 37,385 and all of those have typed syntax. Their
initial decisions remain at 9,570 valid and 27,815 invalid. The
[explicit empty-table replay](supplied-statements.json) retains 15,881
valid and 21,504 invalid decisions. All 434 SQL body occurrences retain
their previous results, 253 valid and 181 invalid by default, 291 valid
and 143 invalid with explicit empty tables.

The fixed CLI sample has 9,067 inputs, 7,828 of them accepted. The 8,953
top-level decisions and 162 nested body decisions are unchanged. These
populations overlap with the source replay. They measure finite samples.
Complete coverage of all PostgreSQL programs and environments remains open.

## Reproduction

Install psycopg and PostgreSQL 16.15 and set `PG_BIN` to the server
binary directory. The source and catalog checks also require matching
server headers, `psql`, `cc`, Bison, Perl and the `hstore` and `seg`
extensions. Run the following from the repository root as a user who
can start a temporary PostgreSQL cluster.

```sh
lake -KwarningAsError=true build sqlean sqlean_pg_grammar sqlean_tests sqlean_scope_tests
python3 scripts/check_plpgsql_composite_return_cli.py --local-bin "$PG_BIN" --report-json .lake/plpgsql-composite-return.json
python3 scripts/check_postgresql_comment_boundaries_cli.py --local-bin "$PG_BIN" --report-json .lake/postgresql-comment-boundaries.json
python3 scripts/check_plpgsql_source_bodies.py --local-bin "$PG_BIN" --report-json .lake/plpgsql-source-bodies.json
python3 scripts/check_plpgsql_catalog_bodies_cli.py --local-bin "$PG_BIN" --plpgsql-report .lake/plpgsql-source-bodies.json --report-json .lake/plpgsql-catalog-bodies.json
```

Use `--baseline --binary /path/to/previous/sqlean` on the composite
return check to replay the earlier deferred results. The
[verification record](verification.json) identifies the executables
and sources and records test results, comparison counts and cleanup.
