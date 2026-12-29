# Range and text-search input on PostgreSQL 16.15

All four pending examples from the [previous range and search test](../2026-12-28-declared-arrays/README.md#remaining-literal-inputs)
now have static rejections. Each error occurs during analysis, before the
query can produce rows.

| Expression | SQLSTATE | Reason |
|---|---|---|
| `'{,}'::int4multirange` | `22P02` | A comma needs a preceding range. |
| `int4range(1,5) @> '[-2147483648,2147483647]'` | `22003` | The exclusive successor of the upper bound exceeds int4. |
| `plainto_tsquery('english','foo bar') \|\| 'bad &'` | `42601` | The right operand ends with an operator. |
| `ts_lexize('"no_dict"','word')` | `42704` | The stock catalog has no dictionary by this name. |

## Comparison with the previous parser

The [two-binary replay](prior-verify.json) checks 6,564 distinct source
queries. Source and canonical SQL have the same typed AST and contract
on each executable. The table counts a source once. Each row holds both
for a fresh database and for the explicit empty schema `{"tables":[]}`.
PostgreSQL Parse and Describe supply the error code or result descriptor
for both spellings. All 328 previous decisions retained their full reports.

| Input family | Queries | Newly valid | Newly invalid | Unchanged |
|---|---:|---:|---:|---:|
| [Ranges and multiranges](range-literal.json) | 5,172 | 1,544 | 3,330 | 298 |
| [Text-search queries and vectors](tsquery-input.json) | 721 | 275 | 416 | 30 |
| [Search configurations and dictionaries](quoted-search-names.json) | 671 | 214 | 457 | 0 |
| **Total** | **6,564** | **2,033** | **4,203** | **328** |

The drivers also issue 848 direct CLI checks across both assurance levels,
spellings and catalog profiles. In particular, `--assurance checked`
now preserves the SQLSTATE of a malformed `tsquery` argument when an
explicit empty schema is supplied. The 671 registry tests keep their
previous deferrals under a separate supplied environment with a raw-mode
variable. That environment cannot assume the stock search path and objects.

## Rule boundaries

[RangeLiteral](../../../../SQLean/SelectContract/RangeLiteral.lean)
scans quoted and escaped endpoints, preserves the difference between an
omitted bound and an empty string, and checks complete members in order.
An equal pair with an open endpoint is empty before the discrete successor
check. The [endpoint rules](../../../../SQLean/SelectContract/LiteralInput.lean)
compare integers, significant decimal digits, infinities, dates and
microsecond timestamps. Finite `tstzrange` bounds need an explicit offset
or supported zone spelling. The range scanners follow PostgreSQL's
[range input](https://raw.githubusercontent.com/postgres/postgres/f0595c3d839debdb140903621c1b44a4f4d86256/src/backend/utils/adt/rangetypes.c)
and [multirange input](https://raw.githubusercontent.com/postgres/postgres/f0595c3d839debdb140903621c1b44a4f4d86256/src/backend/utils/adt/multirangetypes.c).

An [independent format audit](range-formats.json) compares 28,363 generated
casts per profile. PostgreSQL agreed on 2,509 valid results and 23,857
rejections. The report saves all 1,997 deferred inputs with their native
SQLSTATE. These comprise 815 numeric, 456 date and 726 timestamp or
timestamp-with-time-zone ranges and multiranges. For example, PostgreSQL
accepts `'[0.001,1_2]'::numrange`. The decimal endpoint reader still
defers that spelling. This stress sample can overlap the regression suite.

[TsQueryInput](../../../../SQLean/SelectContract/TsQueryInput.lean)
checks UTF8 lexeme lengths, positions, weights, escapes, phrase distances
and operator precedence. It defers locale-sensitive whitespace, inputs
over 8,192 bytes and cases beyond its structural bounds.
[SearchNames](../../../../SQLean/InitialCatalog/SearchNames.lean)
splits quoted identifiers and resolves database and schema qualifiers.
The registry analysis limits this path to 4,096 bytes.

The grammar and lexer retain the project's source pin. For input conversion
the oracle is the installed PostgreSQL 16.15 server. Its
[tsquery parser](https://raw.githubusercontent.com/postgres/postgres/REL_16_15/src/backend/utils/adt/tsquery.c)
and [vector parser](https://raw.githubusercontent.com/postgres/postgres/REL_16_15/src/backend/utils/adt/tsvector.c)
reject a 2,047-byte lexeme with `54000`. The query operator stack also
reports `XX000` at 33 consecutive negations. The pinned
[query source](https://raw.githubusercontent.com/postgres/postgres/f0595c3d839debdb140903621c1b44a4f4d86256/src/backend/utils/adt/tsquery.c)
and [vector source](https://raw.githubusercontent.com/postgres/postgres/f0595c3d839debdb140903621c1b44a4f4d86256/src/backend/utils/adt/tsvector.c)
differ at those boundaries. The tests preserve that distinction.

## Existing statements and routine bodies

The [main inventory](literal-contexts.json) retains the same decisions for
11,026 statements and all separately reported bodies. For one
[changed report](literal-contexts-changes.tsv), the parser checks the
`int4multirange` argument and then rejects the missing routine
`public.range_add_bounds` with the same `42883`. The
[catalog comparison](catalog-comparison.json) records two `tsquery`
calls whose rejections now come directly from literal conversion.
The [additional comparison](additional-comparison.json) also includes
a `daterange` argument to the same missing routine.

The [caller inventory](open-statements.json) still includes 77 routines
and one DO block that require invocation context. The
[supplied contexts](supplied-invocations.json) check 145 cases separately.
A registration decision does not determine the result of every invocation.

The [upstream comparison](supplied-statements.json) preserves all 37,385
decisions with an explicit empty schema. The fresh profile has different
catalog assumptions. The [verification manifest](verification.json) records
both counts, the SQL and PL/pgSQL gates and the exact executable hashes.

## Reproduction

Build the public parser and use the Python dependencies and PostgreSQL
16.15 headers from CI. Set `PG_BIN` to the PostgreSQL binary directory.
The three regression drivers pin earlier reports by digest. The optional
audit keeps the open range cases.

```bash
for group in range_literal tsquery_input quoted_search_names; do
  python3 "scripts/check_${group}_cli.py" --local-bin "$PG_BIN" \
    --report-json ".lake/${group//_/-}.json"
done
python3 scripts/check_range_search_cli.py --local-bin "$PG_BIN"
python3 scripts/audit_range_formats.py --local-bin "$PG_BIN" \
  --report-json .lake/range-formats.json
```

For the statement comparison, set `PRIOR` to the executable identified
by the [preceding manifest](../2026-12-28-declared-arrays/verification.json).
The reviewed script inventories are unchanged.

```bash
base=docs/corpus/typed-coverage-v0.37/2026-12-28-declared-arrays
python3 scripts/audit_cli_literal_contexts.py --local-bin "$PG_BIN" \
  --inventory "$base/literal-contexts.tsv" --prior-binary "$PRIOR" \
  --index .lake/literal-contexts.tsv --deferred .lake/literal-contexts-deferred.tsv \
  --stages .lake/literal-contexts-stages.tsv --changes .lake/literal-contexts-changes.tsv \
  --report-json .lake/literal-contexts.json
```
