# SELECT analysis with nine supplied regression tables

The [query replay](regression-tables.json) checks **557 distinct SQL texts**
from PostgreSQL 16.15 under two different catalog assumptions. There are
555 distinct canonical spellings. The two rows below use the same SQL.
They must be read separately.

| Supplied metadata | Earlier decisions retained | New valid | New invalid | Current valid | Current invalid | Still unsupported |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Nine table descriptors | 388 | 55 | 16 | 417 | 42 | 98 |
| Same tables and an empty user routine registry | 344 | 94 | 61 | 416 | 83 | 58 |

The first row goes from 388 to **459 decisions** (82.4%). The second
goes from 344 to **499 decisions** (89.6%). There are 69 newly decided
texts common to the two rows. Neither percentage estimates coverage of
all PostgreSQL syntax, all static semantics or function bodies.

## What the checker establishes

* A joined table alias hides both child qualifiers. The column list
  renames the visible prefix after merging USING columns. An alias list
  wider than the result fails with `42P10`.
* A set-returning target can sort by a projected name or a source
  expression. Sorting preserves the projected row and precedes pagination
  in the parameter-use judgment.
* A whole-row variable must survive column shadowing. The checker binds
  the underlying row type for integral record input, checks lateral
  sampling arguments and rejects forbidden right and full join references.
* Aggregate arguments and FILTER references determine the owning query
  level. The checker distinguishes illegal nesting from legal aggregates
  used in window functions. Grouping expressions track omitted keys and
  their possible nulls through GROUPING SETS, ROLLUP and CUBE.
* An explicit registry on the public search path permits 43 missing-call
  judgments with `42883`. The checker rules out stock routines, visible
  user routines, conversions and applicable attributes before concluding
  absence. It also checks earlier operands. Merely supplying tables leaves
  those calls unresolved. A verified empty registry can reuse table-only
  rules when the decoded descriptors are identical.

## Examples

Use the `schema` object in the [previous table inventory](../2026-12-29-installed-targets/pending-tables.json)
with `--assurance contract --schema tables.json`. Each example was checked
individually under both inventories.

| SQL | Result |
| --- | --- |
| `SELECT row_to_json(i) FROM int8_tbl i(x,y)` | Valid, returns JSON |
| `SELECT * FROM int8_tbl i WHERE i IN (ROW(123,456)::int8_tbl,'(7,8)')` | Valid, two bigint fields |
| `SELECT * FROM (int8_tbl a CROSS JOIN int4_tbl b) j(x,y,z,w)` | Invalid, `42P10` |
| `SELECT SUM(COUNT(f1)) OVER () FROM int4_tbl WHERE f1=42` | Valid, returns numeric |
| `SELECT max(min(unique1)) FROM tenk1` | Invalid, `42803` |
| `SELECT length(stringu1) FROM tenk1 GROUP BY length(stringu1)` | Valid, returns integer |
| `SELECT generate_series(1,10), unique1 FROM tenk1 ORDER BY unique2 LIMIT 7` | Valid, two integer fields |
| `SELECT balk(hundred) FROM tenk1` | Unsupported with tables alone, invalid with `42883` under the empty registry |

For the second inventory add `"routineRegistry":{"searchPath":["public"],"definitions":[]}`
alongside `tables`. Both inventories assume stock PostgreSQL 16.15 types,
casts, operators and built-in functions unless a more specific profile
states further conditions. PostgreSQL supplies no test-only functions or
sequences in this replay.

## Reproduction and evidence

The [driver](../../../../scripts/check_regression_tables_cli.py) starts with
37,385 raw-parser-accepted SQL texts from the vendored regression sources.
It keeps SelectStmt texts containing a case-insensitive whole-word match
for any of `tenk1`, `tenk2`, `onek`, `onek2`, `int8_tbl`, `int4_tbl`,
`int2_tbl`, `text_tbl` and `float8_tbl`. This text filter includes matches
in strings and comments. The supplied tables are ordinary tables with
nullable columns. The [empty table comparison](supplied-statements.json)
is a separate measurement.

The driver creates the nine tables in an isolated cluster. It runs Parse
and Describe on source and canonical SQL, without executing the SELECTs.
PostgreSQL returns 462 descriptions and 95 errors for each spelling.
Every valid contract must match all column labels, type OIDs and type
modifiers. Invalid contracts must match the SQLSTATE or its documented
diagnostic category. For example, the existing `column_binding` diagnostic
covers both unknown and ambiguous columns. Describe cannot establish
nullability, row values or whether evaluation succeeds.

Both spellings must yield the same AST and static report under each
inventory. For every new decision the driver also checks both spellings
through the contract and checked interfaces. Two newly accepted join
projections (indices 177 and 203) use integer families on the checked
interface. Their contracts distinguish integer and bigint.

The [baseline](prior.json) pins the earlier deferred indices and the
hashes of the complete earlier reports and previously decided rows. Local
verification also replayed the predecessor executable. The [query
replay](regression-tables.json) uses zero-based indices into the filtered
source order. Each index entry contains its position, first source path,
line, SQL digest and PostgreSQL state. Each inventory lists the resolved
indices and pairs the pending indices with their diagnostic codes in
order. Fifty-three statements defer under both inventories. The remaining
cases include lateral scopes, subquery correlation and catalog-dependent
lookups. Five texts are decided with tables alone and still defer when the
empty registry is present.

After generating the vendored report, run the integration gate from the
repository root.

```sh
python3 scripts/check_regression_tables_cli.py \
  --local-bin /usr/lib/postgresql/16/bin \
  --vendored-report .lake/postgresql-vendored-statements.json \
  --report-json .lake/regression-tables.json
```

The [verification record](verification.json) identifies the working tree,
binaries, checks and post-cleanup replays. The following controls are
separate from the 557 regression queries. Counts are local to each driver.

| Focused checks | Cases | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: | ---: |
| [Aggregate ownership](supplied-aggregate-levels.json) | 638 | 244 | 381 | 13 |
| [Grouping expressions](supplied-group-expressions.json) | 48 | 23 | 0 | 25 |
| [Window expressions](supplied-window-expressions.json) | 39 | 20 | 2 | 17 |
| [Joins, rows and set-returning targets](supplied-relation.json) | 79 | 38 | 20 | 21 |
| [Routine absence and competing bindings](supplied-absent-call.json) | 103 | 4 | 42 | 57 |

The controls preserve deliberate boundaries. For example, two untyped
record strings can pass native analysis while the contract defers and
the expanded checker rejects. For four older SUM(bigint) controls the
expanded checker reports an integer family where the contract and
PostgreSQL give numeric. Neither limitation counts as a new decision.
