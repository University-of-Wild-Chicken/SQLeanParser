# PostgreSQL 16.15 queries, maintenance and embedded commands

The local parser `6563ebb8` decides **36,402 of 37,385** PostgreSQL-accepted
statements (97.4%) with an explicit empty table list. It resolves 193 of the
[previous parser's](../2026-12-27-utility-checks/README.md) 1,176 deferred
cases. Of these, 162 are valid and 31 invalid under the reported assumptions.

## How to interpret a decision

The [upstream comparison](supplied-statements.json) supplies `{"tables":[]}`
to `--postgres-typed` for each statement separately. The checker may require
additional assumptions about installed functions, system objects, session
state or privileges. Each new report includes those conditions. For example,
a prepared query that exists in the displayed registry can produce a table.
The same command can fail with `26000` in a fresh session.

| Upstream statements | Previous parser `1139ef8b` | Current parser `6563ebb8` | Change |
| --- | ---: | ---: | ---: |
| Valid | 15,393 | 15,555 | +162 |
| Invalid | 20,816 | 20,847 | +31 |
| Deferred | 1,176 | 983 | −193 |
| Decided | 36,209 | 36,402 | +193 |

The other 37,192 statements kept the same status, first diagnostic,
output columns and collations. The [983 deferred statements](remaining-by-node.tsv)
include 253 SELECTs, 89 EXPLAIN statements and 64 `DefineStmt` inputs.
The largest individual groups are 51 SELECTs requiring a system catalog
snapshot, 45 requiring function signatures and 40 EXPLAIN statements
with window queries.

Omitting the schema selects the independent fresh-database check.
It still reports 9,570 valid and 27,815 invalid. On the 193 changed
statements alone that context gives 58 successes and 135 failures.

## What changed

Each record links the input, canonical spelling, static report and
PostgreSQL observation. The checks use PostgreSQL 16.15 in private
clusters. SELECT analysis uses Parse and Describe. The catalog tests
observe state changes under the assumptions of the corresponding rule.

| Rule and contract | Valid | Invalid | Generated cases | Evidence |
| --- | ---: | ---: | ---: | --- |
| [Scalar operands](../../../scalar-operands.md) | 63 | 8 | 0 | [62 SELECTs and 9 views](scalar-operands.json) |
| [Maintenance](../../../catalog-maintenance.md) | 35 | 17 | 9 | [51 direct commands and one SQL function](catalog-maintenance.json) |
| [Schema moves and dependencies](../../../move-transitions.md) | 43 | 3 | 45 | [Namespace and dependency rows](move-transitions.json) |
| [Prepared table sources](../../../prepared-projection.md) | 12 | 1 | 22 | [Placement, columns and rows](prepared-projection.json) |
| [Inline PL/pgSQL](../../../inline-catalog.md) | 9 | 2 | 0 | [Command results](inline-catalog.json) |

The [generated comparison](generated-scripts.json) separately checks
6,204 nonempty native-accepted scripts with empty table and raw variable
lists. It resolves 65 as valid and 11 as invalid, leaving 1,637 valid,
3,867 invalid and 700 unsupported. Three additional empty scripts have
no statement judgment. The full [production-pair replay](production-pairs.json)
covers 18,429 probes across six parser modes.

## Embedded languages

These counts are by occurrence and overlap the statement results.
SQL registration, first use and PL/pgSQL inline execution have different
failure points. In particular, a valid PL/pgSQL compilation can be
followed by a missing relation or role at execution.

| Context and population | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| Explicit empty table list, 434 SQL bodies | 290 | 116 | 28 |
| Fresh database, 434 SQL bodies | 163 | 181 | 90 |
| Explicit empty table list, 585 PL/pgSQL programs | 228 | 164 | 193 |
| Fresh database, 585 PL/pgSQL programs | 311 | 226 | 48 |

The new SQL case checks the SQL function `do_analyze()`. The PL/pgSQL cases
cover four server commands, four collations, one temporary table and
two first errors. The 585 programs exclude two psql templates.

## Scope and reproducibility

The pinned PostgreSQL source revision is
`f0595c3d839debdb140903621c1b44a4f4d86256`. Among 37,807 distinct
upstream inputs, all 37,385 accepted by PostgreSQL produced typed
trees, with zero accepted gaps and zero canonical differences in the
comparable native trees. Native-accepted generated witnesses exercise
3,200 of 3,283 source-reachable productions. Adding the upstream
examples and controls raises this to 3,273. These are observed
coverage counts. They leave open equivalence on arbitrary SQL, other
catalogs and further embedded language programs.

The [verification record](verification.json) identifies the four
executables, Lean inputs, integration scripts and evidence files.
The source state includes local changes on the listed base commit.
Two full comparisons against the preceding binary agreed byte for byte.
To repeat the comparison, set `BASELINE` to the preceding executable and
`VENDORED_REPORT` to the [vendored statement report](../../../../scripts/check_vendored_postgresql_cli.py).

```sh
python3 scripts/audit_supplied_statements.py \
  --binary .lake/build/bin/sqlean --baseline "$BASELINE" \
  --vendored-report "$VENDORED_REPORT" --report-json .lake/statement-replay.json
```

The five new comparison scripts accept `--binary`, `--local-bin` and
`--report-json`. Use `--baseline` with the preceding executable to
check its undecided reports and repeat the same native observations.

Both Lean suites, the trust audit, 1,577 Python tests, 89 fixture checks
and 107 focused integration suites passed locally. The verification record
keeps the earlier attempts for three suites whose expectations changed.
Cleanup removed 15,959 ignored Lean intermediates. A second scan found
none. The four executable hashes still matched, 252 smoke checks passed
and all 193 changed statements reproduced their results on both spellings.
