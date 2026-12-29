# PostgreSQL 16.15 catalog lookups and privileges

The local parser `8413eb87` decides **37,061 of 37,385** upstream
statements accepted by PostgreSQL (99.1%) when given an explicit empty
table list. It resolves 371 of the [previous checkpoint's](../2026-12-27-window-and-catalog/README.md)
695 deferred statements.

| Upstream statements | Previous parser `5cc57dde` | Current parser `8413eb87` | Change |
| --- | ---: | ---: | ---: |
| Valid | 15,662 | 15,786 | +124 |
| Invalid | 21,028 | 21,275 | +247 |
| Deferred | 695 | 324 | −371 |
| Decided | 36,690 | 37,061 | +371 |

The [comparison](supplied-statements.json) checks each SQL text separately
with `--postgres-typed` and `{"tables":[]}`. All 37,014 other inputs kept
their status, first diagnostic, result columns and collations. Read
`externalConditions` to see the catalog and session assumptions for each
new decision. For example, the default event trigger edit assumes an
installed trigger with a particular function, event and firing mode.
The same command can fail in a fresh database.

With no schema argument the fresh database still yields 9,570 valid
and 27,815 invalid. On the 371 changed statements alone that context
gives 82 successes and 289 failures.

## Native evidence

The upstream counts are distinct statements. The generated column covers
a separate population. Each rule has a PostgreSQL 16.15 comparison for
the original and canonical SQL in a disposable cluster.

| Rule | Upstream valid | Upstream invalid | Generated | Results |
| --- | ---: | ---: | ---: | --- |
| [System catalogs and views](../../../system-sources.md) | 51 | 15 | 0 | [Range descriptors](system-sources.json) |
| [Table functions](../../../table-source-lookup.md) | 2 | 101 | 0 | [Calls and output types](table-source-lookup.json) |
| [Privileges and ownership](../../../privilege-lookup.md) | 6 | 83 | 51 | [Role and object checks](privilege-lookup.json) |
| [Event triggers](../../../event-registration.md) | 22 | 1 | 4 | [Registrations and edits](event-registration.json) |
| [Routine attributes](../../../routine-attributes.md) | 20 | 2 | 48 | [Function identities and attributes](routine-attributes.json) |
| [Cluster commands](../../../cluster-lookup.md) | 11 | 31 | 34 | [Databases, tablespaces and libraries](cluster-lookup.json) |
| [Session settings](../../../session-lookup.md) | 12 | 14 | 33 | [Settings, warnings and errors](session-lookup.json) |

The system catalog replay compares 315 attributes of 17 system relations.
The table function replay also checks cases outside the original corpus.
For example, in `SELECT * FROM f1(ROW(1,2))`, the identifier selects the
first anonymous row field. PostgreSQL returns an integer column. Both
the fresh and compact checks now recognize this projection. Controls
also cover Boolean and bigint columns, unknown literals and an absent
field.

The [generated script comparison](generated-scripts.json) replays 6,204
nonempty accepted scripts with empty table and raw variable lists.
It resolves 20 as valid and 150 as invalid, leaving 1,732 valid, 4,062
invalid and 410 deferred. Three additional accepted scripts are empty.
The [production-pair report](production-pairs.json) covers 18,429 probes
across six modes.

## Embedded languages

The SQL change is the definition of `wrap_do_analyze`. Its body uses
`do_analyze()` in FROM. With no visible function by that name, creation
fails with `42883`. The [signature tests](../../../../scripts/check_sql_signature_obligations_cli.py)
also check the counterpart with a registered function. The counts below
are by occurrence and overlap the upstream statements. The PL/pgSQL
population excludes two psql templates.

| Context and population | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| Explicit empty table list, 434 SQL bodies | 290 | 117 | 27 |
| Fresh database, 434 SQL bodies | 163 | 181 | 90 |
| Explicit empty table list, 585 PL/pgSQL programs | 232 | 168 | 185 |
| Fresh database, 585 PL/pgSQL programs | 311 | 226 | 48 |

## Remaining work

The [324 deferred upstream statements](remaining-by-node.tsv) include
109 SELECTs, 64 `DefineStmt` inputs, 28 CREATE SCHEMA commands, 25 routine
definitions and 24 CREATE TABLE AS commands. The largest SELECT groups
are 45 routine signature checks and 31 casts.

The [statement index](remaining-statements.tsv) identifies the first
occurrence of every deferred input across 90 [vendored source files](../../../../fixtures/statement_families/sources/postgres).
Each row records the diagnostic, one-based line, zero-based character
offsets and SHA-256 of the original SQL. The end offset is exclusive.
Across all statement kinds, 65 first diagnostics concern function
signatures and 36 concern casts.

For comparison, `freshStatus` and `freshDiagnostic` show how the checker
classifies the same 324 inputs under the fresh database assumptions.
There are 95 successes and 229 failures in that context. All 324
remain deferred with an explicit empty table list.

The pinned PostgreSQL source is
`f0595c3d839debdb140903621c1b44a4f4d86256`. Of 37,807 distinct upstream
inputs, all 37,385 accepted by PostgreSQL have typed trees. There are
zero canonical differences among the comparable native trees.
Accepted generated examples exercise 3,200 of 3,283 source-reachable
grammar productions. Upstream examples and controls raise that to 3,273.
These are observed counts. Arbitrary syntax, catalogs and embedded programs
remain outside the scope of this corpus comparison.

## Local verification

The warning-as-error build, both Lean suites, the trust audit, 1,577
Python tests, 89 fixture and review checks, and 110 integration checks
passed. Two tests initially expected deferrals for newly resolved
privileges and a SQL body call. Both passed after their assertions
were updated to check the new decisions. The verification record
retains the earlier attempts. The fresh database comparison with
the December 11 baseline replayed 21,247 inputs. Repeating the
explicit table list audit produced a byte-identical report.

Cleanup removed 16,102 ignored Lean intermediates (2,665,304,031 bytes).
The follow-up scan found zero. All four retained executables matched
their recorded hashes. The retained parser passed 252 smoke checks
and reproduced the decisions on all 371 changed statements in their
original and canonical spellings.

## Reproduction

The [verification record](verification.json) identifies the binaries,
local source inputs, test scripts and evidence files. The source includes
changes relative to the listed base commit. To repeat the comparison,
set `BASELINE` to the previous executable and `VENDORED_REPORT` to the
[current vendored statement report](../../../../scripts/check_vendored_postgresql_cli.py).

```sh
python3 scripts/audit_supplied_statements.py \
  --binary .lake/build/bin/sqlean --baseline "$BASELINE" \
  --vendored-report "$VENDORED_REPORT" --report-json .lake/statement-replay.json
```

Each of the seven native comparison scripts accepts `--binary`,
`--local-bin` and `--report-json`. Use `--binary "$BASELINE" --baseline`
to compare the earlier deferred reports against the same native observations.
