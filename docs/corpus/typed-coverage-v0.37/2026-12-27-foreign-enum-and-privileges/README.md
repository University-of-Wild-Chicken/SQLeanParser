# PostgreSQL 16.15 foreign objects, enum labels and access privileges

The parser decides **29,672 of 37,385** accepted upstream statements
(79.4%) with an explicit empty table list. The [previous
parser](../2026-12-27-catalog-actions/README.md) deferred 373 of those
decisions. The new rules give 368 conditional actions and five reasons
why an operation cannot succeed.

## Static decisions with an empty table list

The [statement replay](supplied-statements.json) checks each distinct
accepted SQL string independently with `--postgres-typed` and
`{"tables":[]}`. It makes no assumption that earlier statements installed
the referenced objects.

| Result | Previous parser `0acbdffa` | Current parser `e0700151` | Change |
| --- | ---: | ---: | ---: |
| Valid, including conditional actions | 9,421 | 9,789 | +368 |
| Invalid | 19,878 | 19,883 | +5 |
| Deferred | 8,086 | 7,713 | −373 |
| Decided | 29,299 | 29,672 | +373 |

Every changed statement previously deferred. Status, first diagnostic
code, output columns and collations match on the other 37,012 inputs.
The [remaining 7,713](remaining-by-node.tsv) include 4,237 SELECT
statements. Their three most frequent first diagnostics concern table
function descriptors (1,199), function signatures (1,181) and cast
types (991).

## What the actions establish

| Native comparison | Conditional | Invalid | Still deferred |
| --- | ---: | ---: | ---: |
| [Routine, large object and parameter privileges](extended-acl-actions.json) | 121 | 4 | 0 |
| [Foreign server creation and alteration](server-actions.json) | 105 | 0 | 0 |
| [Enum creation and alteration](enum-actions.json) | 72 | 0 | 0 |
| [Foreign table creation](foreign-table-creation.json) | 70 | 1 | 15 |

The four checks run the original and canonical spellings against
PostgreSQL 16.15. A conditional action describes the result of a
successful binding. The full catalog checker still checks the supplied
inventory, privileges and other prerequisites.

* [Privileges](../../../extended-acl-actions.md) cover 84 routine commands,
  28 parameter commands and 13 large object commands. Three USAGE
  requests on routines and one INSERT on a large object fail with
  `0LP01` once lookups succeed. Every conditional edit succeeds in at
  least one of three test catalogs. Delegated grants remain outside
  the direct owner model.
* [Foreign servers](../../../server-actions.md) cover 44 CREATE and
  61 ALTER statements. The checker distinguishes an omitted version from
  an explicit `VERSION NULL`. A separate control verifies that a wrapper
  owner who revoked their own USAGE needs that privilege restored to
  create a server as an ordinary user.
* [Enum actions](../../../enum-prerequisites.md) cover 24 CREATE and 48
  ALTER statements. Across 233 setups, PostgreSQL returned 74 successes,
  48 missing types, 70 duplicates and 41 missing neighbors or old labels.
  The checks compare label order after insertions and renames.
* [Foreign tables](../../../foreign-table-creation.md) cover 70 local
  layouts with a wrapper that has no validator. The full state checker
  also reproduces the 39 supported layouts under `postgres_fdw`. No
  foreign connection is opened. One declaration has an unencodable
  option key. Boundary controls cover the 63-byte limit on table and
  column keys. The 15 remaining declarations include other types,
  generated columns and CHECK constraints. Twelve succeeded with a
  bare wrapper and three failed with `42704`.

## Fresh database and routine bodies

The same 373 statements give **33 valid and 340 invalid** results in
the fresh catalog. PostgreSQL reports 255 missing objects (`42704`),
66 missing routines (`42883`), 18 missing schemas (`3F000`) and one
invalid name (`42602`). Lookup can fail before checking a requested
privilege or validating an option. Across all 37,385 accepted inputs,
the initial catalog still gives 9,570 valid and 27,815 invalid results.

The initial-catalog body checks are independent of this statement
comparison. The 434 SQL definitions give 163 valid, 181 invalid and
90 deferred results. The 585 PL/pgSQL definitions and DO blocks give
311 valid, 226 invalid and 48 deferred results. All per-definition
results match the [previous index](../2026-12-27-search-and-privileges/definition-replay.tsv).

## Generated grammar probes

The [production pair replay](production-pairs.json) checks 18,429 inputs
across six modes. With empty table and raw variable lists, the 6,204
accepted nonempty scripts yield 952 valid, 3,624 invalid and 1,628
deferred results. The 70 additional decisions cover 37 privilege
commands, 23 server commands, eight enum commands and two foreign table
declarations. The initial-catalog counts are unchanged. Generated inputs
are counted separately from upstream SQL.

Generated witnesses exercised 3,283 source-reachable productions.
Accepted typed witnesses covered 3,200 of them. Adding upstream SQL
and targeted controls brought the total to 3,273, with ten exclusions
tracked separately. This measures individual productions. Longer
combinations and additional language bodies remain open.

## Verification

The upstream replay used PostgreSQL 16.15 at commit
`f0595c3d839debdb140903621c1b44a4f4d86256`. It covered 37,807 distinct
statements from 286 files. All 37,385 accepted statements produced
typed trees and rendered SQL that PostgreSQL accepted. A separate
comparison found 34,147 equal native raw trees. The full per-input
results for that replay were unchanged.

The [verification record](verification.json) gives the executable,
source and report hashes for this local checkpoint. The warning-as-error
build, both Lean suites, compiled trust audit, 1,577 Python tests,
89 fixture and review checks and 50 focused integration checks passed.
An independent replay with both executables reproduced the static
comparison byte for byte. This checkpoint covers local verification.
It does not record a hosted CI run.

After the cleanup scan found zero Lean intermediates, the four
executables retained their verified hashes. Another 252 initial-catalog
smoke checks passed. The checker also reproduced the decisions on 388
source and canonical pairs across the four groups, including all 15
retained deferrals.

## Reproduction

Set `PG_BIN` to the PostgreSQL 16.15 binary directory and `PRIOR` to
the executable from the preceding checkpoint.

```sh
python3 scripts/check_vendored_postgresql_cli.py --local-bin "$PG_BIN" \
  --report-json .lake/postgresql-vendored-statements.json --require-complete
python3 scripts/audit_supplied_statements.py --binary .lake/build/bin/sqlean \
  --baseline "$PRIOR" --vendored-report .lake/postgresql-vendored-statements.json \
  --report-json .lake/supplied-statements.json
```

Each of the four focused checks accepts `--local-bin`, `--binary` and
`--report-json`. Add `--baseline` when checking the previous executable.
