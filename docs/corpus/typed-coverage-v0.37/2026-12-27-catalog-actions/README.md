# PostgreSQL 16.15 user mappings, catalog reads, composite types and locks

Parser `0acbdffa` decides **29,299 of 37,385** accepted upstream statements
(78.4%) with an explicit empty table list. The [preceding
parser](../2026-12-27-search-and-privileges/README.md) deferred 298 of
those decisions. The new answers describe which conditions must hold for
a particular read or action.

## Static decisions with an empty table list

The [statement replay](supplied-statements.json) checks each distinct
accepted SQL string independently with `--postgres-typed` and a schema
containing `{"tables":[]}`. The input to each statement is the same.

| Result | Previous parser `cdf49e1a` | Current parser `0acbdffa` | Change |
| --- | ---: | ---: | ---: |
| Valid, including conditional results | 9,123 | 9,421 | +298 |
| Invalid | 19,878 | 19,878 | 0 |
| Deferred | 8,384 | 8,086 | −298 |
| Decided | 29,001 | 29,299 | +298 |

Every changed statement previously deferred. Status, first diagnostic code,
output columns and collations match on the remaining 37,087 inputs. The
[remaining work by statement and diagnostic](remaining-by-node.tsv)
includes 1,199 queries requiring table function descriptors, 1,181 needing
function signatures and 991 needing cast target types.

| Conditional result | Reviewed | Decided | Still deferred |
| --- | ---: | ---: | ---: |
| [User mapping edits](mapping-actions.json) | 118 | 118 | 0 |
| [Catalog query descriptors](catalog-projection.json) | 125 | 74 | 51 |
| [Standalone composite type layouts](composite-creation.json) | 76 | 66 | 10 |
| [Table lock requests](lock-actions.json) | 40 | 40 | 0 |
| Total | 359 | 298 | 61 |

* The [mapping action](../../../mapping-actions.md) describes the role,
  server and ordered option edits for 49 CREATE, 32 ALTER and 37 DROP
  commands. The PostgreSQL replay varies which servers, roles, mappings
  and option keys exist. Each command succeeds in at least one setup.
* The [catalog projection](../../../catalog-projection.md) derives 150
  output fields across 74 queries referencing 23 distinct stock relations.
  Source and canonical SQL agree on labels, type OIDs, type modifiers and
  collations in PostgreSQL. The other 51 queries include 38 accepted and
  13 rejected by the test database.
* The [composite checker](../../../composite-creation.md) derives attribute
  order, type modifiers, collations, array names and required type privileges.
  A matching catalog must also permit creation of the type and its array.
* The [lock request](../../../lock-actions.md) lists targets, alternative
  privileges and conflicting lock modes. Native checks cover 48 privilege
  combinations and 64 lock conflicts or compatible grants. A valid request
  can still encounter a missing table, a permission denial or a busy lock.

## Catalog assumptions and routine bodies

A positive conditional result does not assert that its prerequisites hold
in a fresh database. The initial catalog yields 150 valid and 148 invalid
results on these same 298 statements. Of the rejections, 105 mapping
commands reference missing objects (`42704`), 40 locks require an active
transaction (`25P01`) and three type declarations name missing schemas
(`3F000`). Across the entire accepted upstream population it gives 9,570 valid and 27,815 invalid results, as before.
Three initial-catalog queries now report the PostgreSQL collation `C`
for their final text field. These corrections are outside the gain of 298.

The separate initial-catalog body replay reports 163 valid, 181 invalid
and 90 deferred across 434 SQL definitions. For 585 PL/pgSQL definitions
and DO blocks it reports 311 valid, 226 invalid and 48 deferred. Both sets
of per-definition results match the [previous body
index](../2026-12-27-search-and-privileges/definition-replay.tsv).

## Generated grammar probes

The [production pairs](production-pairs.json) cover 18,429 generated
inputs across six modes. With empty table and raw variable lists,
882 of the 6,204 accepted nonempty scripts are valid, 3,624 are
invalid and 1,698 defer. This is a net gain of 35 valid results over
the previous parser. Deferrals fell by 17 for transactions, 15 for
foreign objects and three for types. The initial-catalog script
results are unchanged. These generated inputs are separate from the
37,385 accepted upstream statements.

The grammar check exercised all 3,283 source-reachable productions.
Generated witnesses alone covered 3,200 productions with accepted typed
inputs. Adding vendored SQL and targeted controls raised that count to
3,273. The check accounts separately for ten production exclusions.

## Verification

PostgreSQL 16.15 at commit `f0595c3d839debdb140903621c1b44a4f4d86256`
accepted 37,385 of the 37,807 distinct SQL slices in 286 files.
Every accepted slice produced a typed AST. PostgreSQL accepted the
canonical spelling in every case. A separate raw-tree comparison
found 34,147 equal trees. These checks establish coverage of the
tested inputs. They leave untested combinations of grammar rules open.

The [verification record](verification.json) identifies the local
executables, Lean inputs, PostgreSQL observations, test scripts and
artifact hashes. The build ran with warnings treated as errors. Both
Lean suites, the compiled trust audit, 1,577 Python tests and 89 fixture
checks passed. The 45 integration checks focused on the affected features,
the upstream corpus, routine bodies and grammar probes. This checkpoint
does not record a hosted CI run.

After cleanup, a second scan found zero Lean intermediates. All four
executable hashes were unchanged. The parser passed 252 initial-catalog
smoke checks and all 359 source and canonical pairs in the four new
groups, including the 61 retained deferrals.

To repeat the statement comparison, use the preceding and current
executables with a fresh vendored report.

```sh
python3 scripts/check_vendored_postgresql_cli.py --local-bin "$PG_BIN" \
  --report-json .lake/postgresql-vendored-statements.json --require-complete
python3 scripts/audit_supplied_statements.py --binary .lake/build/bin/sqlean \
  --baseline "$PRIOR" --vendored-report .lake/postgresql-vendored-statements.json \
  --report-json .lake/supplied-statements.json
```

Each of the four focused checks accepts `--local-bin`, `--binary` and
`--report-json`. Add `--baseline` when checking the previous executable.
