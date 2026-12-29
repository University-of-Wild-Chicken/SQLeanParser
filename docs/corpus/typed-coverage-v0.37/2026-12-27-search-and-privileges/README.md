# PostgreSQL 16.15 privileges, table constraints and catalog lookups

Parser `cdf49e1a` decides **29,001 of 37,385** accepted upstream statements
(77.6%) with an explicit empty table list. Compared with the
[December 26 parser](../2026-12-26-sequence-creation/README.md)
`266e31d2`, it gives conditional effects to 74 more statements.
A separate set of comparisons supplies additional catalog facts for
text search, table copying and PL/pgSQL calls.

## Static decisions with an empty table list

The [statement comparison](supplied-statements.json) runs
`--postgres-typed` with `--schema` pointing to `{"tables":[]}`. Each
distinct SQL string is checked against the same snapshot. One
statement's output does not change the next statement's input.

| Result | December 26 | December 27 | Change |
| --- | ---: | ---: | ---: |
| Valid, including conditional effects | 9,049 | 9,123 | +74 |
| Invalid | 19,878 | 19,878 | 0 |
| Deferred | 8,458 | 8,384 | −74 |
| Decided | 28,927 | 29,001 | +74 |

All 74 changed statements previously deferred. The status, first
diagnostic code, output columns and collations of the other 37,311
inputs match the previous parser.

* The [privilege replay](direct-acl-actions.json) covers 66 of 95
  earlier `acl.state` deferrals. Under the [owner and delegation
  assumptions](../../../direct-acl-actions.md), the edits affect 83
  privilege slots on 37 objects. Three commands succeed with only the
  initial targets, 13 with every target and 66 with the required roles.
* The [exclusion replay](exclusion-placement.json) covers eight
  nonpartitioned table declarations. Their [placement
  certificates](../../../create-table-copy-and-exclusion.md) account
  for nine backing indexes. The reports require a writable, vacant
  destination and the specified stock bindings.

In the separate initial catalog, 11 of these 74 statements are valid
and 63 invalid. A conditional effect can describe how a command changes
the catalog even when its prerequisites fail in a particular database.

The [remaining inputs](remaining-by-node.tsv) are grouped by PostgreSQL
node and first diagnostic. SELECT accounts for 4,311 deferrals, including
1,199 table-function descriptors, 1,181 function signatures and 991 cast
types.

## Additional catalog information

The following tests vary the catalog. Their gains are outside the 74
empty-table decisions.

| Supplied information | Population | Result |
| --- | ---: | --- |
| [Visible dictionaries and configurations](search-projection.json) | 151 SELECTs | 151 valid with the objects, 151 missing inputs without them |
| [Complete relation namespace](copy-requirements.json) | 100 declarations with LIKE | 17 new missing-source refutations, 83 unchanged diagnostics |
| [Fresh namespace and routine registry](plpgsql-registered-call.json) | 12 registered PL/pgSQL bodies | Four handlers recover and eight calls fail with `42883` |

With only the empty table list, all 151 [text search
projections](../../../search-projection.md) now report a conditional
column and their required names while remaining deferred. PostgreSQL
Parse and Describe and the attributes of temporary views check the
populated cases without executing the queries. PostgreSQL reports
`42704` when the objects are absent. All 100 [LIKE
declarations](../../../create-table-copy-and-exclusion.md) still defer
on a table list alone because a view or composite type can supply
the columns.

For the [registered-call check](../../../plpgsql-registered-call.md),
the registration reports on all 494 declarations stay unchanged.
The separate body judgments in that snapshot now total 164 valid,
136 invalid and 194 deferred. The other 482 body reports match.

## Typed syntax

PostgreSQL 16.15 at commit `f0595c3d839debdb140903621c1b44a4f4d86256`
accepted 37,385 of 37,807 distinct SQL slices from 286 upstream files.
Every accepted slice has a typed AST and an accepted rendering.
PostgreSQL produced identical raw trees for 34,147 of these pairs.
Of the 422 rejected inputs, 393 failed the grammar check and 29
received matching typed rejections. All upstream rows, including
initial-catalog results of 9,570 valid and 27,815 invalid, match
the December 26 replay.

The generated grammar check covers 18,429 inputs across six parser
modes. All 16,453 inputs accepted by PostgreSQL received typed
representations. Of 3,284 source productions, 3,283 reachable
productions have grammar witnesses. The PL/pgSQL inventory checks
a typed example at each of 24 statement entries.

The [separate syntax regression check](syntax-roundtrip.json) replays
all 53 previously accepted examples from three probes. All retain
their earlier AST hashes and stable renderings. These checks establish
coverage of the tested inputs. Longer combinations of rules can still
expose parser or renderer gaps.

## SQL and PL/pgSQL bodies

The [checkpoint](checkpoint.json), [definition index](definition-replay.tsv)
and [open obligations](open-obligations.tsv) separate body analysis
from successful creation. The [empty-table comparison](supplied-bodies.json)
uses the [December 23 full replay](../2026-12-23-sequences-and-roles/README.md)
as the baseline. Both sets of body counts are unchanged.

| Body population and environment | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| 434 SQL declarations, initial catalog | 163 | 181 | 90 |
| 585 direct PL/pgSQL definitions and DO blocks, initial catalog | 311 | 226 | 48 |
| 434 SQL declarations, empty table list | 251 | 85 | 98 |
| 585 direct PL/pgSQL definitions and DO blocks, empty table list | 219 | 162 | 204 |

The SQL sample has 431 typed bodies and three declaration-only
entries. The direct PL/pgSQL sample has 583 ordinary typed bodies
and two typed compiler rejections. Two separate psql templates are
excluded from the direct count. Their source template hashes are stable.
The expanded SQL includes a process ID or temporary directory specific
to each run, so the two expansion hashes change.

## Verification

The [verification record](verification.json) binds the local build,
test results and evidence files to the parser. The warning-as-error
Lean build completed 2,811 jobs. Both Lean suites, the compiled trust
audit, 1,577 Python tests and 89 fixture and review checks passed.
The local run covered all 693 integration scripts from the workflow.

Six scripts required a rerun. The mixed ALTER TABLE test initially
used a comparison binary that already handled the examples. The other
five tests expected older privilege, SELECT, cursor, setting or sequence
reports. The revised tests check the changed evidence and preserve the
other controls. Those six scripts and the expanded text search check
passed on the same binary. The two generated indices and checkpoint
matched a second generation, and all 20 input report hashes matched.

To reproduce the statement comparison, use the previous parser as `PRIOR` and PostgreSQL 16.15 binaries in `PG_BIN`.

```sh
python3 scripts/check_vendored_postgresql_cli.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" \
  --report-json .lake/postgresql-vendored-statements.json --require-complete
python3 scripts/audit_supplied_statements.py \
  --binary .lake/build/bin/sqlean --baseline "$PRIOR" \
  --vendored-report .lake/postgresql-vendored-statements.json \
  --report-json .lake/supplied-statements.json
```
