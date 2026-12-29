# PostgreSQL 16.15 sequence creation, session settings and syntax

This local replay compares parser `266e31d2` with the
[December 23 parser](../2026-12-23-sequences-and-roles/README.md)
`29f92c51`. With an explicit empty table list, the checker now decides
**28,927 of 37,385** accepted upstream statements (77.4%). It also
produces typed trees for all 11 examples missed by the earlier syntax
probes. These measurements describe the tested inputs.

## Static decisions with an empty table list

The [comparison](supplied-statements.json) uses `--postgres-typed` with
`--schema` pointing to `{"tables":[]}`. Each statement sees the same
snapshot. The unit is a distinct PostgreSQL-accepted source string.
Different spellings count separately.

| Result | December 23 | December 26 | Change |
| --- | ---: | ---: | ---: |
| Valid, including conditional decisions | 8,921 | 9,049 | +128 |
| Invalid | 19,877 | 19,878 | +1 |
| Deferred | 8,587 | 8,458 | −129 |
| Decided | 28,798 | 28,927 | +129 |

All 129 changes were deferrals. The other 37,256 status, diagnostic,
column and collation records match the previous replay. The check
verified the prior executable hash and the digest of all prior records
before comparing the new results. The [remaining cases](remaining-by-node.tsv)
are grouped by PostgreSQL node and first diagnostic.

* [Sequence creation](sequence-creation.json) accounts for 56 conditional
  plans and one type rejection. Two of 59 declarations still need ownership
  facts. The [contract](../../../sequence-creation.md) gives the counter
  parameters and describes both a fresh creation and a possible guarded
  skip. The test also checks 16 controls on PostgreSQL.
* [Session settings](parameter-effects.json) account for 72 conditional
  assignments and resets. Of the 89 earlier `guc_catalog` deferrals, 66
  receive actions. Another six plain RESET inputs previously reported
  `guc_name` and lie outside the [historical 659 inputs](vendored-guc-contracts.json).
  The [contract](../../../parameter-effects.md) records required permissions,
  hooks and parameter metadata. The test checks source and rendered SQL
  on commit and rollback, plus 23 controls.

A conditional decision does not assert that a command will run in every
database. For example, `CREATE SEQUENCE tststats.s` needs a writable
schema. Without `--schema`, the separate initial-catalog check encounters
a missing schema.

The independent initial-catalog run on the same accepted inputs reports
9,570 valid and 27,815 invalid. Of the 129 changed empty-table results,
127 are valid and two invalid under those initial assumptions. The
initial-catalog results match the prior run.

## Typed syntax and routine bodies

PostgreSQL accepted 37,385 of 37,807 distinct SQL slices from 286
upstream files. All accepted inputs have typed ASTs and accepted
renderings. PostgreSQL produced identical raw trees for 34,147
source and rendered pairs. A successful round trip through SQLean
does not guarantee identical raw trees in PostgreSQL. Of the 422
rejected slices, 393 failed the grammar check and the remaining 29
had matching typed rejection contracts.

The [round-trip comparison](syntax-roundtrip.json) joins the preceding
[32 examples](../2026-12-23-sequences-and-roles/syntax.json),
[12 ALTER TABLE probes](../2026-12-23-sequences-and-roles/alter-composition.json)
and [11 accepted cursor definitions](../2026-12-23-sequences-and-roles/labelled-cursor-probe.json).
Two inputs overlap. The prior parser typed 42 of 53 distinct inputs.
The current parser types all 53. Parsing their canonical SQL preserves
each AST and produces the same canonical SQL again.

The [mixed ALTER TABLE test](../../../../scripts/check_mixed_alter_settings_cli.py)
covers five newly typed combinations and seven preserved controls.
A separate [settings replay](../../../mixed-alter-settings.md) checks
25 commands with an ordinary owner. It finds 14 valid, seven invalid
and four deferred under the supplied table and settings inventories.

The [labelled cursor test](labelled-cursor.json) checks 22 accepted
definitions and seven negative controls. With a writable public schema
and the supplied routine registry, all 22 bodies pass. Twenty registrations
pass and two nested cases still defer. In the separate
[cursor motion test](plpgsql-motion-counts.json), 43 of 44 accepted
definitions register. A procedural CASE arm still defers. These samples
overlap and give no general completeness guarantee for embedded bodies.

## Verification scope

The [verification record](verification.json) identifies the local binaries,
Lean input digest, PostgreSQL source and test results. The parser was built
with warnings as errors. Both Lean test executables, the compiled trust
audit, the focused Python tests and the listed PostgreSQL checks ran on
this pass. The [preceding body inventory](../2026-12-23-sequences-and-roles/README.md#sql-and-plpgsql-bodies)
is historical. This pass did not rerun the complete SQL and PL/pgSQL body
inventory or the full CI matrix.

To reproduce the static comparison with both binaries, set `PRIOR`
to the retained December 23 parser and `PG_BIN` to the PostgreSQL
16.15 binary directory.

```sh
python3 scripts/check_vendored_postgresql_cli.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" \
  --report-json .lake/postgresql-vendored-statements.json --require-complete
python3 scripts/audit_supplied_statements.py \
  --binary .lake/build/bin/sqlean --baseline "$PRIOR" \
  --vendored-report .lake/postgresql-vendored-statements.json \
  --report-json .lake/supplied-statements.json
```
