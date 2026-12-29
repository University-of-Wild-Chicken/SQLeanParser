# PostgreSQL 16.15 relation changes, settings and SQL bodies

The [checkpoint](checkpoint.json) and [definition index](definition-replay.tsv) compare with the [type and table replay](../2026-12-19-types/README.md). Each script starts independently. The fresh profile supplies an initial database. An explicit `{"tables":[]}` supplies only a list of tables.

## Generated inputs with empty table and variable lists

The production replay here uses `{"tables":[],"rawModeVariables":[]}`. The body checks below use `{"tables":[]}`. The [paired comparison](../2026-12-19-renames/input-comparison.json) records the difference on this revision.

Of the 6,207 PostgreSQL-accepted default-mode scripts in the [production replay](production-pairs.json), three are empty. The remaining 6,204 yield 558 valid, 2,669 invalid and 2,977 unsupported results. Of those deferred statements, 1,098 carry structured prerequisites and 1,879 still lack them. The 148 additional rejections preserve all earlier decisions and diagnostic codes. The 462 type-name fragments remain at 103 valid, ten invalid and 349 conditional.

| Command | Generated cases | New rejections | New conditional results |
| --- | ---: | ---: | ---: |
| [Relation alterations](../../../relation-alter-prerequisites.md) | 234 | 111 | 123 |
| [Relation settings](../../../table-ddl-contract.md) | 98 | 16 | 82 |
| [Security labels](../../../security-label-prerequisites.md) | 68 | 21 | 47 |

Every deferred relation alteration succeeds in one PostgreSQL catalog and fails in another. Nine relation settings can succeed only when the guarded target is absent. Security label checks distinguish provider registration from object lookup and include a transactional change to the system type namespace.

The [session setting](../../../guc-contract.md) replay compares 66 generated and 39 control pairs over three snapshots and seven successor chains. The [COPY](../../../copy-contract.md) replay compares 64 protocol pairs and 49 controls over three catalogs and repeats 14 permission checks. Two file commands receive static checks only. Both gates need more information than the table list supplies.

## Routine bodies

The [explicit SQL replay](explicit-sql-replay.json) records the source digest and both results for each of 434 definitions. Source and canonical forms agree on the AST and static result. With the table list alone, 160 are valid, 83 are invalid and 191 are unsupported. Occurrences 120 and 324 fail with SQLSTATE 42P13. Occurrence 432 has a valid framed window projection. All 240 previous decisions are unchanged.

Each of the other 191 definitions now carries a [conditional judgment](../../../sql-supplied-signatures.md). The missing inputs concern 90 polymorphic calls, 67 nominal signatures, 16 installations, 12 scalar callees, two relation names, two procedure signatures and two composite defaults. The [registration tests](../../../../scripts/check_sql_signature_obligations_cli.py) use transactions and do not invoke the installed routines.

The 585 direct PL/pgSQL declarations and anonymous blocks still yield 203 valid, 157 invalid and 225 unsupported results with only tables supplied. All 225 deferred results carry conditions on both spellings. The two additional psql templates yield one invalid and one unsupported result.

## Replay

There are still 90 SQL and 56 PL/pgSQL [conditional entries](open-obligations.tsv) in the initial database. Their contracts require facts about the call, registration or environment. Empty-catalog results and first-use outcomes answer different questions.

The populations overlap. Earlier statement decisions appear under `sinceTypes` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

| Population | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| [Upstream scripts](checkpoint.json) | 9,570 | 27,815 | 0 |
| [Local fixtures](postgresql-local-fixture-coverage.json) | 4,371 | 4,596 | 0 |
| [Original statements](literal-statement-coverage.json) | 3,147 | 5,806 | 0 |
| Original invocations | 75 | 37 | 50 |
| [Additional statements](additional-statement-coverage.json) | 473 | 467 | 0 |
| Additional invocations | 1 | 0 | 3 |

The fixture reports keep conditional body contracts and observations with supplied values under `conditionalBodies`. In the original population 36 still require command text, 12 require polymorphic arguments and two require signature types. Three further invocations in the additional population require command strings.

## Verification

The local worktree based on `3bbe0db7` produced parser SHA-256 `b3734e9923064482cd5e8b12436331115bbed145010d6f7b418798412b2c196a`. The warning-as-error build, both Lean suites, 1,563 Python tests and 89 fixture and review checks passed. The trust audit covered 43,664 theorems and matched 913 inputs and 908 compiled artifacts.

All 432 integration checks passed, including three focused reruns on the same binary. The SQL tests check the framed projection and six installation prerequisites. The polymorphic checks compare the explicit contract with the declaration derivation before verifying the earlier response hashes. The full PL/pgSQL catalog check passed after the input generator completed. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 9,986 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup.
