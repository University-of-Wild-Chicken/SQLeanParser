# PostgreSQL 16.15 routine attributes, table creation and argument checks

This [checkpoint](checkpoint.json) follows the [name resolution and handler replay](../2026-12-21-resolutions/README.md). The [definition index](definition-replay.tsv) records SQL and PL/pgSQL judgments. Each comparison uses both source SQL and the parser's rendering. The following counts are per declaration and supplied context. A declaration can occur in more than one comparison.

## Generated inputs with an empty table list

The [input comparison](input-comparison.json) reproduces the preceding decisions and diagnostics with `{"tables":[]}` and with an additional empty `rawModeVariables` list. All deferred cases carry a structured contract. Neither input supplies the object inventories or invocation arguments used in the comparisons below.

| PostgreSQL-accepted generated inputs | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| 6,204 nonempty default-mode scripts | 565 | 3,171 | 2,468 |
| 462 type names | 103 | 10 | 349 |

## Routine identities and settings

The [routine property replay](../../../routine-property-prerequisites.md) supplies routine identities without their stored attributes. The preceding parser deferred all 67 generated pairs in each of five PostgreSQL inventories. The new rules accept 84 updates and reject 237 commands with the native SQLSTATE. The remaining 14 need the target's set-returning flag or support-function data. Applying each accepted set of writes to the original rows reproduces the PostgreSQL attributes. Extra controls cover ownership, shadowed argument types, time zones and setting order.

## Table creation

The [table creation comparison](../../../table-creation-prerequisites.md) tests 116 generated pairs in eleven inventories. Of 1,276 combinations, 257 were already decided. The remaining 1,019 now give 106 new tables, 36 unchanged skips, 412 rejections and 465 conditional results. All 116 pairs gain at least one decision. For example, a namespace can prove that an existing relation blocks a create, while a partition check can still need the parent's partitioning method.

## SQL and PL/pgSQL declarations

The [signature comparison](../../../sql-supplied-signatures.md) starts with 67 SQL definitions in three inventories. Previously all 201 registrations were conditional. The checker now rules out 131 for a missing type and 67 for missing CREATE privilege. Three use destination schemas outside the supplied inventory. With the first required type installed, all 67 controls still need further facts.

For 15 PL/pgSQL definitions in two inventories, the checker rejects all 30 previously conditional registrations. The report keeps a separate open judgment for body validation. A failed CREATE cannot establish which instructions the body would execute.

## Polymorphic arguments

The [array comparison](../../../polymorphic-nulls.md) covers 2,168 vectors on 90 SQL and 17 PL/pgSQL declarations. The old parser deferred 1,096, classified 760 as malformed input and decided the other 312. PostgreSQL accepts 667, fails lookup on 1,133, lacks an array type on 253 and cannot determine a range or multirange on 45. Another 40 lack an addition operator, six lack a MIN overload and 24 fail a return assignment. Separate controls check 19 combinations of competing errors and 15 SELECT descriptors.

## PL/pgSQL domains

The [domain replay](../../../plpgsql-domain-inputs.md) supplies 344 previously conditional contexts for ten functions and four DO blocks. The checker follows local values, SQL null semantics and domain constraints. PostgreSQL accepts 189, rejects 134 for CHECK violations and 19 for NOT NULL, and reports two integer overflows. Another 36 guards exercise the boundaries of the supported expressions and inputs.

## Routine bodies

The [434 explicit SQL results](../2026-12-19-settings/explicit-sql-replay.json) reproduce the same rows with the table list alone. There are 160 valid, 83 invalid and 191 conditional results. The 585 direct PL/pgSQL declarations and blocks give 203 valid, 157 invalid and 225 conditional results. Two additional psql templates give one rejection and one conditional result. With the initial database the SQL counts are 163 valid, 181 invalid and 90 conditional, and the direct PL/pgSQL counts are 311 valid, 218 invalid and 56 conditional.

## Replay

There are still 90 SQL and 56 PL/pgSQL [conditional entries](open-obligations.tsv) in the initial database. Their contracts require facts about the call, registration or environment. Empty-catalog results and first-use outcomes answer different questions.

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceResolutions` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

| Population | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| [Upstream slices in the initial database](checkpoint.json) | 9,570 | 27,815 | 0 |
| [Local fixtures](postgresql-local-fixture-coverage.json) | 4,371 | 4,596 | 0 |
| [Original statements](literal-statement-coverage.json) | 3,147 | 5,806 | 0 |
| Original invocations | 75 | 37 | 50 |
| [Additional statements](additional-statement-coverage.json) | 473 | 467 | 0 |
| Additional invocations | 1 | 0 | 3 |

The fixture reports keep conditional body contracts and observations with supplied values under `conditionalBodies`. In the original population 36 still require command text, 12 require polymorphic arguments and two require signature types. Three further invocations in the additional population require command strings.

## Verification

The local worktree based on `3bbe0db7` produced parser SHA-256 `36c87a9e386d09079addda8c450f3852dd013d1a9e00b4e26556e5eed2542a70`. The warning-as-error build, both Lean test suites, 1,563 Python tests and 89 fixture and review checks passed. The trust audit covered 46,319 theorems and matched 1,022 inputs and 1,017 compiled artifacts.

All 485 integration checks passed in the complete run. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 11,185 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup.
