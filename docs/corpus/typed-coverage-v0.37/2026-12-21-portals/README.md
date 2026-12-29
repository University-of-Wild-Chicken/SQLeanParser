# PostgreSQL 16.15 cursors, DDL and routine calls

This [checkpoint](checkpoint.json) follows the [routine attributes and argument replay](../2026-12-21-attributes/README.md). The [definition index](definition-replay.tsv) separates SQL and PL/pgSQL judgments. Counts below use one result per command and supplied context. Both spellings are tested. Comparisons overlap and are reported separately.

## Generated inputs with an empty table list

The [input comparison](input-comparison.json) checks `{"tables":[]}` and repeats the comparison with an additional empty `rawModeVariables` list. Both agree. The only new decision is `CLOSE ALL`, valid for every live cursor state. All earlier decisions and diagnostics are preserved. Every deferred result carries a structured contract.

| PostgreSQL-accepted generated inputs | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| 6,204 nonempty default-mode scripts | 566 | 3,171 | 2,467 |
| 462 type names | 103 | 10 | 349 |

## Cursors

With three [portal inventories](../../../cursor-contract.md) covering missing, scrollable and forward-only cursors, 90 commands yield 270 previously deferred cases. PostgreSQL accepts 124 and rejects 60 duplicate names, 59 missing cursors and 19 backward scans. Eight requests can succeed or fail depending on the current position. The checker leaves those open. A partial inventory gives no column descriptor or exact position after a fetch.

## Object and session facts

The [role replay](../../../role-ddl.md) uses the roles in an ownership inventory. In 449 cases with closed name lookups, 421 missing roles and two successful no-ops are decided. Another 26 require more evidence. With installed keyword targets and an ordinary actor, 259 operations succeed and 130 fail on protected superusers. Both comparisons previously deferred every case.

The [read-only replay](../../../guc-contract.md) uses an active transaction with an observed `transaction_read_only` setting. All 2,151 commands across 48 DDL families fail with `25006` on PostgreSQL 16.15. The checker already rejected 396 and now rejects the remaining 1,755. Earlier grammar errors retain priority. A refusal to create a PL/pgSQL routine leaves its independent body judgment available.

In the [ALTER TABLE replay](../../../relation-lookup.md), 846 contexts now give 122 acceptances, 556 rejections and 168 deferred results. The preceding counts were 81, 539 and 226. All 337 additional contexts are decided. PostgreSQL changes 67 settings, keeps 20 unchanged and skips 18 guarded commands. It rejects 172 missing relations, 35 missing columns, 16 missing trigger or rule names, five wrong relation kinds and four permission failures. The replay checks replica identities and the effects of enabling and disabling triggers and rules.

## SQL and PL/pgSQL

The [positional call replay](../../../polymorphic-nulls.md) supplies argument types for 712 previously conditional calls across 90 SQL declarations, including 654 distinct SQL and type pairs. PostgreSQL accepts 294. Its errors comprise 359 cases of `42883`, 36 of `42704`, 16 of `42804` and seven of `54023`. Competing overloads and named calls remain outside this check.

A separate set of 94 typed calls supplies null flags. STRICT functions skip the body in 74 cases. Two non-null calls succeed, 17 lack an operation and one has an ambiguous operator. This corrects 65 earlier rejections and decides two previously deferred cases. Another 58 packed calls resolve six open results and refine 52 diagnostics.

The [PL/pgSQL replay](../../../plpgsql-declaration-lookup.md) supplies a role with USAGE and no CREATE on the ordinary destination schemas. PostgreSQL rejects 504 of 505 registrations. The checker already rejected 38 and now rejects another 466. The remaining temporary-schema registration succeeds on the server and stays open in this partial environment. In a separate compilation replay, seven DO blocks and seven named bodies fail on eleven missing types, a missing %ROWTYPE relation, a missing %TYPE anchor and an unbound cursor.

## Routine bodies

The [434 explicit SQL results](../2026-12-19-settings/explicit-sql-replay.json) reproduce the same rows with the table list alone. There are 160 valid, 83 invalid and 191 conditional results. The 585 direct PL/pgSQL declarations and blocks give 203 valid, 157 invalid and 225 conditional results. Two additional psql templates give one rejection and one conditional result. With the initial database the SQL counts are 163 valid, 181 invalid and 90 conditional, and the direct PL/pgSQL counts are 311 valid, 218 invalid and 56 conditional.

## Replay

There are still 90 SQL and 56 PL/pgSQL [conditional entries](open-obligations.tsv) in the initial database. Their contracts require facts about the call, registration or environment. Empty-catalog results and first-use outcomes answer different questions.

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceAttributes` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `5ed7642e79197f25d7586e90a30bdbf9f340d2da9d9aec83b3e3f0613828e3f5`. The warning-as-error build, both Lean test suites, 1,563 Python tests and 89 fixture and review checks passed. The trust audit covered 46,688 theorems and matched 1,029 inputs and 1,024 compiled artifacts.

All 491 integration checks passed in the complete run. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 11,262 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup.
