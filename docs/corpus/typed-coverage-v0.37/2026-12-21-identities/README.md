# PostgreSQL 16.15 role identities, object lookup and routine calls

This [checkpoint](checkpoint.json) follows the [transition replay](../2026-12-21-transitions/README.md). The [definition index](definition-replay.tsv) records the SQL and PL/pgSQL judgments. Each comparison checks a source command and its rendering. The same text can occur in different settings. Counts are specific to the supplied context and cannot be added across tests.

## Role declarations

The [session comparison](../../../role-ddl.md#role-lookups-from-session-settings) registers 389 keyword identifiers as roles in batches. All 389 commands were conditional on the previous binary with this input. After `SET LOCAL ROLE pg_monitor`, the checker accepts 259 and rejects the 130 commands targeting superusers with `42501`. The tests exercise 21 more identity cases, four read-only commands and 14 guards for incomplete or inconsistent inputs. A missing role in a partial settings image still requires a closed list of roles to prove absence.

## Object addresses

The [inventory replay](../../../address-lookup.md) compares 260 generated pairs under 1,008 supplied inventories. All 1,008 combinations were previously deferred. The checker accepts 283, rejects 486 and defers 239. At least one context now decides each of 236 distinct pairs. The comparison checks projected owners, errors before a schema move or extension change, and the exact description change for a comment. A missing signature or dependency can still prevent a decision.

## Polymorphic SQL and PL/pgSQL

The [mixed input comparison](../../../polymorphic-nulls.md) checks 944 argument vectors across 66 SQL and 12 PL/pgSQL signatures. Among fully typed inputs, 389 previous deferrals now report `42883` because no candidate has the required argument types. The parser used to classify 344 vectors with untyped nulls as malformed invocation data. PostgreSQL accepts 54, rejects 272 at lookup and rejects 18 with `42804` for an undetermined range type. The remaining 211 controls preserve their previous judgments. This comparison uses the supplied candidate and built-in types.

## PL/pgSQL first use

The [invocation replay](../../../routine-body-contract.md) checks 707 argument vectors for 176 functions. The 252 added vectors across 51 functions all previously stopped at a possible fallthrough. With Boolean assignments, three-valued conditions and supported scalar queries, 133 return integers, seven return null and 112 raise errors. The errors comprise 73 missing returns, 17 divisions by zero, eight overflows, five null violations, five strict queries without a row and four unmatched cases. Execution is bounded to 2,048 steps. General query effects still need additional facts.

## Routine bodies

The [434 explicit SQL results](../2026-12-19-settings/explicit-sql-replay.json) reproduce the same rows with the table list alone. There are 160 valid, 83 invalid and 191 conditional results. The 585 direct PL/pgSQL declarations and blocks give 203 valid, 157 invalid and 225 conditional results. Two additional psql templates give one rejection and one conditional result. With the initial database the SQL counts are 163 valid, 181 invalid and 90 conditional, and the direct PL/pgSQL counts are 311 valid, 218 invalid and 56 conditional.

## Replay

There are still 90 SQL and 56 PL/pgSQL [conditional entries](open-obligations.tsv) in the initial database. Their contracts require facts about the call, registration or environment. Empty-catalog results and first-use outcomes answer different questions.

The populations overlap. Earlier statement decisions appear under `sinceTransitions` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `4056e9b8aab58482992e72bf365f007a2f44b1760268fa294a2c6d8e1285992d`. The warning-as-error build, both Lean test suites, 1,563 Python tests and 89 fixture and review checks passed. The trust audit covered 45,372 theorems and matched 1,005 inputs and 1,000 compiled artifacts.

All 474 integration checks passed in the complete run. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 10,998 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup.
