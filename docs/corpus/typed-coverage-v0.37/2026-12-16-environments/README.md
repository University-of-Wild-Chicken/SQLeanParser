# PostgreSQL 16.15 supplied environments and routine entry

This [checkpoint](checkpoint.json) uses parser SHA-256 `7481c940ab48f4cde69da547b27f4366f2f2253e9a0b4824d2ee4abbdc8d7178`. The 37,385 native raw successes still have typed ASTs and fresh-catalog decisions (9,568 positive, 27,817 negative). The [21,247 cumulative comparisons](postgresql-static-progress.json) preserve the [previous evidence](../2026-12-16-projections/README.md). These populations overlap.

## Evidence for deferred bodies

The [definition index](definition-replay.tsv) keeps registration separate from first use. The [146 initial deferrals](open-obligations.tsv) remain visible. For each, the checkpoint links the original occurrence and its rendering to a conditional fact in `conditionalBodies`.

* Of 434 SQL declarations, 163 have positive and 181 have negative initial decisions. The other 90 require polymorphic binding. All 90 have conditional output shapes. For 29, symbolic evaluation also derives the returned row for 238 applicable vectors, including explicit NULL versus omitted defaults. The [family replay](sql-polymorphic-families.json) compares 621 successes and 57 rejections across 678 vectors.
* Of 585 PL/pgSQL programs, 307 have positive and 222 have negative direct judgments in the initial environment. The [supplied-catalog replay](plpgsql-catalog-bodies.json) covers the remaining 56, with 41 successful executions, 13 expected execution errors and two compiler defects. Independent facts apply at compilation (2), inline entry (7) or routine entry (47). They state the necessary bindings and execution assumptions. For the dynamic insert, the replay also compares row contents, result fields and notices on both spellings.

## Contexts and limits

A fresh schema with collation data decides all 2,638 table declarations (1,025 accepted, 1,613 rejected). A [session snapshot](vendored-guc-contracts.json) with the hook context decides all 659 settings (476 accepted, 183 rejected). Older snapshots without that context can still defer.

The [production replay](production-pairs.json) covers 16,453 raw successes among 18,429 probes. With stock types it decides all 462 type fragments. An explicitly empty variable environment rules out all eight assignment targets. In the initial context, 450 default-mode statements and 394 PL/pgSQL expressions remain unsupported. An explicit empty catalog has different coverage. The counts describe finite populations with stated assumptions. They give no general execution guarantee for arbitrary objects, dynamic SQL, user extensions or data.

All 284 integration checks passed on the same parser, including three corrected test reruns. Both Lean suites, 1,554 Python tests, 89 fixture checks and the trust inventory passed. The two checkpoint generations were byte-identical. Cleanup removed 8,083 ignored Lean intermediates and a second scan found zero. The retained executables matched their recorded hashes and passed 252 typed smoke checks.
