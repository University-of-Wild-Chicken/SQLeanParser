# PostgreSQL 16.15 body and statement replay

The [checkpoint](checkpoint.json) identifies the parser, server, grammar and thirteen replay reports. The [coverage guide](../../../postgresql-16-typed-coverage.md) includes the reproduction commands. Each comparison below uses the same inputs as the [earlier December 15 checkpoint](../2026-12-15-static/checkpoint.json).

## Whole statements

The public parser produced typed ASTs for all 37,385 distinct statements that PostgreSQL accepted in the pinned 286-file corpus. Every one of the 17,302 previously decided inputs retained its status.

| Empty catalog | Previous | Current | Change |
| --- | ---: | ---: | ---: |
| Valid | 4,095 | 4,530 | +435 |
| Invalid | 13,207 | 13,357 | +150 |
| Unsupported | 20,083 | 19,498 | −585 |

The [native replay](postgresql-static-progress.json) includes all 931 earlier gains since December 11. For each of the 585 additions, it checks the source SQL and its canonical rendering. The new results comprise 429 SELECT result descriptors, two DO compiler outcomes, four SQL function registrations with sample calls, and 150 missing text search references with SQLSTATE `42704`. The last group assumes the stock dictionaries and configurations. Describing a SELECT leaves execution errors outside the comparison.

The [production pairs](production-pairs.json), [grammar action controls](native-raw-actions.json) and [session settings](vendored-guc-contracts.json) use overlapping inputs. The counts here do not include additional settings resolved with a session snapshot.

## Routine bodies

All 1,021 [definition and compilation outcomes](definition-replay.tsv) agree with PostgreSQL on each spelling. Registration checks cover 434 SQL and 505 PL/pgSQL declarations. The 82 anonymous blocks have separate inline compilation checks. Executing a body can require more context.

| Body check with empty catalog | Valid | Invalid | Unsupported |
| --- | ---: | ---: | ---: |
| SQL | 156 | 73 | 205 |
| PL/pgSQL, including two psql templates | 188 | 138 | 261 |

Four SQL bodies and 14 PL/pgSQL bodies gained certificates. A trigger and an expanded anonymous block now expose missing relations. In the latter, PostgreSQL's regression script sets up `lotest_stash_values` before executing the block. The empty catalog omits that setup.

For 108 of the unresolved definitions the missing input is a polymorphic call signature. The [concrete replay](polymorphic-source-calls.json) supplies one vector of actual types per declaration. All 90 SQL and 18 PL/pgSQL calls pass both assurance tiers and agree with native observations in both spellings. The comparison preserves 70 earlier observations and adds 38. Two older receipts observed only a column named `t`. The new check preserves that projection and also checks the entire returned row. The result covers these selected invocations, with the [specified limits](../../../routine-body-contract.md#polymorphic-bodies).

## Local verification

The four Lean targets built with warnings treated as errors. The compiled trust audit, both Lean test executables, 89 fixture checks and 1,444 Python unit tests passed. A further targeted test checked that changing either spelling or result in a function receipt fails the comparison.

The local integration run passed 243 of 246 checks on the first attempt. Three outdated expectations covered the array built-ins, named JSONPath arguments and malformed arrays in a PL/pgSQL composite cast. All three revised checks passed together on the same binary. The application replay matched the result descriptors for all 268 certified inputs among 276 cases. No hosted CI run is included.

After the audit, cleanup removed 7,291 ignored build intermediates. All four executable hashes remained unchanged and the retained CLI passed positive and negative smoke tests.
