# PostgreSQL 16.15 static checks on December 15

The [checkpoint](checkpoint.json) records the executable hashes and the hashes of 13 replay reports. The [coverage guide](../../../postgresql-16-typed-coverage.md) gives the reproduction commands. The [December 11 routine checkpoint](../2026-12-11-routines/checkpoint.json) provides the previous parser and routine results.

## Empty catalog

The public parser built a typed AST for each of the 37,385 distinct upstream statements that PostgreSQL accepted. All 16,371 previously decided statements retained their status.

| Static result | December 11 | December 15 | Change |
| --- | ---: | ---: | ---: |
| Valid | 3,543 | 4,095 | +552 |
| Invalid | 12,828 | 13,207 | +379 |
| Unsupported | 21,014 | 20,083 | −931 |

The [931 new decisions](postgresql-static-progress.json) have matching PostgreSQL observations on both spellings. The replay compares result descriptors for 538 SELECTs, stored columns for 13 tables, inline compilation for one DO block and SQLSTATEs for 379 errors. Parse analysis cannot establish that an expression will succeed at execution. The [raw action fixtures](native-raw-actions.json) and [production pairs](production-pairs.json) have overlapping input populations.

## Other catalog and routine checks

The fresh-schema replay has 933 table certificates, 1,517 matched rejections and 188 deferrals. The separate [session replay](vendored-guc-contracts.json) supplies a settings snapshot for 659 statements, leaving 24 unsupported. These experiments reuse inputs from the empty-catalog replay.

All 1,021 [routine creation and inline compilation results](definition-replay.tsv) matched PostgreSQL in both spellings. Independent body analysis still defers 209 SQL and 277 PL/pgSQL inputs in the empty catalog. Two anonymous blocks depend on psql substitutions. Their upstream template hashes are stable across runs while their server SQL includes a backend process ID or temporary directory.

The [concrete invocation replay](polymorphic-source-calls.json) retains 62 previous results and adds six SQL functions and two PL/pgSQL functions. Of 38 outstanding invocations, 18 need multirange binding and 13 need other polymorphic type rules. The rest require an enum, routine properties, signature rules or table function descriptors.

## Local verification

The Lean build passed with warnings treated as errors. Both Lean executables passed, including 4,144 scope comparisons. The compiled trust audit rejected five bypass probes and recorded source inventory SHA-256 `66ca49953880924258f93400af576d268d432c197eea902b30b20eddb0a76423`. All 89 fixture and review checks passed. The Python suite passed 1,433 tests. A subsequent focused run of 49 tests included the new baseline and cleanup checks.

Of 245 integration checks, 244 passed initially. The remaining check expected an unsupported result for a PL/pgSQL assertion calling `format`. After updating it to require a successful body certificate, the language registration and invocation checks passed. A second table replay also checked both spellings of the four new ordinary tables. The parser SHA-256 stayed unchanged throughout. Cleanup removed the generated Lean intermediates and preserved the four executable hashes.
