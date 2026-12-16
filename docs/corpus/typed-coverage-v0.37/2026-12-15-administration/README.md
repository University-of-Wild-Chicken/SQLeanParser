# PostgreSQL 16.15 administration, catalog queries and routine bodies

The parser produced typed ASTs for all 37,385 distinct SQL statements accepted by PostgreSQL in the 286 pinned source files. It made an initial-catalog decision on **36,192 of 37,385 (96.81%)**. The [checkpoint](checkpoint.json) binds the parser, server and sixteen input reports. The [coverage guide](../../../postgresql-16-typed-coverage.md) describes the parser modes and the separate grammar-production tests.

## Change from the previous checkpoint

| Statement outcome | [Previous](../2026-12-15-functions/checkpoint.json) | Change | Current |
| --- | ---: | ---: | ---: |
| Valid | 8,227 | +425 | 8,652 |
| Invalid | 27,325 | +215 | 27,540 |
| Unsupported | 1,833 | −640 | 1,193 |

The [cumulative replay](postgresql-static-progress.json) retains 19,414 earlier comparisons and adds 640. Each new decision has matching source and canonical observations in PostgreSQL 16.15. The static assumptions apply to a fresh installation and the individual command. The replay does not execute the files as a single migration.

| Newly decided statements | Valid | Invalid |
| --- | ---: | ---: |
| SELECT | 247 | 50 |
| SET, RESET and SHOW | 42 | 9 |
| CREATE TABLE AS and materialized views | 24 | 4 |
| ALTER SYSTEM | 23 | 10 |
| VACUUM, ANALYZE, CLUSTER and REINDEX | 34 | 10 |
| Database changes | 8 | 13 |
| Extension commands | 0 | 62 |
| Routine properties | 0 | 25 |
| Shell and base types | 14 | 18 |
| Structured types | 14 | 10 |
| Collations | 19 | 4 |

## Query and utility checks

The [SELECT audit](initial-relation-audit.json) includes three overlapping comparisons. It revisits 3,974 historical missing-relation judgments, preserves 2,532 earlier queries outside that cohort and checks all 1,088 previously open SELECTs. Of 233 withdrawn judgments, 191 now have matching descriptors, 37 have matching errors and five stay open. These 228 resolutions are part of the 297 newly decided SELECTs. PostgreSQL described 645 of the 791 remaining queries and rejected 146. Each observation uses Parse and Describe without executing the query.

The [catalog checks](../../../../scripts/check_initial_system_relations_cli.py) compare 137 additional pg_catalog relations with 1,299 columns, plus 69 information_schema relations with 697 columns. The earlier checker accounts for the other three pg_catalog relations. The checker retains domain names for direct information_schema outputs. It defers ambiguous text concatenation and unsupported array operations on internal types. In particular, pg_node_tree has no array companion and array_agg on a catalog vector retains its vector type.

The [administration checks](../../../../scripts/check_initial_administration_cli.py) pin both spellings before any utility runs in the disposable cluster. They compare ordered postgresql.auto.conf entries, database layouts, collation attributes, shell input and output routines, range constructors, companion arrays and the range-to-multirange cast. Physical maintenance checks cover admission, command tag and resolved target. Extension lookup distinguishes available control files from installed extensions. No extension installation is certified by a missing-file judgment.

The [transfer checks](../../../../scripts/check_initial_transfer_cli.py) compare 7,224 generated rows across 24 new successful query destinations per spelling. Four other destinations fail schema lookup. The parser distinguishes WITH ORDINALITY from the destination's WITH DATA or WITH NO DATA. The bounded population rule defers filtered zero-step calls because the executor can skip the generator.

The initial session starts in UTC with the specified stack limit, available locales and stock access methods. PostgreSQL agrees with all 659 initial decisions in the frozen settings cohort. The [supplied session](vendored-guc-contracts.json) uses different assumptions and has 24 remaining cases.

## Embedded languages

The [definition index](definition-replay.tsv) keeps creation, inline compilation and body checks separate. All 434 SQL and 587 PL/pgSQL definition or compilation outcomes match, including two PL/pgSQL psql expansions. The 585 direct PL/pgSQL programs have 283 positive, 221 negative and 81 open body judgments. The [first-use replay](../../../../scripts/check_initial_pl_bodies_cli.py) retains 87 observations and adds 42 successes and 28 failures. Firing events, argument values, dynamic query text and relevant runtime assumptions are part of the judgments. The 157 occurrences contain 155 distinct commands.

The default SQL body check still accepts 163 declarations, rejects 181 and leaves 90 polymorphic calls conditional. For those 90 occurrences, the [family replay](sql-polymorphic-families.json) checks all 678 generated vectors. The 601 positive family members and 20 further successes give 621 accepted calls. PostgreSQL confirms 54 rejections with 42883 and three with 42P13. The equality proof for 16 projections applies after legal argument binding. The [concrete calls](polymorphic-source-calls.json) and [additional invocations](sql-additional-invocations.json) use overlapping contexts.

## Remaining work

The [open index](open-obligations.tsv) identifies 1,193 statements, 90 SQL body occurrences and 81 PL/pgSQL body occurrences. A body can occur within an already decided statement. Among the open PL/pgSQL bodies, 49 fail registration, seven fail inline compilation, 18 require argument types, five are inline blocks and two are other successfully created routines. See the [body contracts](../../../routine-body-contract.md) for their assumptions.

### Public assurance modes

The [tier audit](open-assurance.tsv) checks both spellings of all 1,193 open statements. The contract tier returns unsupported throughout. The separate checked tier returns 67 acceptances, 798 rejections and 328 unsupported results. The two spellings agree within each tier. These expanded results contribute no additional static coverage.

Of the 791 open SELECTs, 44 have a checked acceptance but fail native literal input. They include 29 errors with SQLSTATE 22007, twelve with 22015, two with 22008 and one with 22P02. A further 566 have a checked rejection even though PostgreSQL describes them. The native column is blank for operations outside the SELECT audit. The [replay script](../../../../scripts/audit_postgresql_open_tiers.py) uses the vendored and relation reports from this build. Its output SHA-256 is `be494cab7ac406c61bc5a9073b01299b3f3211b7a30319d1249a5a401f3da8ad`.

## Local verification

The executable SHA-256 is `6f721cae041017af7cbcdf2a68076b68bac86666fc5c00baae1981c81dbd3230`. Both Lean test executables and the compiled trust audit passed. Independent checks linked 640 paired observations to the prior replay and compared 2,560 public assurance results covering both spellings and both tiers. The application replay retained 268 matching descriptors, six native prepare errors and two static rejections in 276 inputs.

All 271 local integration checks passed after replaying one corrected control on the same executable. The old control still expected three maintenance commands to be unsupported. The Python suite passed 1,502 tests, with one additional relation audit regression passing in a follow-up run. All 89 fixture and review checks passed. Cleanup removed 7,676 ignored Lean intermediates and left zero matches, with all four executable hashes unchanged and 59 post-cleanup checks passing.
