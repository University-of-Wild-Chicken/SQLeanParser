# PostgreSQL 16.15 routine registration and session replay

The [checkpoint](checkpoint.json) binds the parser, grammar executable, PostgreSQL server and thirteen reports. The [coverage guide](../../../postgresql-16-typed-coverage.md) lists the reproduction commands. The public parser built typed statements for every one of the 37,385 accepted SQL slices from 286 pinned source files. All canonical spellings preserved the native root statement kind and SQLSTATE. Raw trees were identical for 34,147 pairs.

## Static coverage with the initial catalog

| Decision | [Previous](../2026-12-15-lookups/checkpoint.json) | Current | Change |
| --- | ---: | ---: | ---: |
| Valid | 6,124 | 6,851 | +727 |
| Invalid | 23,477 | 24,697 | +1,220 |
| Unsupported | 7,784 | 5,837 | −1,947 |

The [native replay](postgresql-static-progress.json) covers 15,177 decisions added since December 11, including all 13,230 previous observations. Every earlier decision kept its status on the same SQL hash. Each row counts once across the original and canonical SQL.

| Newly decided statement | Valid | Invalid | Native comparison |
| --- | ---: | ---: | --- |
| PL/pgSQL registration | 425 | 68 | Stored routine or creation SQLSTATE |
| SQL registration | 1 | 4 | Stored routine or creation SQLSTATE |
| Role operation | 293 | 421 | Role, membership, namespace and setting changes or SQLSTATE |
| Cursor | 6 | 277 | Portal inventory, descriptor or SQLSTATE |
| LOCK TABLE or SET CONSTRAINTS | 2 | 45 | Command result, warning and SQLSTATE |
| Finish prepared transaction | 0 | 17 | Missing transaction identifier |
| VACUUM or ANALYZE | 0 | 308 | First missing relation or schema |
| REINDEX | 0 | 80 | Options, tablespace, database, schema or relation |

Each command starts from the same logical state. The database is `postgres` and the bootstrap user is `sqlean_test`. The model assumes an empty public schema, no additional roles, no portals or prepared transactions and a standalone read-write session. Explicit snapshots take precedence. The role checks compare successors inside forced rollbacks. The session checks use autocommit and clear any held portals before the next command. The maintenance replay permits only the reviewed failing operations. [Role checks](../../../../scripts/check_initial_roles_cli.py) · [Session checks](../../../../scripts/check_initial_session_cli.py) · [Lookup controls](../../../../scripts/check_initial_catalog_cli.py)

Role operations include 33 successful guarded drops with no catalog change. The 26 inputs containing password literals remain unsupported in this context. Maintenance errors comprise 362 missing relations, 14 missing tablespaces, eight missing schemas and four disallowed operations.

## Creation and invocation

The [definition index](definition-replay.tsv) covers 434 SQL creations, 505 PL/pgSQL creations and 82 inline compilations, including repeated definitions and two psql templates. All 1,021 outcomes match the native definition replay on both spellings with the corresponding creation environment. The [initial registration controls](../../../../scripts/check_initial_creation_cli.py) repeat the new subset without adding helper objects or invoking the declared routines. They compare 852 stored routine rows and 144 native errors. One PL/pgSQL declaration in the temporary namespace still needs an explicit catalog.

The two interfaces preserve distinct stages. With `--postgres-typed`, the PL/pgSQL statement reports creation first and keeps the independent body result in `bodyAssurance`. The direct assurance command retains the body verdict and exit code and adds a nested `creationAssurance`. The [contract guide](../../../routine-body-contract.md#definition-time-body-checks) describes both interfaces.

| Distinct PL/pgSQL routines | Body valid | Body invalid | Body unsupported |
| --- | ---: | ---: | ---: |
| Creation valid | 155 | 111 | 159 |
| Creation invalid | 2 | 17 | 49 |

Across the definition population, the default SQL checks now accept 160, reject 177 and leave 97 unsupported. The five additional decisions concern registration. The PL/pgSQL body counts, including anonymous blocks, remain 191 valid, 157 invalid and 239 unsupported. The [108 selected polymorphic calls](polymorphic-source-calls.json) require concrete argument types and overlap these counts.

## Remaining work

Of 5,837 unsupported whole statements, 1,742 are queries. The largest diagnostic groups concern function signatures (770), routine calls or drops (312), replication metadata (273) and foreign objects (268). A diagnostic identifies the first obligation encountered. A query can require additional checks after that obligation is resolved.

The [production pairs](production-pairs.json), [raw parser actions](native-raw-actions.json) and [explicit session settings](vendored-guc-contracts.json) use separate comparison populations. Their counts cannot be added to whole-source coverage.

## Local verification

The four Lean targets built with warnings treated as errors. Both test executables passed, including 4,144 exact scope comparisons. The compiled audit checked 93,670 declarations including 34,336 theorems. All 89 fixture and provenance checks passed. The application replay matched all 268 certified descriptors among 276 inputs. The two direct assurance levels agreed in verdict, diagnostic and profile across all 1,947 additions, using the nested registration result for PL/pgSQL.

All 1,462 Python unit tests and 250 local integration checks passed on the final run. The cumulative comparison reproduced all 1,947 separate observations from the focused replay. Regenerating the checkpoint and definition index produced identical files.

Cleanup removed 7,401 ignored Lean build intermediates. A second scan found none. The four retained executable hashes were unchanged, and the parser still handled a missing function and a successful settings change.
