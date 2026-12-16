# PostgreSQL 16.15 query lookup and settings replay

The [checkpoint](checkpoint.json) records the executable, server, grammar and thirteen report hashes. The [coverage guide](../../../postgresql-16-typed-coverage.md) gives the reproduction commands. The public parser built typed statements for all 37,385 distinct SQL slices accepted by PostgreSQL in 286 pinned files. The canonical spelling preserved the root statement kind and SQLSTATE in every case. The two raw trees were identical on 34,147 inputs.

## Static decisions on the same statements

| Initial catalog | [Previous](../2026-12-15-catalog/checkpoint.json) | Current | Change |
| --- | ---: | ---: | ---: |
| Valid | 5,575 | 6,124 | +549 |
| Invalid | 19,464 | 23,477 | +4,013 |
| Unsupported | 12,346 | 7,784 | −4,562 |

All 25,039 previous decisions kept their status. The [native replay](postgresql-static-progress.json) covers 13,230 decisions added since December 11, including all 8,668 prior observations. Source and canonical SQL count as one decision. A rejection describes the first failed check in this context. Supplying the missing objects can change the result.

| Newly decided input | Valid | Invalid | Native check |
| --- | ---: | ---: | --- |
| SELECT | 0 | 3,802 | Parse analysis and SQLSTATE |
| SET, RESET and SHOW | 544 | 182 | Fresh session, settings and SQLSTATE |
| SQL routine | 3 | 25 | Registration, then invocation where needed |
| PL/pgSQL anonymous block | 2 | 4 | Inline compilation and execution |

The query rejections comprise 2,210 missing functions, 1,378 missing types, 210 missing relations and four missing schemas. The [lookup rules](../../../../SQLean/InitialCatalog/Query.lean) check the order of resolution and defer cases that require additional analysis. With the test modules explicitly installed, the separate comparison matched all 1,776 function OIDs and output descriptors for 888 statements.

The [initial settings](../../../../SQLean/InitialCatalog/Settings.lean) assume a fresh UTF-8 cluster in the C locale with 8 KiB blocks, LZ4 and prefetch support, the bootstrap superuser and PL/pgSQL loaded. The 182 errors include 159 invalid parameter values, 11 attempts to change parameters that cannot be set at runtime, five missing objects, four unsupported features and three invalid names. The [explicit session replay](vendored-guc-contracts.json) fixes a cohort of 659 inputs. The initial profile decides 619 and the supplied session decides 635. These observations overlap the whole-source population.

## Embedded bodies

The [definition index](definition-replay.tsv) compares 434 SQL and 505 PL/pgSQL registrations plus 82 inline compilations, each on source and canonical SQL. PostgreSQL accepted 255 SQL registrations, 437 PL/pgSQL registrations and 74 anonymous blocks at compilation. The remaining definitions have matching native SQLSTATEs at that stage.

| Independent body check | Valid | Invalid | Unsupported |
| --- | ---: | ---: | ---: |
| SQL | 159 | 173 | 102 |
| PL/pgSQL including two psql templates | 191 | 157 | 239 |

Of the 28 newly decided SQL routines in the whole-source table, 23 fail registration. Two more register and then fail with `42804` when called. All six newly decided DO blocks compile. Four encounter a missing relation on execution. The body checks also exercise exception handling and dynamic SQL. The definition population includes repeated declarations and expanded templates, so changes in the body table and the whole-source table can differ.

The [concrete calls](polymorphic-source-calls.json) exercise one selected invocation for each of 90 unresolved SQL and 18 unresolved PL/pgSQL declarations. They leave the general polymorphic contracts open. The largest remaining whole-source groups involve function signatures (770), role operations (740) and PL/pgSQL registration catalogs (494).

## Local verification

The four Lean targets built with warnings treated as errors. Both Lean test executables, the compiled trust audit, 89 fixture checks and 1,459 Python unit tests passed. The application replay matched 268 certified descriptors among 276 inputs. A focused run passed 225 tests after updates to the expression controls.

The two assurance tiers agreed on verdict, diagnostic and profile for the 11,714 decisions added across this and the preceding checkpoint. This covers all 420 previous profile discrepancies. The [production pairs](production-pairs.json) and [raw action fixtures](native-raw-actions.json) exercise additional syntax and rendering checks.

Of 247 local integration checks, 240 passed on the first run. Seven expected previously unknown calls to remain unsupported in the initial catalog. The revised controls require native errors on a fresh cluster and preserve the partial-catalog checks. All 16 affected scripts passed on rerun against the same executable.

Cleanup removed 7,368 ignored Lean intermediates. A second scan found none. All four executable hashes were unchanged and the retained parser reproduced a missing-function error and a valid SET statement.
