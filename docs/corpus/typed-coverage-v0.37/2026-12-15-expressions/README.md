# PostgreSQL 16.15 expressions and routine bodies

The [checkpoint](checkpoint.json) compares the public parser with PostgreSQL 16.15 at `f0595c3d839debdb140903621c1b44a4f4d86256`. The source population is unchanged from the [administration replay](../2026-12-15-administration/README.md). Of 37,807 distinct SQL slices, all 37,385 accepted by PostgreSQL have a typed AST. Rendering preserved the native root kind and SQLSTATE. The raw trees were identical in 34,147 cases.

| Initial static judgment | Previous | Current | Change |
| --- | ---: | ---: | ---: |
| Valid | 8,652 | 8,786 | +134 |
| Invalid | 27,540 | 27,608 | +68 |
| Unsupported | 1,193 | 991 | −202 |
| Decided | 36,192 | 36,394 | +202 |

The 36,394 decisions cover 97.35% of native acceptances. The [cumulative replay](postgresql-static-progress.json) retains 20,054 prior observations and adds 202 source and rendering pairs. It covers changes since the December 11 baseline. Each of the new decisions matched PostgreSQL for both spellings and matched the public contract and checked modes.

## Statements

| Previous diagnostic or statement family | Accepted | Rejected |
| --- | ---: | ---: |
| Literal input | 19 | 54 |
| PostgreSQL scalar operands | 70 | 10 |
| Cast type | 19 | 0 |
| Function signature | 12 | 1 |
| XMLTABLE input | 8 | 0 |
| Missing type in catalog | 3 | 3 |
| DO | 4 | 1 |

The first six rows are 197 SELECTs. The five DO blocks also occur in the PL/pgSQL body replay. The [relation audit](initial-relation-audit.json) preserves both native readings of the 1,088 SELECTs pending at the [function checkpoint](../2026-12-15-functions/README.md). It compares output labels and types or rejection codes across the typed, declarative and executable interfaces for each of the 494 resolved pairs. Of the 594 still open, PostgreSQL describes 515 and rejects 79 during analysis.

The [input rules](../../../../SQLean/SelectContract/LiteralInput.lean) distinguish calendar-field order, duplicate date and clock fields, numeric time zones, ordered timestamp bounds, interval units and overflow, escaped array delimiters and plain phrase queries. The [fixed literal check](../../../../scripts/check_select_literal_inputs_cli.py) reproduces all 750 successes and all 221 errors in 971 previously accepted SELECTs. Another 35 boundary controls exercise both modes. A timestamp plus an interval can pass analysis and still overflow during execution.

The [scalar rules](../../../../SQLean/SelectContract/PgScalarSignatures.lean) select variadic and quantified operator types and check a bounded XML grammar. The [initial XML profile](../../../../SQLean/InitialCatalog/Xml.lean) additionally assumes XML support, UTF8, stock catalog types and `xmloption=CONTENT`. The default environment does not establish cursor availability or XPath evaluation results.

## SQL bodies

The [definition index](definition-replay.tsv) distinguishes registration from body checks. Of 434 SQL declarations, 431 have typed bodies. Two malformed bodies and one two-string AS clause remain declaration-only. The initial body profile has 163 positive, 181 negative and 90 unresolved results. The [finite family replay](sql-polymorphic-families.json) checks all 678 generated argument vectors for those 90 polymorphic occurrences. All 621 successes now identify the argument vector explicitly. Each of the 57 failures identifies the vector, first failed operation and SQLSTATE.

[OutputShape.Witness](../../../../SQLean/RoutineContract/OutputShape.lean) supplies a conditional output typing derivation for 48 of the 90 bodies. Its assumptions include successful binding, ordinary scalar elements, linked stock range and multirange types, stock overloads and compatible collations. The [independent checker](../../../../scripts/check_sql_polymorphic_families_cli.py) reconstructs these outputs from registered source text and pg_proc OIDs and checks 353 calls. The 16 direct projections also have a proof over arbitrary substitutions of their formal types. The [original](polymorphic-source-calls.json) and [additional](sql-additional-invocations.json) invocation sets overlap the family replay.

## PL/pgSQL bodies

The default profile decides 529 of 585 direct programs, with 307 successes and 222 failures. The [first-use replay](../../../../scripts/check_initial_pl_bodies_cli.py) preserves 157 earlier occurrences and adds 25 conditional decisions, for 182 occurrences and 180 distinct commands. It exercises 35 concrete argument vectors across 18 polymorphic definitions, two other named routines and five DO blocks. The 24 successful first uses and one 42883 error apply to the specified invocations. Explicit schemas and depth overrides do not inherit these assumptions.

All 509 direct programs that register or compile in the initial environment have a body judgment. Another 20 have independent body judgments despite failed creation or compilation. The remaining 56 comprise 49 failed registrations and seven failed inline compilations. The two psql template expansions are tracked separately.

The [supplied-catalog replay](plpgsql-catalog-bodies.json) checks 16 of those 56 under different assumptions. It supplies missing tables, composite types, row descriptors and trigger contexts in an isolated cluster. The trigger from postgres_fdw runs against a local table with just the referenced field. All 16 definitions register natively. Thirteen have matching explicit creation proofs. Three references involving %TYPE or %ROWTYPE still defer registration analysis. Fourteen first uses succeed, one composite result fails with 42804 and one ambiguous reference fails with 42702. The [checker](../../../../scripts/check_plpgsql_catalog_bodies_cli.py) compares both spellings and hashes the supplied catalog and invocation. These results leave the initial-environment counts unchanged.

## Remaining work

The [open index](open-obligations.tsv) lists 991 statements, 90 SQL bodies and 56 PL/pgSQL bodies. The three populations overlap. Function signatures, table declarations, table-function descriptors, record values and casts lead the remaining statement diagnostics.

The [tier audit](open-assurance.tsv) compares original and rendered SQL separately. All 44 previously accepted SELECTs with native literal errors now have matching typed and checked rejections. The audit preserves their exact SQLSTATEs and rejects any new checked acceptance with a PostgreSQL error among the pending SELECTs. Its PostgreSQL column is blank outside the SELECT comparison.

| Expanded result on the 991 unresolved statements | PostgreSQL described the SELECT | PostgreSQL rejected the SELECT | Other statements |
| --- | ---: | ---: | ---: |
| Checked | 5 | 0 | 3 |
| Rejected | 451 | 63 | 146 |
| Unsupported | 59 | 16 | 248 |

The 451 rejections of describable queries remain disagreements. A checked answer alone contributes no decision to the static coverage count. The audit SHA-256 is `47fe1ff3c06353f0f61c2281c2c2c31f9de28aa767e721a79bd768e583e582a8`.

## Local verification

The executable SHA-256 is `84817015d98eba41f8d17f8dd5de688dbe1ccf062175a187f54181ad6eced259`. The application replay retained 268 matching descriptors, six native preparation errors and two static rejections across 276 inputs. The earlier run that spanned a relink was discarded.

Both Lean suites, the compiled trust audit, 1,508 Python tests, 89 fixture checks and all 272 distinct local integration checks passed. The additional-invocation check initially assumed that the default PL/pgSQL environment had no concrete calls. Its rerun verified those calls separately and required deferral on explicitly empty snapshots. The pinned results of all 237 additional calls were unchanged. A second generation reproduced the checkpoint and both indexes byte for byte.

Cleanup removed 7,709 ignored Lean intermediates. The second scan found zero. All four retained executable hashes matched, and 229 typed checks passed after cleanup.
