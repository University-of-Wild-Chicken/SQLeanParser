# PostgreSQL 16.15 initial catalog replay

The public parser produced typed statements for all 37,385 distinct SQL slices accepted by PostgreSQL across 286 pinned source files. The [checkpoint](checkpoint.json) records the executable, server, grammar and thirteen report hashes. The [coverage guide](../../../postgresql-16-typed-coverage.md) includes the reproduction commands and the assumptions used for each comparison.

## Same-input static decisions

| Default context | [Previous](../2026-12-15-bodies/checkpoint.json) | Current | Change |
| --- | ---: | ---: | ---: |
| Valid | 4,530 | 5,575 | +1,045 |
| Invalid | 13,357 | 19,464 | +6,107 |
| Unsupported | 19,498 | 12,346 | −7,152 |

The comparison matches distinct inputs by SQL hash. Every earlier decision kept its status. The [native replay](postgresql-static-progress.json) covers 8,668 decisions added since December 11, including all 1,516 previous results. Each input has a source and a canonical rendering. The two renderings count as one decision.

| Newly decided input | Valid | Invalid | Native check |
| --- | ---: | ---: | --- |
| CREATE TABLE | 960 | 1,547 | Namespace, table, column and storage projections or SQLSTATE |
| Other utilities | 85 | 4,487 | Skip notices and unchanged namespace projection or SQLSTATE |
| SQL routines | 0 | 73 | Registration SQLSTATE, matched to the definition replay |

The implicit catalog describes a freshly initialized database with an empty public schema, stock catalogs, the default search path and PL/pgSQL installed. Supplying a catalog disables this fallback. PostgreSQL can accept the same SQL once its dependencies exist. The replay uses an isolated cluster. Utility commands run in rolled-back transactions except for transaction-prohibited concurrent operations on missing relations.

The table comparison preserves the order of the search path, maps a backend-specific temporary schema to `pg_temp`, and checks declared array rank independently of the array type OID. It covers the stored projection defined by the table contract. Locale-specific collation availability can require an explicit snapshot.

The [production pairs](production-pairs.json), [raw parser action fixtures](native-raw-actions.json), [session settings](vendored-guc-contracts.json) and other catalog scenarios overlap this population. Their totals are separate.

## Routines and anonymous blocks

The [definition replay](definition-replay.tsv) compares 434 SQL creations, 505 PL/pgSQL creations and 82 inline compilation outcomes with native PostgreSQL. The execution checks below can need additional catalog or invocation information even after successful registration.

| Independent body check | Valid | Invalid | Unsupported |
| --- | ---: | ---: | ---: |
| SQL | 156 | 146 | 132 |
| PL/pgSQL including two psql templates | 189 | 146 | 252 |

The 73 SQL gains are the same statements counted in the whole-source table. The failures comprise 64 missing types, three missing schemas, two invalid headers and four missing relations. Eleven of these declarations also pass with a supplied row descriptor and match the selected native calls. [Signature controls](../../../../scripts/check_routine_signature_types_cli.py)

The PL/pgSQL checker resolved nine more bodies. Seven register and then fail at a missing relation on invocation. Another requires a table for a %ROWTYPE declaration during registration. The newly certified `rttest()` returns 10, 20, 10 and 20 in order through static and dynamic VALUES. [Query controls](../../../../scripts/check_plpgsql_query_value_cli.py) · [Dynamic SQL controls](../../../../scripts/check_plpgsql_dynamic_cli.py)

Among the unresolved bodies, 90 SQL and 18 PL/pgSQL declarations require polymorphic argument types. All 108 retain their [selected concrete call results](polymorphic-source-calls.json). These observations cover one signature per declaration.

## Remaining obligations

The 12,346 unsupported whole statements include 1,899 function signature checks, 1,360 table function descriptors and 1,103 cast types. Those diagnostic classes indicate where checking stopped. Resolving a signature may reveal a second obligation.

Of the 132 unresolved SQL routines, 42 still lack a body decision after setting aside the 90 polymorphic cases. For the 252 PL/pgSQL cases, 217 are named routines and 35 are anonymous blocks. Forty-nine of those named declarations and seven of those blocks already have native rejections during registration or compilation. A matching compiler rejection provides no execution result.

## Local verification

The four Lean targets built with warnings treated as errors. Both Lean test executables, the compiled trust audit, 89 fixture checks and 1,453 Python unit tests passed locally. The application replay matched all 268 certified descriptors among 276 inputs.

A separate comparison ran both assurance tiers on the 7,152 new source statements. Every accept or reject verdict agreed. The checked tier used the earlier `sqlean-expanded-v0` profile for 420 statements. This affected the profile for 151 successes and returned the generic `expanded.rejected` diagnostic for 269 rejections. The static comparison uses the contract results.

The local integration run passed 246 of 247 checks on the first attempt. The remaining test expected a duplicate SQL input parameter name to be unsupported. The revised test requires `42P13` and includes a SQL function returning the trigger pseudotype. Its rerun matched all 217 original and canonical SQLSTATEs on the same executable. These results are local.

After verification, cleanup removed 7,335 ignored Lean intermediates. A follow-up scan found none. All four executable hashes remained unchanged. The retained CLI reproduced a missing relation error and an unchanged catalog for an absent guarded target.
