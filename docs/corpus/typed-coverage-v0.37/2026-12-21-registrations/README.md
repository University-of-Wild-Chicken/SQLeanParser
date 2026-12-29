# PostgreSQL 16.15 variadic SQL, dynamic rows and catalog changes

This [checkpoint](checkpoint.json) follows the [destination and routine replay](../2026-12-21-destinations/README.md). The [definition index](definition-replay.tsv) retains the same declarations. The additional registrations describe session identity, storage defaults, column permissions, variadic arguments and dynamic command values.

## Results with supplied information

The [paired comparison](focused-comparison.json) records test script and parser hashes. Each statement or declaration counts once per test context. Repeating a check with canonical SQL or another assurance mode adds no cases. A statement can recur across contexts. Previously decided cases are excluded from the table.

| Comparison | Previously deferred | Newly accepted | Newly rejected | Still deferred |
| --- | ---: | ---: | ---: | ---: |
| Namespace lookups | 272 | 0 | 54 | 218 |
| Ownership lookups | 496 | 0 | 24 | 472 |
| Destination registrations | 434 | 171 | 259 | 4 |
| Owner ACL transitions | 1,083 | 843 | 240 | 0 |
| Variadic SQL calls | 214 | 122 | 92 | 0 |
| PL/pgSQL commands | 452 | 393 | 59 | 0 |
| Total | 2,951 | 1,529 | 728 | 694 |

The checker decided **2,257** previously deferred cases. Of those, 78 came from the two preceding comparison suites and 2,179 from the four new suites. They do not change the number of deferred declarations in the initial database.

* [Namespace lookups](../../../destination-prerequisites.md#decisions-from-a-namespace-inventory) reject 12 unbound sources or columns before testing the destination. Alias count, ON COMMIT, CREATE authority and storage checks reject another 42 commands. The earlier result digests are reconstructed from the exact changed cases.
* [Ownership lookups](../../../partial-privileges.md) reject eight missing sequence attributes under each of three registrations. The 24 new errors are all `42703`.
* [Destination registrations](../../../destination-prerequisites.md#registering-a-new-destination) check creation, guarded skips and planning in five setups. The 171 successes include 115 new stores. Four REFRESH requests still require relation metadata. Seven uncertainty checks sit outside this comparison.
* [Owner ACL transitions](../../../owner-acl-transitions.md) compare the resulting object and column grants under three inventory representations. They include revoking a relation privilege that also affects column grants. Seventeen controls still require more facts.
* [Variadic SQL](../../../polymorphic-nulls.md#variadic-sql-calls) covers 138 calls across six upstream declarations and 76 calls across two additional declarations. The checks distinguish explicit VARIADIC arrays, expanded positional arguments and a NULL array passed to a strict function. Ten controls remain deferred.
* [PL/pgSQL commands](../../../plpgsql-dynamic-sql.md#protected-return-query-execute) cover 332 invocations across 17 set-returning functions. Of those, 273 succeed and 59 let an exception escape. In a separate 120 invocations across 15 helpers, the function catches a failure and returns its SQLSTATE as text. Those are successful calls. Sixteen controls retain open inputs.

## Body coverage

The [open index](open-obligations.tsv) retains 90 SQL declarations that need polymorphic argument bindings and 48 PL/pgSQL occurrences. Of the latter, 41 named declarations fail before the body can be checked and seven inline blocks fail before execution. The [supplied-catalog comparison](plpgsql-catalog-bodies.json) retains the original 56 PL/pgSQL programs, including eight whose delayed compilation failures were resolved in the [compiler replay](../2026-12-21-compilation/README.md).

| Body population and context | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| 434 SQL declarations, initial catalog | 163 | 181 | 90 |
| 585 direct PL/pgSQL declarations and blocks, initial catalog | 311 | 226 | 48 |
| 434 SQL declarations, [empty table list](../2026-12-19-settings/explicit-sql-replay.json) | 160 | 83 | 191 |
| 585 direct PL/pgSQL declarations and blocks, empty table list | 203 | 157 | 225 |

Two additional psql templates give one rejection and one conditional result in the explicit replay.

## Generated inputs with an empty table list

The [input comparison](input-comparison.json) uses `{"tables":[]}` and repeats the checks with an empty `rawModeVariables` list. It reproduces all earlier decisions and diagnostics. Every deferred case carries a structured contract. None of the additional caller descriptors, command values or object inventories are present in this comparison.

| PostgreSQL-accepted generated inputs | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| 6,204 nonempty default-mode scripts | 566 | 3,171 | 2,467 |
| 462 type names | 103 | 10 | 349 |

## Replay

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceDestinations` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `230f17ade30688ad435be907c02c54c243f7d5a30ef4b95c1d1e5fcdd6275321`. The warning-as-error build, both Lean test suites, 1,566 Python tests and 89 fixture and review checks passed. The trust audit covered 48,011 theorems and matched 1,058 inputs and 1,053 compiled artifacts.

All 508 integration checks passed in the complete run. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 11,581 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup.
