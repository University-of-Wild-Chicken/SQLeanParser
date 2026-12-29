# PostgreSQL 16.15 query destinations, privileges and routine calls

This [checkpoint](checkpoint.json) follows the [named call and catalog replay](../2026-12-21-literals/README.md). The [definition index](definition-replay.tsv) retains the same declarations. These comparisons add namespace information, object ownership, caller descriptors or executable command values.

## Results with supplied information

The [paired comparison](focused-comparison.json) records test script and parser hashes. Each statement or declaration counts once per test context. Repeating a check with canonical SQL or another assurance mode adds no cases. A statement can recur across contexts. Previously decided cases are excluded from the table.

| Comparison | Previously deferred | Newly accepted | Newly rejected | Still deferred |
| --- | ---: | ---: | ---: | ---: |
| Query destinations | 594 | 120 | 202 | 272 |
| Roles and privileges | 2,801 | 654 | 1,651 | 496 |
| SQL records | 446 | 153 | 293 | 0 |
| PL/pgSQL dynamic commands | 464 | 333 | 131 | 0 |
| Total | 4,305 | 1,260 | 2,277 | 768 |

The new checks decide **3,537** previously deferred cases. These are focused comparisons. They do not change the number of deferred declarations in the initial database.

* [Query destinations](../../../destination-prerequisites.md#decisions-from-a-namespace-inventory) use registered relation names to decide guarded creation, duplicates and missing refresh targets. The table counts 594 prior deferrals across six namespace setups. Separately, 48 prior `3F000` errors for direct SELECT INTO TEMP now agree with the actual session schema. Of these, 36 create a table and 12 report `42P07`.
* [Roles and privileges](../../../partial-privileges.md) use role names and object facts from ownership, rename or catalog inventories. The checker preserves lookup order and can produce a new owner inventory for certain relation grants. The 2,801 cases include related statements repeated under different registrations. Open cases can need a role graph, grant chain or additional dependency facts.
* [SQL records](../../../polymorphic-records.md) compare 446 calls across two vendored and four synthetic declarations. Of 418 range calls with caller descriptors, 125 succeed and 293 fail, including 77 body mismatches. The other 28 calls return records in the SELECT list. Twelve additional boundary checks remain deferred.
* [PL/pgSQL commands](../../../plpgsql-dynamic-sql.md#protected-execute-into) compare EXECUTE INTO, USING, ordered exception handlers, diagnostics and rethrows. PostgreSQL accepts 299 of 408 invocations across 25 functions and 34 of 56 DO blocks. Seventeen additional controls retain unresolved inputs.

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

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceLiterals` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `cd8eeea75378ac65e2dce5b77cf29b20d8e8735024ec413b9344b0db4a120dc9`. The warning-as-error build, both Lean test suites, 1,566 Python tests and 89 fixture and review checks passed. The trust audit covered 47,699 theorems and matched 1,051 inputs and 1,046 compiled artifacts.

All 504 integration checks passed in the complete run. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 11,504 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup.
