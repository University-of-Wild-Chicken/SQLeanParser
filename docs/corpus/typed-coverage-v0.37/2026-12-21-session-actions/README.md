# PostgreSQL 16.15 session actions, schema moves and routine calls

This [checkpoint](checkpoint.json) follows the [routine lookup and assignment replay](../2026-12-21-routine-lookup/README.md). The new comparisons resolve **4,765 previously deferred cases** in six comparisons. Five of these arise with an empty table list. Other contexts supply session, catalog or invocation details.

## Paired comparisons

The [comparison](focused-comparison.json) counts each invocation or statement once per test context. Source and canonical spellings count together. A repeated SQL string in a different context can have a different outcome. Rejections in the invocation tests include failures during binding, row transfer and execution under the supplied inputs. A rejected call does not establish that PostgreSQL would reject its declaration.

| Comparison | Previously deferred | Newly accepted | Newly rejected | Reopened | Deferred now |
| --- | ---: | ---: | ---: | ---: | ---: |
| Role changes | 865 | 347 | 518 | 0 | 0 |
| Temporary schemas | 339 | 0 | 339 | 0 | 0 |
| Schema privileges for extension placement | 80 | 12 | 68 | 0 | 0 |
| Unmarked routine arguments | 288 | 76 | 212 | 0 | 0 |
| Ordering and DISTINCT | 1,880 | 624 | 1,256 | 0 | 0 |
| PL/pgSQL domain arrays | 1,313 | 738 | 575 | 0 | 0 |
| Total | 4,765 | 1,797 | 2,968 | 0 | 0 |

* [Role actions](../../../session-actions.md) cover current-user changes with no role inventory, effects under a supplied session and refusals under three ownership registrations. Of the 347 successes, 160 changed a catalog.
* [Temporary namespace checks](../../../temporary-moves.md) distinguish unallocated source aliases, destination initialization, privileges and the prohibition on relocating ordinary objects.
* [Extension privileges](../../../extension-acl.md) use default and explicit ACLs, including inherited grants, PUBLIC and quoted role names. An unresolved physical move remains open.
* [Routine references](../../../signature-order.md) constrain unobserved output positions using the order and multiplicity of inputs. Two further controls show why some complete lists still matter.
* [Ordering and DISTINCT](../../../polymorphic-order.md) check calls across 105 polymorphic functions, including 100 upstream declarations. Rejections include errors in binding, filtering and sorting as well as execution.
* [Domain arrays](../../../plpgsql-domain-arrays.md) check six upstream functions and four inline blocks. There are 82 inline contexts. Another 135 inputs fail admission to the declared domain and 15 controls lack usable facts. Those 150 are outside the resolved total.

The [original schema move comparison](../../../partial-moves.md) has 12 cases open out of 1,470, down from 36. Temporary schemas account for 21 of these changes and argument order for three. The [original extension comparison](../../../routine-lookup.md#extension-destinations) has three cases open out of 108, down from eight. Both comparisons keep their earlier denominators and are excluded from the six-row total. The initial-catalog body counts are unchanged.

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

The [input comparison](input-comparison.json) uses `{"tables":[]}` and repeats the checks with an empty `rawModeVariables` list. Both forms resolve the same five previously deferred current-role commands. They preserve all earlier decisions and their diagnostics. These five also appear in the role comparison above. Every deferred case carries a structured contract. None of the additional caller descriptors, command values or object inventories are present in this comparison.

| PostgreSQL-accepted generated inputs | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| 6,204 nonempty default-mode scripts | 571 | 3,171 | 2,462 |
| 462 type names | 103 | 10 | 349 |

## Replay

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceRoutineLookup` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `4d4fb847579106f504dee5c2733ad4b7542a2ff006ba212283be8d33d7182f3e`. After two interruptions, the warning-as-error build completed all 2,221 jobs. Both Lean test suites, 1,566 Python tests and 89 fixture and review checks passed. The trust audit covered 50,075 theorems and matched 1,115 inputs and 1,110 compiled artifacts.

All 29 focused and 541 integration checks passed. The six new comparisons used the same test scripts and observations with the previous and current binaries. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 12,211 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup.
