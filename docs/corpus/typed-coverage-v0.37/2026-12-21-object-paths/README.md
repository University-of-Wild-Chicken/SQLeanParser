# PostgreSQL 16.15 object lookup, privileges and routine calls

This [checkpoint](checkpoint.json) follows the [type lookup and polymorphic function replay](../2026-12-21-type-paths/README.md). The new comparisons supply a partial catalog, a routine declaration and call, or concrete array types.

## Changes with supplied inputs

Each row in the [comparison](focused-comparison.json) counts one test case per supplied context. Source and canonical spellings count together. Reusing SQL across catalogs can produce different outcomes. The five comparisons resolve **3,677 previously deferred cases**. The last row also retains 21 previously accepted array assignments.

| Comparison | Previously deferred | Newly accepted | Newly rejected | Reopened | Deferred now |
| --- | ---: | ---: | ---: | ---: | ---: |
| Object paths | 142 | 6 | 95 | 0 | 41 |
| Conversion comments | 298 | 43 | 179 | 0 | 76 |
| Grant and revoke | 1,038 | 363 | 675 | 0 | 0 |
| SQL procedure calls | 1,741 | 744 | 997 | 0 | 0 |
| PL/pgSQL targets and assignments | 575 | 325 | 250 | 0 | 0 |
| Total | 3,794 | 1,481 | 2,196 | 0 | 117 |

* [Object paths](../../../address-lookup.md) can fail before PostgreSQL needs a constraint, trigger, rule, policy or type pair. An owner can comment on a large object independently of the compatibility setting. A nonowner may still need it.
* [Conversion comments](../../../cast-transform-ddl.md#comments-on-conversions) read the endpoint types and ownership of a cast or transform. A successful comment needs the conversion row's OID. The 76 controls cover unreported OIDs, conflicting registrations, invalid identities and incomplete lookup scopes.
* [Object privileges](../../../symbolic-privileges.md) include 363 allowed commands. PostgreSQL changed the ACL in 234 of them. The other 675 commands fail on the grant option for PUBLIC or on access.
* [SQL procedures](../../../polymorphic-procedures.md) include 923 calls to four upstream definitions and 818 calls to twelve additional procedures. CALL uses the argument types in OUT positions during lookup, then supplies only input and INOUT values to the body.
* [PL/pgSQL targets](../../../plpgsql-targets.md) cover 560 calls to 18 functions and 36 numeric array assignments. Of the 310 calls that pass the static contract, 298 execute successfully. The other twelve fail at execution, three with SQLSTATE `22000` and nine with `22003`.

Two existing comparisons are reported separately because cases can recur. The 1,008 address and schema move contexts gain two approvals and 27 rejections, leaving 204 deferred. The 2,801 partial privilege contexts gain 48 approvals, leaving 298 deferred. Those 48 also appear in the new privilege comparison.

Of the 204 deferred address cases, 120 change extension membership, 62 comment on casts or transforms, 11 refer to attached objects and 11 require more namespace information. One of the namespace moves targets an extension.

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

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceTypePaths` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `f9f0fdde55c271ff5199b308ebcf14f5d9a14d73eccdbd1db0ed04bfc9c4ad1e`. The warning-as-error build, both Lean test suites, 1,566 Python tests and 89 fixture and review checks passed. The trust audit covered 48,731 theorems and matched 1,080 inputs and 1,075 compiled artifacts.

All 521 integration checks passed in the complete run. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 11,823 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup.
