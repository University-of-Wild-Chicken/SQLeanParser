# Named integer CHECK constraints on PostgreSQL 16.15

The upstream `alter_table.sql` statement at line 288 adds a named
`CHECK (unique1 >= 0)` to `onek`. It is position 32 in the
[non-SELECT replay](nonselect.json). With a detailed snapshot of the
empty table, the parser now derives a validated constraint. On a
populated table the result can depend on stored values.

| Supplied evidence for the same statement | PostgreSQL | Static result |
| --- | --- | --- |
| Empty independent heap | Success | Valid, constraint validated |
| Populated heap, no values supplied | Success with `0, NULL`, error with `-1, NULL` | Deferred in both cases |
| Complete column containing only NULLs | Success | Valid, constraint validated |
| Complete column with a negative value | `23514` | Invalid, no successor |
| Same name as an existing local CHECK | `42710` | Invalid, no successor |

The [compact nine-table snapshot](../2026-12-29-installed-targets/pending-tables.json)
does not establish table ownership, dependencies or occupancy. Its
572 non-SELECT results remain unchanged, with 438 decisions for tables
alone and 464 with an explicitly empty public routine registry.
The [empty catalog replay](supplied-statements.json) also preserves
all 37,385 earlier outcomes.

## Evidence and boundaries

[Creation and alteration](../../../../SQLean/DDLContract/Spec.lean)
share a typed comparison, signed constant parser and stock operator
identities. The [ALTER rule](../../../../SQLean/RelationAlterContract/Spec.lean)
resolves the attribute in the physical descriptor. After an earlier
column is dropped, the test's live attribute retains number 2 even
though it is first in the list of live columns. The proof distinguishes a successful
scan from a row that makes the condition false. An unvalidated CHECK
requires a well-typed definition but skips the scan.

The [input contract](../../../relation-alter-prerequisites.md#named-integer-check-constraints)
documents `int4Values` and the independent heap assumptions. Omitted
values, inconsistent evidence, a missing owner or missing physical
metadata cannot justify an ordinary scan of existing rows.
The [Lean tests](../../../../Tests/RelationAlterations.lean) also
check that dropping a column removes its evidence. The successor
records projected constraint flags. The bound expression is reported
on the addition itself.

## Verification

The [driver](../../../../scripts/check_alter_int4_check_cli.py) obtains
both the source and canonical SQL for each case. Its 54 native checks
compare PostgreSQL errors, relation state, physical attribute numbers,
operator identities, signed constants, operand order and validation
flags. Each experiment rolls back and checks its original snapshot.
The two runs without supplied values deliberately use identical
projected metadata for different contents.

The [CLI report](alter-int4-check.json) separates previously accepted
snapshot formats from the new optional column input. Its 58 contexts
exercise 116 typed reports and 232 direct checks across both assurance
tiers.

| Context group | Count | Result |
| --- | ---: | --- |
| Existing format, previously deferred | 12 | 9 valid and 3 invalid |
| Complete column values | 13 | 7 valid and 6 invalid |
| Incomplete or inconsistent evidence | 6 | Deferred |
| Unknown input field | 1 | Invalid catalog format |
| Compact and legacy controls | 26 | Previous reports retained |

The earlier binary rejected the new JSON field during decoding.
Only the first row counts as newly decided cases on existing input
formats. The [verification record](verification.json) identifies the
tested executables, source files and independent replays.
