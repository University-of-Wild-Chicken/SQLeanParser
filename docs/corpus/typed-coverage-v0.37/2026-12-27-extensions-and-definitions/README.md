# PostgreSQL 16.15 extension types, role memberships and definitions

With an explicit empty table list the checker decides **32,796 of
37,385** accepted upstream statements (87.7%). The [previous
parser](../2026-12-27-query-bindings-and-routines/README.md) deferred
817 of those decisions. The new contracts record the bindings they
need, including the type or routine whose lookup might fail earlier
in a fresh database.

## Static decisions with an empty table list

The [statement replay](supplied-statements.json) checks distinct SQL
strings with `--postgres-typed` and `{"tables":[]}`. Each statement
starts from the same snapshot. Earlier commands do not populate
the catalog for later ones. Both positive and negative judgments
can depend on the external conditions in the report.

| Result | Previous parser `b9521ceb` | Current parser `8d5d98b9` | Change |
| --- | ---: | ---: | ---: |
| Valid | 12,096 | 12,752 | +656 |
| Invalid | 19,883 | 20,044 | +161 |
| Deferred | 5,406 | 4,589 | −817 |
| Decided | 31,979 | 32,796 | +817 |

Every changed input was previously deferred. The other 36,568 kept
their status, first diagnostic code, output columns and collations.
The [remaining cases](remaining-by-node.tsv) include 1,836 SELECTs,
335 table definitions, 224 DROP statements and 192 routine definitions.
For SELECTs, the largest groups need function signatures (836), cast
types (431) or table function descriptors (222).

## What changed

Each row counts statements with the indicated first diagnostic in the
previous replay. The two decision columns count only new results.
The last column includes statements outside the narrower native checks.

| Previous diagnostic | Previously deferred | Valid | Invalid | Still deferred |
| --- | ---: | ---: | ---: | ---: |
| [type_catalog_missing](type-projection.json) | 449 | 258 | 110 | 81 |
| [literal_input](search-projection.json) | 152 | 151 | 0 | 1 |
| [role.catalog](membership-actions.json) | 242 | 87 | 2 | 153 |
| [callable_definition.coverage](callable-actions.json) | 188 | 129 | 24 | 35 |
| [routine_signature](sql-signature-actions.json) | 67 | 31 | 25 | 11 |
| Total | 1,098 | 656 | 161 | 281 |

- [Named literal casts](../../../type-projection.md) require the
  specified extension input procedure or named range type. For
  example, mismatched cube dimensions cause `22P02` once `cube` resolves.
- [Text search](../../../search-projection.md) records which dictionary
  or configuration must be visible at each call. Supplying the returned
  binding produces the same column type and collation.
- [Role membership](../../../membership-actions.md) gives the required
  grant authority and exact edge changes. Explicit grants involving
  `pg_database_owner` at either endpoint are excluded.
- [Operators and aggregates](../../../callable-actions.md) require the
  specified support functions and types. The checks reproduce 23
  `42P13` errors and one `42601` error.
- [SQL routine validation](../../../sql-signature-actions.md) uses
  explicit application type layouts with body checking enabled.
  Twenty-five bodies require a missing relation and fail with `42P01`
  after their signatures resolve.

## Other catalog assumptions

The fresh PostgreSQL catalog still yields 9,570 valid and 27,815
invalid judgments for the same 37,385 statements. Of the 817 changed
inputs, 41 succeed there and 776 fail. Missing objects account for
679 `42704` errors, 64 `42883` errors and nine `3F000` errors.
The other 24 failures are operator and aggregate definition errors.

The body checks count occurrences, including repeated definitions.
Registration alone does not establish first-use validity. The SQL
comparison checks all 434 bodies in source and canonical form. All
56 changed judgments previously lacked signature information.
The PL/pgSQL body reports are unchanged.

| Body and environment | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| SQL, explicit empty table list | 282 | 110 | 42 |
| SQL, fresh catalog | 163 | 181 | 90 |
| PL/pgSQL, explicit empty table list | 219 | 162 | 204 |
| PL/pgSQL, fresh catalog | 311 | 226 | 48 |

## Generated grammar probes

The [production pair replay](production-pairs.json) contains 18,429
generated inputs across six modes. With explicit empty table and raw
variable lists, the 6,204 accepted nonempty scripts yield 952 valid,
3,624 invalid and 1,628 deferred results. These inputs are separate
from the upstream statement population.

Generated witnesses exercise 3,283 source-reachable productions.
Accepted typed witnesses cover 3,200. The combined witnesses, upstream
SQL and targeted controls cover 3,273, with ten exclusions tracked
separately. This measures individual productions. It does not establish
coverage of every combination of constructs or every embedded body.

## Verification

The upstream comparison uses PostgreSQL 16.15 at commit
`f0595c3d839debdb140903621c1b44a4f4d86256`. It covers 37,807 distinct
inputs across 286 files. All 37,385 accepted statements have typed
trees and canonical SQL that PostgreSQL accepts. The comparison found
34,147 equal native raw trees. Of the 422 rejected statements, 393
failed the grammar and 29 had typed rejections.

The [local verification record](verification.json) identifies the
executables, Lean inputs, fixtures and report hashes. The warning-as-error
build, both Lean suites, compiled trust audit, 1,577 Python tests,
89 fixture and review checks and 58 integration checks passed.
An independent replay of both executables reproduced the statement
comparison byte for byte. After cleanup, 252 typed probes and 864
source and canonical pairs passed against the retained executable.
