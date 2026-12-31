# Index definitions with supplied tables

The [non-SELECT replay](nonselect.json) now decides all 16 previously
deferred index definitions in this set. The input population is 572
upstream statements that mention one of nine supplied tables. Each
statement starts from the same snapshot. The first row uses the tables
alone and the second also supplies an explicitly empty public routine
registry.

| Catalog | Previous decisions | Valid | Invalid | Deferred | Decisions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Tables | 442 | 369 | 89 | 114 | 458 |
| Tables and empty public routine registry | 485 | 382 | 119 | 71 | 501 |

All changes are from deferred to valid. Positions below are zero-based
in the replay and refer to the pinned
[create_index.sql](../../../../fixtures/statement_families/sources/postgres/src/test/regress/sql/create_index.sql).

| Positions | Source lines | Definitions |
| --- | --- | --- |
| 48–59 | 12, 14 and even lines 18–36 | B-tree keys on `onek`, `tenk1` and `tenk2`, including an ordered pair of integer keys and a guarded creation |
| 60–62 | 56–63 | Partial B-tree indexes on `onek2` with integer and name comparisons |
| 63 | 375 | Hash index on `tenk1.stringu1` using `name_ops` and fillfactor 10 |

## Reading the certificate

The [Lean checker](../../../../SQLean/SuppliedIndexDefinition.lean)
uses the existing index definition certificate and proves that the
same entry is valid for every legal layout in which this command uses
the database default tablespace. It checks that such a layout exists.
The CLI returns the index descriptor, predicate and `IF NOT EXISTS`
flag. It leaves the database identity, physical allocation and
successor catalog unspecified.

The compact profile assumes an owner allowed to create the index,
stock lookup, ordinary public heaps, no temporary shadows or
descendants, and no additional relations competing for the index
name. It covers named, nonunique, nonconcurrent B-tree and hash
definitions over supported integer and name columns. It checks
operator classes, key order, collations, the restricted predicate and
storage options. Explicit index and tablespace inventories keep their
existing checks. An incomplete inventory stays outside this profile.

For example, position 49 uses the same name as position 48. Replaying
49 independently creates a fresh index. With the earlier index present,
the guard skips creation. The [stored target checks](../../../../scripts/check_stored_targets_cli.py)
also verify a request on column `b` while the name belongs to an
existing index on column `a`. PostgreSQL keeps the old key.

## Verification

The [driver](../../../../scripts/check_supplied_indexes_cli.py)
compares original and canonical SQL against PostgreSQL 16.15 at
both assurance levels. Of 80 catalog and statement combinations,
37 gain a decision and 43 retain their prior reports. The gains
include the same 16 definitions under both catalogs and five checks
with explicit public qualification. The [results](supplied-indexes.json)
also retain the 51 full-inventory results and cover eight qualified
controls. The guards for ownership, occupied names and guarded skips
check `42501`, `42P07` and successful execution respectively. A
separate partial index on a `name` column preserves its supplied
`POSIX` collation.

The driver runs 331 typed checks, 560 direct assurance checks and
110 native checks. The [Lean tests](../../../../Tests/SuppliedIndexDefinition.lean)
exercise the certificate and its boundaries. The
[empty supplied table replay](supplied-statements.json) covers a
separate population of 37,385 statements. The [verification record](verification.json)
lists local tests, executables and the post-cleanup comparisons.
