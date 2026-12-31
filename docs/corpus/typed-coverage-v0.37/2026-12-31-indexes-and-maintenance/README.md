# Index definitions and maintenance on PostgreSQL 16.15

The [nine-table inventory](../2026-12-29-installed-targets/pending-tables.json)
supplies ordinary tables from the PostgreSQL regression suite. This
replay adds specific facts about indexes, tablespaces, ownership and
access. Each test starts from a disposable database. The drivers check
source and printed SQL through the public typed interface and compare
the two assurance levels.

## Index definitions

The [16 regression indexes](supplied-indexes.json) use independent
snapshots with no pre-existing indexes. Each successful CREATE is
checked against PostgreSQL's index catalog and rolled back.

| Facts supplied | Valid | Deferred |
| --- | ---: | ---: |
| Table descriptors | 0 | 16 |
| Tables and empty index state | 12 | 4 |
| Tables, empty index state and live tablespace layout | 16 | 0 |

The previous parser decided 15 with the full layout. The remaining
case creates a hash index on a `name` column with `fillfactor=10`.
The [definition contract](../../../../SQLean/IndexDefinitionContract/Spec.lean)
checks one key, its class and collation, the storage options and the
restrictions on ordering, uniqueness and included columns. Of 35
additional controls, 11 pass, 21 fail and three remain open. Eight of
the valid controls explicitly name the public schema. For these, the
driver supplies the namespace and visibility observed in PostgreSQL.
It also checks that all eight defer with the original schema-less
table descriptors. The three open cases require further class lookup
or decimal storage option handling.

The [scalar class replay](hash-index-classes.json) pairs 20 column
types with the default choice and each of the 41 stock hash operator
classes in `pg_catalog`. The earlier binary deferred all 840. PostgreSQL
admits 52 and rejects 788 with SQLSTATE `42804`. The driver inspects
the actual class on successful builds, including `oid_ops` on an
integer column. The counts describe these generated pairs.

The [name and permission checks](supplied-index-names.json) exercise
successive CREATE, IF NOT EXISTS and duplicate attempts. A successful
creation updates a closed projection of relation names when it covers
the new name. A skipped creation preserves the projection. The checks
also cover a custom class hiding a stock class, a non-owner and
operator-class parameters whose validation follows name collision
handling. The checker defers physical definitions when supplied facts
contradict its ownership or class assumptions.

## Maintenance

The [maintenance replay](regression-maintenance.json) covers one
ANALYZE, five VACUUM and four VACUUM ANALYZE statements. The
[maintenance rule](../../../../SQLean/MaintenanceContract/Targets.lean)
now handles the bare ANALYZE flag on a VACUUM target list. With
privilege and maintenance access facts, all ten requests have decisions
for the owner and for a non-owner. Four non-owner cases were previously
deferred. PostgreSQL warns and skips the inaccessible tables. The
driver compares the reported work and skips with warnings and changes
in PostgreSQL's table statistics.

Controls check missing and repeated columns, missing relations,
repeated targets, explicit flag values and active transactions.
The static judgment describes scheduled work. A later column error
can occur after VACUUM has already changed table statistics.

## Scope and verification

The [572 non-SELECT inputs](nonselect.json) still have 168 deferrals
with tables alone and 149 when an empty routine registry is supplied.
Neither configuration supplies the additional index or access facts.
The [empty-table replay](supplied-statements.json) records unchanged
decisions for 37,385 accepted source statements. The two populations
overlap.

[Verification](verification.json) records executable hashes, paired
drivers and the checks repeated after cleanup. The
[workflow](../../../../.github/workflows/ci.yml) includes the four
index and maintenance drivers.
