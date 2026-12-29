# Missing relation targets in RENAME, COMMENT and SECURITY LABEL

With a complete standalone table list, a missing relation can rule out
a write to it or to one of its members. The position of `IF EXISTS`
matters. The following commands use `{"tables":[]}` and a stable top-level
PostgreSQL 16.15 session.

| Command | Result |
| --- | --- |
| `ALTER TABLE IF EXISTS t RENAME COLUMN a TO a` | The table guard skips the absent target. No column lookup takes place. |
| `ALTER POLICY IF EXISTS p ON t RENAME TO q` | The policy guard still requires a table. |
| `ALTER TABLE IF EXISTS private.t RENAME TO t` | Open. Access to the schema can fail before a skip. |
| `COMMENT ON COLUMN t.x IS NULL` | Removing a comment requires a physical column on a relation. |
| `COMMENT ON CONSTRAINT c ON t IS 'key'` | The table must exist. A domain constraint uses a different lookup. |
| `SECURITY LABEL ON TABLE t IS NULL` | No provider can resolve the absent target. Provider selection may fail first. |

## Catalog assumption

The [table inventory check](closed-alter.md#what-the-table-list-must-cover)
requires the standalone tables, named key indexes and stock names to
cover **every possible relation name** on the effective search path or
in the requested schema. This includes temporary objects, views, foreign
tables, sequences, partitions and indexes. Omitting a visible object can
invalidate a result. Use the corresponding complete object inventory if
the list is partial. An empty `rawModeVariables` list is optional.

A represented name leaves these checks open. The compact check also
defers on database qualification, reserved schemas or `pg_` names.
Existing collision and malformed target diagnostics take precedence.
The richer [rename](rename-prerequisites.md),
[description](object-comments.md) and
[label](security-label-prerequisites.md) contracts retain their own
lookup and permission rules.

## Evidence and native comparison

The [Lean proofs](../SQLean/ClosedObjectTarget/Spec.lean) consider every
richer catalog satisfying the name coverage premise. They show that a
mandatory lookup cannot yield the relation object required by a successful
certificate. A guarded unqualified relation rename instead has a certificate
preserving the full projection for every legal catalog that registers
the lookup name as closed. The [checker](../SQLean/ClosedObjectTarget/Checker.lean)
retains the existing prerequisite fields and records `closed-relations`
and `missingRelation`. A skip reports `skipped` and `catalogUnchanged`.
A refutation leaves the first SQLSTATE open.

The [replay](../scripts/check_closed_object_targets_cli.py) pins 282
accepted upstream statements and 146 generated pairs. The table counts
previously unsupported inputs decided with `{"tables":[]}`. The remaining
99 upstream and 99 generated reports stay unchanged.

| Result | Upstream | Generated |
| --- | ---: | ---: |
| Guarded rename skipped | 8 | 20 |
| `rename.missing_relation` | 56 | 0 |
| `comment.missing_relation` | 47 | 9 |
| `object_address.missing_relation` | 24 | 8 |
| `security_label.missing_relation` | 48 | 10 |
| Total | 183 | 47 |

The replay compares source and canonical SQL in both assurance modes.
A fresh PostgreSQL 16.15 database accepts the 28 skips. The other 202
cases return `42P01` for missing relations, `3F000` for missing schemas
or `22023` during provider selection. With the dummy provider loaded,
54 of the 58 label requests reach a missing relation, one hits a missing
schema and three still fail provider selection. The tests also create
a temporary table and check that visible names keep the compact rule
from claiming a missing target.
