# Named VACUUM and ANALYZE targets

All six grammar pairs carry `maintenance-target-prerequisites` on tables-only inputs. The [closed lookup](maintenance-contract.md#missing-required-relations) rejects all six with an explicit empty list. Supplying the target reopens the ownership and column checks. The optional `maintenanceAccess` record augments `privilegeState` for plain named targets. It supplies `superuser`, `ownedRoles` for effective owner privileges and `closedRelations` for complete ordinary-table lookup. The object inventory includes the current database and its owner.

Name resolution precedes per-table column checks. An unauthorized actor can receive a warning-only skip before a missing or repeated column is examined. The report separates `maintenanceWork` from `skippedMaintenance`, preserving repetitions in each list. A nonempty option list continues to use the original option and owner checks.

`scripts/check_maintenance_production_pairs_cli.py` executes both spellings against seven private PostgreSQL inventories. It compares SQLSTATEs, warning counts, selected targets, columns and repeated requests. The fixtures include direct and inherited database ownership, a non-owner, a missing table and a renamed column.
