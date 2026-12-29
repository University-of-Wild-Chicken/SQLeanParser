# PostgreSQL maintenance statements

`VACUUM` and `ANALYZE` have a public typed AST for both legacy keywords and parenthesized option lists. The contract folds options in source order, as PostgreSQL does for repeated options. It checks Boolean and integer values, parallel worker bounds, buffer sizes, FULL and ANALYZE interactions, explicit column lists, database statistics options and the current transaction phase. Named targets resolve through an effective search path against the supplied relation and direct-ownership inventory. The certificate records a database-wide request or the ordered relations and columns requested. PostgreSQL chooses the physical pages and statistical samples at execution. [Option and selection rules](../SQLean/MaintenanceContract/Spec.lean) · [100 source round trips and 64 native checks](../scripts/check_maintenance_cli.py)

`CLUSTER` and `REINDEX` share PostgreSQL’s index and relation namespace. The contract takes a second registry identifying each index’s table, current clustering flag, access-method support, validity and partial-index status. `CLUSTER table USING index` checks that the named index belongs to that table and derives its new clustering flag. `CLUSTER table` resolves the previously marked index. `REINDEX` certifies the requested ordinary indexes, with transaction checks for concurrent and multi-relation forms. Tablespace moves, partition hierarchies, system catalogs’ individual index identities and rebuild failures remain external. The native gate compares clustering flags and the identities of index files PostgreSQL actually replaced. [Index maintenance rules](../SQLean/MaintenanceContract/IndexSpec.lean) · [76 source round trips and 44 native checks](../scripts/check_index_maintenance_cli.py)

The ordinary relation inventory uses `privilegeState`. The index registry uses `indexMaintenance` and returns `outputIndexMaintenance`. The CLI reads the optional transaction context from `--transaction-state` and otherwise assumes an idle, top-level backend.

## Missing required relations

A compact table list can settle a negative lookup when it covers every
relation name in the searched schemas. The [lookup proof](../SQLean/MaintenanceContract/TargetLookup.lean)
includes the names of supplied tables and named key indexes as well as
PostgreSQL's stock catalog relations. The assumption covers temporary
objects and every relation kind. It requires stable names through lookup.
An explicit transaction or a richer catalog uses its own rules.

For `ANALYZE t, absent`, the checker can rule out a complete schedule
even when it has no information about the owner of `t`. PostgreSQL must
resolve `absent` even if the actor receives a warning and skips work on
`t`. A targeted `REINDEX TABLE` must resolve its table even when it has
no indexes. A database-wide request or `REINDEX SCHEMA` has no such
individual target.

The [PostgreSQL 16.15 replay](../scripts/check_closed_maintenance_cli.py)
pins 468 accepted upstream statements. Under `{"tables":[]}` it resolves
312 more [VACUUM and ANALYZE](maintenance-target-prerequisites.md) commands
and 90 more [CLUSTER and REINDEX](maintenance-prerequisites.md) commands.
All 402 fail on the fresh server. PostgreSQL reports 388 missing relations,
six missing schemas, six missing tablespaces, one incompatible option
combination and one out-of-range buffer size. The last eight illustrate
why a proof of missing names does not predict the first error.

The [catalog maintenance checker](catalog-maintenance.md) resolves 51
of the other 66 judgments under its reported bootstrap conditions.
The 15 existing decisions retain their earlier status. Across these 468
upstream commands the explicit empty table profile now yields 37 valid
and 431 invalid judgments. This count includes the missing-name proofs.
The quoted SQL routine in the
[paired replay](corpus/typed-coverage-v0.37/2026-12-27-query-and-maintenance/README.md)
belongs to a separate population.
