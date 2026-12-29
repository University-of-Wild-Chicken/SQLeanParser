# Sharing a deletion graph across PostgreSQL DROP commands

In a CLI snapshot supplied through `--schema`, a registered `routineDropState` can support a nonconcurrent object removal. An `objectDropState` can support a routine removal. The two command families already use the same dependency graph, including names, signatures, attached objects, columns, ownership, protected addresses and typed dependency edges. Reuse requires an explicit list of closed names. Each family still runs its own lookup and deletion rules.

Supply an empty `tables` list, one dedicated DROP inventory and optionally an empty `rawModeVariables` list. The [shared removal format](object-drop-catalog.md) and the matching dedicated format keep their existing checks. A routine registry with ordinary input signatures can still use the [narrower routine checks](routine-drop-prerequisites.md).

## Required evidence

* The effective search path includes `pg_catalog`. No temporary schema is registered. For an ordinary actor, every represented schema needs its own closed `pg_namespace` key and owner record. Ownership of a schema can grant removal authority over a contained object.
* For an object removal, the checker reads `routineDropState.names.owners.closedNames`. For a routine removal, `objectDropState.closedNames` and `objectDropState.graph.names.owners.closedNames` must contain the same keys in any order. A legacy registry without explicit closure cannot establish a missing object of another family.
* The list of closed names controls lookup. The graph's `closed` addresses separately establish complete dependency evidence for a deletion. A skipped miss can succeed without any deletion roots. An open dependency component can leave a live target unresolved even with a complete name lookup.
* A routine graph lacks the transaction observation required by `DROP INDEX CONCURRENTLY`. It also omits encoding data. A closed collation lookup without any matching name can finish before encoding selection. A candidate with the requested name requires the richer inventory.

For example, with a registered procedure `p()`, `DROP FUNCTION p()` can fail with `42809` from an object deletion inventory. Conversely, `DROP TABLE t, t` can remove the table once using the routine graph. A dependent object may cause a `2BP01` refusal under `RESTRICT` or a larger deletion under `CASCADE`. All targets resolve against the same original inventory.

Success returns the usual result for the command. `outputRoutineDropState` is the surviving graph. `outputObjectDropState` contains that graph and the closed lookup keys. When its input was a routine graph, the transaction flag and database encoding remain null and the collation encoding list remains empty. The caller can reuse the surviving graph without supplying invented values for these fields.

The [projection theorem](../SQLean/ObjectDropContract/Spec.lean) proves that removing unused metadata commutes with the nonconcurrent transition, including cascades. The [reuse checker](../SQLean/ObjectDropContract/GraphReuse.lean) applies this theorem to all matching object inventories and proves equality of the closed key sets in the reverse direction.

## Native replay

The [PostgreSQL 16.15 comparison](../scripts/check_drop_graph_reuse_cli.py) starts with the 90 object and 60 routine pairs that remain unresolved under an empty table list. It checks both SQL spellings and both assurance levels. For each successful removal, it compares surviving addresses, dependency edges, columns, attached members, signatures and owner records with PostgreSQL after executing the command inside a rollback scope.

| Registrations | Valid | Invalid | Catalog changed |
| --- | ---: | ---: | ---: |
| 436 across three superuser catalogs | 139 | 297 | 53 |
| 24 under a role without ownership | 0 | 24 | 0 |
| **460 total** | **139** | **321** | **53** |

The prior parser deferred all 460 registrations. The replay obtains a decision for 146 distinct generated pairs in at least one catalog. Four concurrent index pairs stay open in each of three catalogs, and two collation pairs stay open in the catalog with matching collation names. Another 17 controls check incomplete or competing inventories. None of these results changes the count with `tables` alone.
