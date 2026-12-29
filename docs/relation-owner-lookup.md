# ALTER statements with an ownership inventory

A caller that already has an `objectOwners`, `renameState` or `catalogObjects` inventory can reuse its owner records for [relation lookups](relation-lookup.md). Supply one inventory with `"tables":[]` and optionally `"rawModeVariables":[]`. The direct relation contracts retain precedence.

For example, on a writable primary, consider `ALTER TABLE t ENABLE ROW LEVEL SECURITY`. The owner inventory must close the key `["pg_class","t"]` and cover the effective search path, including `pg_catalog`. If no matching relation is visible, the result is `42P01`. Adding `IF EXISTS` makes that case an unchanged skip. If the first match is an ordinary user heap in `public` and the actor owns it, the result includes this `relationSettingChange`.

```json
{"schema":"public","name":"t","rowSecurity":true}
```

The old security flag can be either value. The descriptor alone does not establish that the catalog changed. The full settings and alteration states remain unobserved.

## Required observations

* The selected ownership record supplies the database, actor, usable schemas and effective order of lookup. Qualification can select another usable schema in the same database. Temporary schemas and protected system relations are outside the rule.
* Each closed `pg_class` key includes every candidate in the covered schemas. A hit supplies its relation kind and owner. Effective ownership follows from superuser status, direct ownership or privileges inherited from the owner, as reported by PostgreSQL's `pg_has_role` with `USAGE`. These facts can decide a permission or relation kind error before a column or constraint lookup.
* For an owned heap the checker supports `SET WITHOUT OIDS`, the four row security settings and replica identities `DEFAULT`, `FULL` and `NOTHING`. Setting the replica identity also clears every replica-index flag on that table. These actions work when children exist. Checking a column, firing triggers recursively or assuming that a preceding `SET LOGGED` performs no rewrite needs more evidence.
* Tablespace-wide commands need closed `pg_tablespace` keys for both source and destination. A missing name gives `42704`. Moving a tablespace to itself as a superuser is unchanged except for `pg_global`, which gives `22023`. Role filters are limited to `CURRENT_ROLE`, `CURRENT_USER` and `SESSION_USER`. The inventory may omit unrelated tablespaces.

The [owner lookup proofs](../SQLean/RelationOwnerLookup.lean) establish the selected row and authority on a hit and exclude a hit in every matching completion on a miss. The [transition proofs](../SQLean/RelationLookup.lean) compare the resulting decisions with the full ALTER contracts. They use only the two requested tablespace membership tests. A column-dependent decision needs an observed leaf and its column list. An owner projection supplies neither. The checks assume a stable catalog and actor, ordinary user objects, no external hooks and no concurrent changes.

## PostgreSQL 16.15 replay

The [paired comparison](../scripts/check_relation_owner_lookup_cli.py) uses 108 generated single-relation alterations, 15 generated tablespace moves and 82 generated settings. All 205 remain conditional with an empty table list alone. The following counts are registrations of commands against owner projections. They include additional qualified and tablespace controls.

| PostgreSQL setup | Registrations | Valid | Invalid | Changed state |
| --- | ---: | ---: | ---: | ---: |
| Absent relation and tablespace | 615 | 54 | 561 | 0 |
| Actor lacking ownership | 190 | 0 | 190 | 0 |
| View under the target name | 82 | 0 | 82 | 0 |
| Indexed heap, parent with a child, or inherited ownership | 72 | 72 | 0 | 45 |
| Search path shadowing and qualification | 21 | 12 | 9 | 6 |
| Existing tablespaces | 51 | 48 | 3 | 0 |
| **Total** | **1,031** | **186** | **845** | **51** |

The gate checks both SQL spellings and assurance levels. Native observations include first SQLSTATEs and complete projected settings before and after each rolled-back command. The prior parser returned `unsupported` for all 1,031 registrations. A further 27 controls keep missing, ambiguous and inconsistent inputs unresolved.
