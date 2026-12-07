# Tablespace DDL

The `sqlean-pg16-tablespace-ddl-v0.1` profile covers `CREATE TABLESPACE`, `DROP TABLESPACE [IF EXISTS]` and `ALTER TABLESPACE` with `RENAME TO`, `OWNER TO`, `SET` or `RESET`. Use `--assurance contract --schema catalog.json --tablespace-state spaces.json`. The schema supplies the current role, role attributes, effective membership and dependency clearance. It can also carry the database inventory under `roleCatalog.settings.databaseInfo`.

```json
{"entries":[{"name":"fast","owner":"analyst","location":"/data/fast","pinned":false,"occupied":false,
             "options":[{"name":"seq_page_cost","value":"1.50"}],"acl":null,"comment":null}],
 "locations":["/data/fast","/data/new"],"maxIoConcurrency":1000,"externalObjectClear":["analyst"]}
```

`entries` supplies the cluster's complete tablespace name inventory, with the existing owner, location, ordered option spellings, expanded CREATE grants and shared comment. A null ACL denotes the PostgreSQL default. Each explicit grant records the grantor, a grantee (null for PUBLIC) and a `grantable` flag. `pinned` identifies the built-in tablespaces. `occupied` includes shared dependencies, databases that use the space as their default, and remaining database storage. `externalObjectClear` records roles whose nonmembership dependencies outside this tablespace inventory have been cleared. The checker recomputes each tracked role's clearance from that projection, its ownership, its ACL dependencies and its role grants.

CREATE checks superuser privilege, the owner, name and provisioned directory. RENAME keeps the storage location and rewrites tablespace names in the supplied database layout. OWNER checks effective ownership and permission to switch to the new role. It rewrites ACL grantors and grantees and combines duplicate grants. SET checks PostgreSQL 16 cost and I/O option names, repeated keys and value ranges. The profile supports bounded plain decimal costs and decimal concurrency integers. `maxIoConcurrency` records the server build's supported maximum, either 0 or 1000. RESET removes named options and admits absent options. DROP requires ownership and an unoccupied user-defined tablespace. An absent name with IF EXISTS yields the same catalog.

A successful result exposes `outputTablespaceState` and `outputCatalog`. The certificate proves the transition on this named projection, including retained comments and role clearances. OID allocation, WAL, locks, transaction-block restrictions and filesystem changes belong to PostgreSQL. For CREATE the caller supplies independent provisioning clearance for the canonical absolute directory under the server's operating-system identity, including the absence of conflicting filesystem entries. The native comparison runs commands as standalone statements on a disposable server and provisions real private directories. Concurrent catalog edits and filesystem failures are outside the judgment.

A qualified option carries its prefix in `optionNamespace`. PostgreSQL rejects an unrecognized qualified SET option and permits RESET of a qualified name that has no matching entry. The checker retains the distinction when updating existing options. [Tablespace option replay](../scripts/check_tablespaces_cli.py)
