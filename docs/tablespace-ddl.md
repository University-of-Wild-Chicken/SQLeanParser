# Tablespace DDL

The `sqlean-pg16-tablespace-ddl-v0.1` profile covers `CREATE TABLESPACE`, `DROP TABLESPACE [IF EXISTS]` and `ALTER TABLESPACE` with `RENAME TO`, `OWNER TO`, `SET` or `RESET`. Use `--assurance contract --schema catalog.json --tablespace-state spaces.json`. The schema supplies the current role, role attributes, effective membership and dependency clearance. It can also carry the database inventory under `roleCatalog.settings.databaseInfo`.

```json
{"entries":[{"name":"fast","owner":"analyst","location":"/data/fast","pinned":false,"occupied":false,
             "options":[{"name":"seq_page_cost","value":"1.50"}],"acl":null,"comment":null}],
 "locations":["/data/fast","/data/new"],"maxIoConcurrency":1000,"externalObjectClear":["analyst"]}
```

`entries` supplies the cluster's complete tablespace name inventory, with the existing owner, location, ordered option spellings, expanded CREATE grants and shared comment. A null ACL denotes the PostgreSQL default. Each explicit grant records the grantor, a grantee (null for PUBLIC) and a `grantable` flag. `pinned` identifies the built-in tablespaces. `occupied` includes shared dependencies, databases that use the space as their default, and remaining database storage. `externalObjectClear` records roles whose nonmembership dependencies outside this tablespace inventory have been cleared. The checker recomputes each tracked role's clearance from that projection, its ownership, its ACL dependencies and its role grants.

CREATE checks superuser privilege, the owner, name and provisioned directory. RENAME keeps the storage location and rewrites tablespace names in the supplied database layout. OWNER checks effective ownership and permission to switch to the new role. It rewrites ACL grantors and grantees and combines duplicate grants. SET checks PostgreSQL 16 cost and I/O option names, repeated keys and value ranges. The profile supports bounded plain decimal costs and decimal, octal and hexadecimal concurrency integers. `maxIoConcurrency` records the server build's supported maximum, either 0 or 1000. RESET removes named options and admits absent options. DROP requires ownership and an unoccupied user-defined tablespace. An absent name with IF EXISTS yields the same catalog.

A successful result exposes `outputTablespaceState` and `outputCatalog`. The certificate proves the transition on this named projection, including retained comments and role clearances. OID allocation, WAL, locks, transaction-block restrictions and filesystem changes belong to PostgreSQL. For CREATE the caller supplies independent provisioning clearance for the canonical absolute directory under the server's operating-system identity, including the absence of conflicting filesystem entries. The native comparison runs commands as standalone statements on a disposable server and provisions real private directories. Concurrent catalog edits and filesystem failures are outside the judgment.

A qualified option carries its prefix in `optionNamespace`. PostgreSQL rejects an unrecognized qualified SET option and permits RESET of a qualified name that has no matching entry. The checker retains the distinction when updating existing options. [Tablespace option replay](../scripts/check_tablespaces_cli.py)

## Typed batches and storage checks

The same inventory can appear inside the schema JSON as
`tablespaceState`. This also works for per-statement contexts in
`--postgres-typed`. With the inline form, the checker writes the
successor to both `outputCatalog.tablespaceState` and
`outputTablespaceState`. Supplying the inline object and
`--tablespace-state` together is a catalog error. A changed tablespace inventory requires
rechecking a saved `databaseMove` observation. Database DDL that can
change tablespace occupancy or role dependencies also requires a fresh
projection when inline tablespace state is present. These combinations
remain unsupported until both projections can be updated together.

PostgreSQL checks the requested owner and the location syntax before
checking a duplicate tablespace name. A relative location yields
`42P17`. I/O options use base-zero integers, so `01750` and `0x3e8` both
denote 1000. The real-valued input branch supports exactly representable
quarter steps with up to six digits on each side of the decimal point.
Nearest-even rounding accepts `1000.5` at a cap of 1000 and rejects
`1000.75`. The catalog preserves the supplied spelling. Exponential
notation and more general floating-point input still need separate
rules.

The [generated tablespace replay](../scripts/check_tablespace_production_pairs_cli.py)
uses PostgreSQL 16.15 and a private directory within the isolated cluster
fixture. It compares original and canonical SQL, ordered option values,
role dependencies, committed storage inventories and SQLSTATEs in both
assurance tiers.

| Supplied inventory | Generated valid | Generated invalid | Controls valid | Controls invalid |
|---|---:|---:|---:|---:|
| Target absent | 1 | 56 | 2 | 32 |
| Target present | 6 | 51 | 19 | 15 |
| Target present, unprivileged actor | 1 | 56 | 0 | 34 |

Each row covers 57 generated pairs and 34 controls. A separate scenario
stores a table in the space and checks two rejected drops.

## Table-only input

With only a validated table list and optional empty `rawModeVariables`,
the [prerequisite rules](../SQLean/TablespaceContract/Prerequisites.lean)
exclude 50 generated declarations. They cover 43 impossible option lists,
six nonempty relative paths on POSIX and one same-name rename. The other
seven remain unsupported. The same rules exclude 13 controls and leave
21 open. The first SQLSTATE may depend on object lookup or authority.

The `tablespace-prerequisites` report identifies the target, operation,
owner, location, requested option names and required catalogs. The Lean
theorem `Report.required` separates a skipped guarded drop from removal
of an owned, clear and unpinned space. It also records authorization,
directory and option checks for other operations. A numeric option
remains open if its spelling falls outside the model or if either
admitted I/O concurrency limit could permit it. An empty location alone
does not trigger the relative path rule.

A further replay creates the missing named role and checks the successful
ownership change. Across these inventories each of the seven open
generated pairs succeeds at least once and fails at least once, in both
original and canonical SQL.
