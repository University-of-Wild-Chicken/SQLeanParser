# PostgreSQL 16 catalog maintenance

The [Lean checker](../SQLean/MaintenanceContract/Catalog.lean) handles
system relation maintenance when the supplied schema is `{"tables":[]}`,
optionally with `"rawModeVariables":[]`. The empty list alone cannot
establish privileges or identify a system index. Each decision reports
`externalConditions` and a `catalogMaintenance` plan. Where the earlier
checker exposed prerequisites, `staticContract` retains those inputs.
Additional inventory fields and nonempty table lists disable this rule.
Omitting the schema uses the separate initial catalog checker.

The plan assumes a standalone command in PostgreSQL 16.15, database
`postgres`, as bootstrap superuser `sqlean_test`. The search path resolves
`pg_catalog` before `public`. The database has stock identities, tablespaces
and indexes, no temporary relations, user tables or previously clustered
indexes, and no concurrent changes. The inventory covers 64 system heaps
and 124 direct indexes in `pg_catalog`, plus the two `pg_toast` heaps for
`pg_authid` and `pg_default_acl` and their two indexes.

## What the plan checks

* `ANALYZE` and `VACUUM` can select one `pg_catalog` heap without a column
  list. The existing option checker interprets `FULL`, `ANALYZE` and
  `VERBOSE` where applicable. The plan records the action and target.
* `CLUSTER` resolves a named index against the selected heap. A missing
  index or absent prior marker gives `42704`. An index on a different
  system heap gives `42809`. A shared heap with an otherwise valid index
  gives `0A000`. A successful table operation records the selected index
  OID in `clusteredAfter`. With no target and no markers the command
  succeeds without selecting an index.
* `REINDEX` distinguishes direct table and index targets from schema,
  database and system scope. An absent tablespace gives `42704` before
  the concurrent rebuild check. Moving a system relation and rebuilding
  one concurrently each give `0A000`. Rebuilding another database or
  using `REINDEX SYSTEM CONCURRENTLY` also gives `0A000`. A missing
  schema gives `3F000` under the initial namespace assumptions.

Lean proves that each certificate for the same input yields the same
plan, failures preserve the empty marker set, and a new marker identifies
the index of a successful `CLUSTER`. The bulk plans describe admission
and scope. Lock availability, page layout, physical files, sampled
statistics, implicit TOAST work and the amount of work remain external.

## SQL routine body

```sql
CREATE FUNCTION do_analyze() RETURNS void VOLATILE LANGUAGE SQL
AS 'ANALYZE pg_am';
```

For a quoted body containing one simple `ANALYZE`, the checker requires
successful registration of the original declaration through
[SQLInstallation](../SQLean/RoutineContract/SQLInstallation.lean).
It then checks the named relation under the same superuser assumptions
for a call. The example returns a `sql-body` decision and identifies
`pg_am` by OID 2601. A creation verdict alone would leave the caller's
maintenance privileges unresolved. The static checker performs no SQL.

## Replay

```sh
python3 scripts/check_catalog_maintenance_cli.py --binary .lake/build/bin/sqlean \
  --local-bin /usr/lib/postgresql/16/bin
```

The [native replay](../scripts/check_catalog_maintenance_cli.py) pins
both SQL spellings, the typed trees, earlier unsupported reports and
native observations for the
[query and maintenance checkpoint](corpus/typed-coverage-v0.37/2026-12-27-query-and-maintenance/README.md).
It runs each spelling in a private disposable PostgreSQL
16.15 installation, checks the catalog identities and marker set before
and after, and invokes the SQL function inside a rollback transaction.
Each table-level `CLUSTER` uses its own cluster to isolate the marker.
Separate controls compare all 66 heap and 126 index lookups with live
`pg_class` and `pg_index` rows.

| Previously unsupported inputs under the empty table snapshot | Valid | Invalid |
| --- | ---: | ---: |
| Upstream `CLUSTER` and `REINDEX` | 18 | 17 |
| Upstream `VACUUM` and `ANALYZE` | 16 | 0 |
| Upstream quoted SQL body | 1 | 0 |
| Generated maintenance production pairs | 4 | 5 |

The 52 upstream and nine generated inputs are separate populations.
Rendering and replaying the canonical spelling does not add another case.
