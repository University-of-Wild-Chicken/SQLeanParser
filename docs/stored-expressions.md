# Index expressions and extended statistics

The public PostgreSQL parser distinguishes expression indexes from the
simpler column-index family. This check follows the typed
`indexDefinition` and `statistics` statements through both the source
and canonical SQL paths. A plain column index without expression-index
syntax continues to use `IndexContract`.

## Supplied catalogs

For standalone tables, a compact descriptor such as
`{"tables":[],"rawModeVariables":[]}` rules out a missing source under
the [closed table assumptions](stored-targets.md). The checker can
independently refute a misplaced `DEFAULT`, a SQL value function used directly
as a nonimmutable index key, an expression in `INCLUDE`, certain invalid
btree options, or invalid unconditional bare statistics dimensions.
`SQLean/StoredItems.lean` proves these cases exclude a certificate of the
corresponding definition contract. Its statistics proof also covers the
existing-name path of `IF NOT EXISTS`.

These reports have a `staticContract` of kind `stored-expression`.
The `stored.*` diagnostics leave the first server error unspecified.
For example, a missing relation can take precedence over `DEFAULT`.
A compatible complete `tableNamespace` can establish `42P01` for an
unqualified source along its search path. Unresolved compact cases
list the registration fields under `obligations`.

For detailed analysis, supply the ordinary physical table columns in
catalog order and the following additional fields.

| Statement | Fields | Assumptions |
| --- | --- | --- |
| Expression index | `indexState`, `indexLayout` | Complete ordinary relation and index names, stock access methods and tablespaces, target owner able to create in the schema |
| Extended statistics | `privilegeState`, `statisticsState` | Direct ownership, effective search path, complete statistics objects and schema privileges |

The optional `storedNames` field supplies finite name lookup evidence.
The object below illustrates a projection for a database with one
application table named `t` in `public`. Namespace arrays must describe
the actual session. The example assumes the standard PostgreSQL 16
namespaces and an administrator.

```json
{
  "storedNames": {
    "database": "postgres",
    "namespaces": ["pg_catalog", "pg_toast", "public", "information_schema"],
    "usableSchemas": ["pg_catalog", "pg_toast", "public", "information_schema"],
    "closedNames": ["t", "absent"],
    "relations": ["t"],
    "types": ["t"],
    "routines": [],
    "collations": [],
    "btreeClasses": []
  }
}
```

For each spelling in `closedNames`, project all distinct occurrences
throughout the current database in `pg_class`, `pg_type`, `pg_proc`
and `pg_collation` into the corresponding name lists. Project btree
operator classes as pairs of schema and name. The checker can then
exclude a missing zero-argument routine, named cast target, relation,
collation or btree class. Presence alone leaves an unknown user overload
or extension class unresolved. The snapshot must be accurate and stable
for the duration of the check.

## Error order and state

PostgreSQL transforms the predicate and expression keys before processing
an index's tablespace, predicate immutability, storage options and
attributes. It walks the keys before `INCLUDE`. Index-key options are
validated after attribute binding. The checker preserves that order for
the covered btree cases.

Statistics expressions bind before owner and destination-name checks.
Bare attributes wait until after those checks. For an existing object,
`CREATE STATISTICS IF NOT EXISTS s ON missing, (n + 1) FROM t` can skip
`missing` once the expression binds, whereas `(missing)` must bind before
the no-op. The Lean transition for that no-op preserves the previous
state and carries typing evidence for the expression list. Successful
statistics creations retain physical key order, kinds, expressions,
owner and target. Data sampling and subsequent planner behavior remain
outside the contract.

## Regression checks

Run `python3 scripts/check_stored_items_cli.py --local-bin "$PG_BIN"`
with the PostgreSQL 16.15 binaries and psycopg. The gate pins the
production-pair IDs and both SQL spellings before executing reviewed
statements on a disposable server. It compares the typed trees and
static reports for both spellings and samples direct `contract` and
`checked` requests.

The selected population contains 91 expression-index and 90 statistics
pairs from the concatenated default and contextual production probes.
In the compact descriptor, 77 index and 73 statistics pairs have
catalog-independent refusals. The remaining 14 and 17 pairs require
registration. These figures are specific to that descriptor. With no
schema argument, the same 181 pairs use the initial-catalog profile.
The gate compares those answers separately against the absent-table
fixture, including the four conditional no-ops.

The native replay adds 44 index and 30 statistics controls. Each of the
255 pairs runs with the source absent, with matching columns, with a
missing column and with existing statistics objects. The 120 statistics
pairs also run under a non-owner role. Across these 1,140 pair/context
checks, both SQL forms must agree on the first SQLSTATE and on success
the stored descriptor or preserved state. Every observation rolls back
before the next one. This is bounded differential evidence for the
reviewed snapshots. Concurrent builds, arbitrary extension behavior and
unregistered catalogs remain outside that evidence.
