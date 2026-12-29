# Publications and subscriptions

The 38 replication grammar pairs have separate open, fresh and supplied-catalog judgments. With an explicit tables-only schema, `replication-prerequisites` lists the local object, operation, publication names, table or schema selections and required ownership, slot or refresh facts. It omits connection values. Seventeen commands have no successful local transition under stock PostgreSQL 16.15. Ten use an unknown option, three include malformed connection metadata, three repeat a publication in a membership change and one uses DEFAULT as the filter. An explicit empty table list excludes three more membership changes because their tables are absent. The other 18 now carry [local before and after inventories](replication-transitions.md) under explicit catalog assumptions.

`defect_no_successor` and `noCertificate` exclude a local successor. The supplied `replicationState` still determines the first failure. For example, a duplicate subscription can precede malformed connection syntax. A disabled subscription cannot refresh. ADD, DROP and SET resolve their publication lists before the disabled-refresh check, and enabling requires a slot name. A worker start, live refresh, synchronization or remote slot operation still requires external evidence.

`scripts/check_replication_production_pairs_cli.py` pins both spellings and compares SQLSTATEs and local catalog projections across six PostgreSQL fixtures. The empty fixture has five successes and 33 failures per spelling. The other fixtures vary the subscription membership, publication mode and column list. The gate accepts only a private temporary server. Setup uses disabled subscriptions without slots. CREATE samples have deliberately malformed connection strings. Only supplied JSON exercises a linked subscription.

## Required publication tables

For `CREATE PUBLICATION ... FOR TABLE` and `ALTER PUBLICATION ... ADD`,
`SET` or `DROP TABLE`, every explicit table must resolve. A successful
[local transition](../SQLean/ReplicationContract/Spec.lean) reaches each
member, including the ones after a schema selection, filter or column list.
`PublicationTargets.noCertificate` proves that missing any one of them
rules out a successful certificate. This also holds when CREATE resolves
schema names before opening tables.

The [checker](../SQLean/ReplicationContract/PublicationTargets.lean) uses
this rule after the unconditional declaration checks. Supply an explicit
`tables` array, optionally with empty `rawModeVariables`. The tables, named
key indexes and stock PostgreSQL 16.15 relations must cover all possible
matches on the effective search path or in the specified schema. A
database qualifier must refer to the local database for the command to
succeed. A lookup miss yields `replication.missing_relation` with the
written name components in `staticContract.missingRelation`. This
refutation gives no successor state. It leaves the first SQLSTATE to
the full catalog checks.

For example, `ALTER PUBLICATION p ADD TABLE t, u` cannot succeed when
the list contains only `t`. Listing both tables still leaves the existence
of `p`, its owner and its current members open. With nonempty tables the same caution applies to
schema-only changes, stock names, unnamed key indexes and larger snapshots.
A supplied `replicationState` retains its ordered checks and takes precedence
over compact table lookups.

The [regression gate](../scripts/check_publication_targets_cli.py) checks
both spellings and assurance modes for 178 previously unresolved upstream
publication statements with an explicit empty table list. It resolves 30
CREATEs and 84 ALTERs (26 ADD, 48 SET and 10 DROP), checks the original
prerequisites and new local decisions for the other 64 reports, and
separately checks three generated grammar cases. It runs the 114 table
lookup statements in four private PostgreSQL 16.15 fixtures.

| Local setup | First SQLSTATEs per spelling |
| --- | --- |
| Empty | 84 `42704`, 19 `42P01`, 11 `3F000` |
| Existing ordinary publication for ALTER | 93 `42P01`, 21 `3F000` |
| Occupied publication name with all tables | 30 `42710`, 83 `55000`, 1 `3F000` |
| Existing publication for ALTER and all referenced schemas | 114 `42P01` |

The fixtures exercise publication commands only. They require no publisher
connection, replication worker or slot. [Lean examples](../Tests/PublicationTargets.lean)
cover membership order, schema continuations and stock names.

## Local declaration checks

A table list does not establish the contents of the logical replication
catalog. The [declaration checks](../SQLean/ReplicationContract/Declaration.lean)
derive requirements that must hold even if all named objects can be found.
[The transition proof](../SQLean/ReplicationContract/Spec.lean) shows that a
successful transition passes every requirement. The local exclusion in the
compact report leaves the first SQLSTATE to the ordered checks. For example,
a repeated subscription publication name can be rejected with `42710` once
the subscription exists. The same alteration fails with `42704` when it
is absent.

| Diagnostic under `replication.` | What the checker rules out |
| --- | --- |
| `publish` | Invalid action lists, repeated options and invalid Boolean settings for publications |
| `objects` | A schema together with a column list, a repeated table with filters or columns, an illegal DROP qualifier, system attributes or the system catalog schema |
| `row_filter` | Selected non-Boolean expressions, system attributes, aggregates, subqueries or routines and operators unavailable to publication filters |
| `connection` | A bare connection keyword or an unknown keyword in a simple assignment |
| `publications` | Repeated publication names in a subscription declaration or membership edit |
| `settings` | Invalid local subscription options and values, including creation-only choices in ALTER SET |
| `startup` | Incompatible effective connection, slot, copy and enable settings |
| `skip` | Invalid SKIP options, including an explicit WAL position of zero |

The filter traversal follows direct operands and ordinary binary
expressions up to 48 levels deep. It uses stock PostgreSQL 16.15 operator
and routine names because publication filters must use immutable built-in
operations. For instance, successfully creating a custom immutable SQL
function does not make that function usable in a publication filter.
Unresolved calls with arguments can also be column projections or casts.
Other expression shapes can still need a catalog. A table may be repeated
without a column list or filter. A row filter and a schema can coexist.

For CREATE SUBSCRIPTION, the defaults for `enabled`, `create_slot` and
`copy_data` follow `connect`. All three must be false when disconnected.
With `slot_name=NONE`, both `enabled` and `create_slot` must be false.
Satisfying those two conditions alone leaves publisher contact possible.
[Lean examples](../Tests/ReplicationDeclarations.lean) cover these
implications, schema membership, and integer versus quoted Boolean inputs.

The [paired regression](../scripts/check_replication_declarations_cli.py)
compares 19 publication and 23 subscription statements from the PostgreSQL
16.15 regression suite. It checks both spellings against an empty and a
populated local catalog, including an existing subscription, table columns,
a user-defined operator and a user-defined function. The first SQLSTATE
changes between those inventories for 24 of the 42 commands. Seventeen valid
controls include binary, octal and hexadecimal Boolean literals and a
form feed in an action list. The test pins both SQL spellings before
execution. Subscription creation is restricted to disconnected settings,
locally contradictory slot requests, or connection strings independently
rejected by libpq. No publisher, replication slot or worker is required.
