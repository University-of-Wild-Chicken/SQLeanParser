# PostgreSQL 16 logical replication DDL

The `sqlean-pg16-logical-replication-v0.1` contract checks database-local
catalog transitions for CREATE/ALTER PUBLICATION and CREATE/ALTER/DROP
SUBSCRIPTION. Supply `replicationState` in the schema JSON. Successful reports
include the successor state in `outputReplicationState` and an empty output
descriptor. The Lean certificate records the supplied state, its invariants,
the independently defined transition, and the successor invariants.
[Judgment](../SQLean/ReplicationContract/Spec.lean) · [Checker](../SQLean/ReplicationContract/Checker.lean)

Publication rules cover empty and all-table publications, membership in
schemas (including CURRENT_SCHEMA), explicit independent permanent tables,
column lists, filters, and the `publish` and `publish_via_partition_root`
options. SET replaces memberships, ADD and DROP check their existing status.
The successor stores listed columns in physical attribute order and retains
future-schema or all-table membership symbolically. The full typed expression
parser reads row filters. Certificates currently check unqualified Boolean
columns, their negation, and IS NULL/IS NOT NULL on eligible columns.
`filterSafe` denotes a built-in Boolean, integer or text attribute with no
collation or stock default, C or POSIX collation. The contract checks ordinary
nongenerated filter attributes. Inheritance expansion, partitioned relations
and further row-filter expressions require additional rules. Permissions use
effective database CREATE, superuser, role ownership, schema visibility and
table ownership. The ordinary search path and CURRENT_SCHEMA are supplied
separately. [PostgreSQL 16 publication syntax](https://www.postgresql.org/docs/16/sql-createpublication.html)

The subscription state projects the local owner, connection string, publisher
publication names, slot name, enabled/binary/password flags and synchronization
state. CREATE with `connect=false` checks its interactions with enabled,
create_slot and copy_data. Publication-list edits require `refresh=false`.
Other local transitions include editing the connection, disabling the
subscription, changing binary format or slot name, and dropping a disabled
subscription with no slot or synchronized relations. The bounded libpq input
accepts the empty string and simple `dbname=name` strings. Enabling, refreshing,
creating a connected subscription or dropping an attached slot needs publisher
or worker evidence. The contract assumes standalone autocommit on a stable
catalog, adequate replication resources and no interfering event triggers.
It certifies this projection of local metadata. [PostgreSQL 16 subscription options](https://www.postgresql.org/docs/16/sql-createsubscription.html) · [Subscription changes](https://www.postgresql.org/docs/16/sql-altersubscription.html)

The native gate executes eligible forms against private PostgreSQL 16 clusters
and compares local catalogs or SQLSTATE after each step, for original and
canonical SQL. Publisher-dependent controls stop at their static boundary.
The gate also checks the unchanged 163-case upstream family cohort and
canonical rendering of the supported sources. [Native and source regression](../scripts/check_replication_cli.py)
