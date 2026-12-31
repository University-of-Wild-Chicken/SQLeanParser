# CREATE TABLE AS and materialized views

[Conditional query destinations](materialization-transitions.md) describes the additional judgments available with an explicit empty table list and the catalog assumptions they require.

The `sqlean-pg16-materialization-v0.1` contract covers ordinary persistent
`CREATE TABLE ... AS`, `CREATE MATERIALIZED VIEW ... AS`, and
`REFRESH MATERIALIZED VIEW`. It handles an optional target schema, prefix
column aliases, `IF NOT EXISTS`, `WITH [NO] DATA`, and concurrent refresh.
The PostgreSQL renderer preserves these statements through a typed round trip.

Pass a schema document containing `tables` and `materializationState` to
`sqlean --assurance contract --schema FILE`. The
[small initial inventory](../fixtures/statement_families/materialization-state.json)
can be used with the following statements, supplying each returned
`outputMaterializationState` as the next input.

```sql
CREATE TABLE app.ct_copy AS SELECT 1 AS i;
CREATE MATERIALIZED VIEW app.ct_view AS SELECT i FROM app.ct_copy WITH NO DATA;
REFRESH MATERIALIZED VIEW app.ct_view;
```

The first result contains an ordinary table with one nullable integer column
and one row. The second contains an unpopulated materialized view with a stored
definition. The third marks the view populated and records its row. Successful
reports include the visible stored relations under the effective search path.

## Supplied table descriptors

With a nonempty catalog of ordinary permanent public tables, the
`sqlean-pg16-supplied-table-as-v0.1` profile can certify a destination
descriptor without a snapshot of the input rows. The
[Lean entry point](../SQLean/SuppliedTableAs.lean) is
`SuppliedTableAs.parsePostgreSQL? schema sql`. It retains the grammar
and reduction checks, the typed statement and the decision on that
same statement. The [replay](corpus/typed-coverage-v0.37/2026-12-31-table-as/README.md)
documents the supported sources and namespace assumptions.

The CLI reports `createdRelation`, `relationKind`,
`relationPersistence`, `outputTableNamespace` and `withData`.
For a physical table, `outputCatalog` includes both existing and new
relations. When no physical temporary schema is supplied, the descriptor
uses the logical alias `pg_temp` and omits the physical catalog. A
materialized view keeps its canonical `materializedViewQuery` and also
omits the ordinary table catalog. The data flag records the request.
Evaluating rows and refreshing a materialized view require additional
state. The richer materialization judgments retain precedence.

## What the transition proves

Each creation checks the contained query with the independent SELECT judgment.
A new table or materialized view preserves concrete column type modifiers and
collations, applies the supplied names, rejects duplicate names and conflicts
with PostgreSQL system columns, and gives every new attribute nullable storage.
A modifier that cannot round-trip through the catalog representation produces
`unsupported`. A guarded creation that finds an existing relation checks the
query and returns the input state unchanged. PostgreSQL reaches this path
before assigning output storage attributes.

The snapshot describes the actor, effective ownership and schema privileges,
creation schema, effective search path, and complete cross-schema namespace
coverage for each listed closed name. Other relations include indexes and
objects that may hide stored relations. The types inventory accounts for a
new relation's composite type and implicit array. The current rule requires
an available underscore-prefixed array type name and room for the prefix.
A registered table carries its columns, read privileges, and complete row
multiset. Each cell is either JSON null or PostgreSQL's canonical text
representation for its type. Row order has no significance.

A stored definition pins simple table references to their resolved schema and
expands stars to the source attributes visible at creation. This lets a new
view hide its own unqualified source without redirecting a later refresh.
The supported stored definitions use one persistent source or a source-free
SELECT/VALUES query. Their simple expressions can include column references,
literals, arithmetic, and built-in casts. The `WITH DATA` rules compute a
smaller set of results including projections of stored cells, integer, Boolean
and text literals, NULLs, and explicit text-to-varchar casts. Projections
preserve repeated rows and NULLs. `WITH NO DATA` creates empty storage without
evaluating the query. Ordinary CTAS can therefore use additional queries from
the typed SELECT profile when created without data.

Refresh checks the effective owner's rights, stored definition and output
shape. Concurrent refresh requires a populated view, `WITH DATA`, and a
valid, immediate, nonpartial unique B-tree index with plain user attributes.
Included columns participate in eligibility. Only key columns participate in
uniqueness. The result checker handles NULLS DISTINCT and NULLS NOT DISTINCT,
integer/Boolean keys and C-collated text/varchar keys. Each affected index
must describe supported equality and storage semantics. Other predicates,
expressions, collations or operator classes can yield `unsupported`.

## Snapshot boundaries

The supplied records describe persistent, independently readable base tables
or materialized views and their canonical row data. Read grants include all
effective grantees relevant to the operation. New objects use owner-only
default privileges among the modeled nonsuperuser principals. The selected
schemas, type names, source descriptors, index keys/collations/operator
classes, stored definitions, and default tablespace must correspond to the
same database snapshot. The profile assumes standard built-in type and
operator lookup, accessible type definitions, no row security, inheritance,
temporary sources, extension script context, hooks or concurrent catalog
changes. Physical allocation, locks and transaction commit remain external.
The materialization inventory is separate from the ordinary writable DML
catalog. It accounts for the stored rows and unpopulated views explicitly.

The [Lean rules](../SQLean/MaterializationContract/Spec.lean) define the
transition independently of the parser and checker. The [native replay](../scripts/check_materialization_cli.py)
executes original and canonical forms on a disposable PostgreSQL 16 cluster
and observes storage metadata, rows, namespace visibility, population, unique
indexes, and database SQLSTATEs. It includes a self-shadowing source, unequal
character/bit type modifiers, index INCLUDE columns, partial indexes, and
both NULL uniqueness policies.


## Query destination clauses

The public parser retains explicit persistence, access method, heap options,
tablespace, ON COMMIT action, and database-qualified names for CREATE TABLE AS
and CREATE MATERIALIZED VIEW. It also represents a SELECT INTO inside the
defining query so analysis can report PostgreSQL's error 42601.

The `sqlean-pg16-query-materialization-v0.1` contract uses the same
`materializationState` and `executeIntoState` inputs as CREATE TABLE AS EXECUTE.
The [destination prerequisites](destination-prerequisites.md) describe
compact input exclusions, physical inventory keys and the optional
`heapMethods` aliases for `pg_catalog.heap_tableam_handler`.
Supported sources include zero-column SELECT, literal VALUES and direct
projections of inventoried relations. Successful creation returns the relation
catalog and physical placement before transaction commit. A materialized view
retains its bound definition and population flag. EXPLAIN checks the source
and destination name, while ANALYZE can create the relation. Ordinary WITH NO
DATA permits descriptor-only creation without a source SELECT grant. Both
EXPLAIN variants can require that grant. A source requiring additional binding
or row-computation rules returns unsupported.

`scripts/check_query_materialization_cli.py` compares both assurance tiers and
canonical SQL with PostgreSQL 16, including persisted metadata, rows, SQLSTATEs,
temporary placement and transaction-end behavior.
