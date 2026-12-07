# Foreign table creation and schema import

The `sqlean-pg16-foreign-tables-v0.1` profile derives local catalog
transitions for CREATE FOREIGN TABLE and IMPORT FOREIGN SCHEMA. It consumes
the existing `foreignState` wrapper, server, privilege and user mapping
inventory together with a `foreignTableState` snapshot. The public report
returns the new foreign table and namespace inventory in
`outputForeignTableState`. The [example inventory](../fixtures/statement_families/foreign-table-state.json)
supports both statements below.

```sql
CREATE FOREIGN TABLE app.link (n integer) SERVER loopback;
IMPORT FOREIGN SCHEMA remote LIMIT TO (items) FROM SERVER loopback INTO app;
```

Creation checks the target schema, effective CREATE and server USAGE rights,
other relations, composite and generated array type names, column names,
physical column count, type modifiers, collations, and option descriptors.
A plain creation records the local owner and server, local columns and their
remote options. A table can be declared before the remote table exists.
Supported field declarations use integer, Boolean, text and varchar types
and can carry NOT NULL, an integer constant default, a built-in collation,
and column options. The stock postgres_fdw rule recognizes `schema_name`,
`table_name` and `column_name`. A wrapper without an options validator can
also register ordinary option pairs.

Import uses the PostgreSQL 16 postgres_fdw handler, validator, effective user
mapping, and a remote catalog observed through that mapping. The snapshot
provides the registered wrapper and extension schema, complete selected
remote relations in server order, remote columns in physical order,
collations, modifiers, nullability, defaults and generated-column flags. An
actor-specific mapping takes precedence over PUBLIC. No credentials are
required in the examples. A functioning connection with the stated identity
and unchanged remote catalog is an external condition.

The import filter supports LIMIT TO, EXCEPT and importing all relations.
Child partitions appear only when explicitly selected with LIMIT TO. Eligible
remote tables, partitioned parents, views, materialized views and foreign
tables can supply definitions. Each new table records the remote schema and
table, each column records its original remote name, and the rule checks each
destination against the namespace resulting from the previous imported
table. The operation produces a successor only if all selected definitions
succeed. Options can suppress imported NOT NULL, collation or generated
attributes, and enable supported integer defaults. An enabled generated
expression or a selected default beyond the constant evaluator yields
`unsupported`.

The catalog projection assumes ordinary persistent relations, intact
63-byte names, unshadowed pg_catalog built-ins, matching local collation
identities, no default ACL side effects, and stable C handler/validator
functions from the stated PostgreSQL release. A simple generated array type
name must be available. Remote row values, later writes, arbitrary wrapper
validators, remote expression evaluation, hooks and transaction scheduling
are outside the judgment.

The [Lean specification](../SQLean/ForeignTableContract/Spec.lean) defines
the import recursively without parser or checker dependencies. The
[native replay](../scripts/check_foreign_tables_cli.py) uses a private cluster
listening on a Unix socket. It compares schemas, rows read from the loopback,
column and table options, server dependencies, modifiers, collations,
defaults and failure outcomes. The expected import behavior follows the
[PostgreSQL 16 postgres_fdw documentation](https://www.postgresql.org/docs/16/postgres-fdw.html).

The typed parser accepts all 50 unchanged PostgreSQL foreign table definitions
and all 50 fixed generated definitions. It retains column and table rules,
parent relations, partition overrides, and list, range, hash and default bounds.
The optional `foreignTableState.hierarchy` supplies local parent attributes,
partition keys, ownership and inheritance links. For a simple owned parent
with no existing partitions, the checker derives inherited column order and
nullability, local columns, the partition bound, and the parent dependency.
A foreign table can inherit from a plain table. PostgreSQL prohibits foreign
keys, primary keys, unique constraints and LIKE clauses on a new foreign table.
IF NOT EXISTS checks the existing relation before inspecting those clauses.

The native gate compares the PostgreSQL SQLSTATE or catalog outcome of every
fixed input and its canonical SQL. It compares `pg_inherits`, `pg_attribute`,
`pg_depend` and `relpartbound` for successful inheritance and partition
controls. The Lean refutation checker also excludes a catalog successor for
each of the 50 generated definitions under the gate's catalog. Further rules
are needed for partitions with existing siblings and for stored generated and
CHECK expressions. [Foreign definition gate](../scripts/check_foreign_definitions_cli.py)
