# Conditional creation of foreign tables

A foreign table has a local row type even if nobody ever reads the
remote table. Consider the following statement.

```sql
CREATE FOREIGN TABLE probe (
  n integer DEFAULT 7 NOT NULL,
  v varchar(7) OPTIONS (column_name 'a=b') COLLATE "C",
  b boolean
) SERVER loopback OPTIONS (schema_name 'a', table_name 'p=q');
```

With `{"tables":[]}`, the parser derives the following local layout.

| Column | PostgreSQL type | Type modifier | Collation | Default | Nullable |
| --- | --- | ---: | --- | --- | --- |
| n | int4 | −1 | none | 7 | no |
| v | varchar | 11 | C | none | yes |
| b | bool | −1 | none | none | yes |

The `foreign-table-prerequisites` report has resolution
`conditional-creation`. It specifies a relation and row type named
`probe`, the array type `_probe`, ownership by the current user, the
server name and the required type privileges. Each option lists its
name and a zero-based `valueFrom` index in the corresponding table or
column option list. The values remain in the original statement and
typed AST. The conditional report omits them.

## What the proof covers

The [Lean projection](../SQLean/ForeignTableContract/Creation.lean)
checks an unguarded declaration without parents. It supports ordinary
integer, boolean, text and varchar columns with checked lengths, stock
collations, nullability, integer defaults and ordered options.
`resolveColumns` proves that a change in type privileges or validation
can block the projected columns but cannot change their layout.
`Plan.transition_iff` proves that every matching binding gives exactly
the specified successor under the foreign table judgment.

The destination must permit creation. Its relation, row type and array
names must be free. The current role needs USAGE on the server and
the listed types. A wrapper without a validator accepts ordinary
well-formed options. The flag `postgresFdwOptions` checks whether the
options also fall within the modeled subset of the stock validator,
which covers `schema_name`, `table_name` and `column_name` at the
appropriate levels. Other validators and options need separate evidence.
The [full foreign table contract](foreign-tables.md) requires legal
input and output inventories and supplies the concrete successor.
The local creation proof makes no guarantee about remote data or access.

PostgreSQL stores options as `key=value`. An equals sign in a value
survives storage. For an unguarded creation, an equals sign in a
table or column option name of at most 63 UTF-8 bytes yields
`foreign_table.option_key`. PostgreSQL truncates longer names before
validation. For example, 63 copies of `a` followed by `=k` become a legal
key when the suffix is discarded. The compact checker defers these
overlong keys. A namespace or server lookup can fail before validation.
With `IF NOT EXISTS`, a collision can skip option checking entirely.

## Native replay

The [PostgreSQL 16.15 check](../scripts/check_foreign_table_creation_cli.py)
runs 86 previously deferred declarations in source and canonical form
on a disposable local server. It compares the local relation, row and
array type names, owner, server, attributes and options in rolled-back
transactions. For the 70 conditional actions, the full catalog checker
must produce the observed successor with no validator. It must also do so
for the 39 layouts in the supported `postgres_fdw` subset with that
extension installed. Controls exercise ASCII and multibyte names,
table-only options on columns, a guarded collision, duplicate columns,
bad modifiers and noncollatable types. No foreign scan is performed.
