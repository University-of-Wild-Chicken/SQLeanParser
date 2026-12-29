# Temporary namespaces in PostgreSQL 16 schema changes

The [schema change rules](../SQLean/SchemaMoveContract/Spec.lean) use a
stable, writable PostgreSQL 16.15 session and ordinary reserved namespace
behavior. An ownership, rename or catalog inventory must supply the
effective path from `current_schemas(true)`, including implicit entries.
The path string in the `search_path` setting is insufficient.

## Resolving a source

If the session has allocated a temporary namespace, its physical name
appears on the effective path. `inactiveTemp_excludes` proves the converse
needed here. The checker requires `pg_catalog` on that path and excludes
both temporary names and a literal registered `pg_temp` schema.

For example, before any temporary namespace exists,
`ALTER TYPE pg_temp.missing SET SCHEMA public` fails with `3F000`.
After creating a temporary table the same command can give `42704`.
The second case remains open under these projections. An unallocated
operator namespace yields `42883`. A missing argument type can also
fail before routine lookup reaches its schema.

## Moving into pg_temp

PostgreSQL can initialize a temporary destination. The checker first
resolves the source and checks the object kind. For ordinary type rows,
lack of ownership gives `42501` and an implicit array gives `42809`
before the prohibition on moving into a temporary namespace gives
`0A000`. Other supported objects, such as functions, reach that
prohibition before the ownership check.

The schema CREATE inventory does not give TEMP on the database. A
superuser has TEMP. For everyone else, `tempVerdict_iff` requires the
error to be the same with and without TEMP. For example, a non-owner
cannot move a type under either condition. A function can give
`42501` or `0A000`, so the decision remains open. The
[partial judgment](../SQLean/SchemaMoveContract/Partial.lean) transfers
the result to every agreeing physical registration, including changes
to the unobserved dependency rows. Extension relocation uses separate
rules because an extension with no members can move into this namespace.

## Evidence

The [native comparison](../scripts/check_temporary_moves_cli.py) checks
339 previously deferred command and registration pairs. Both spellings
have the same AST and SQLSTATE. The controls change TEMP privileges or
allocate a temporary namespace to ensure that ambiguous cases stay open.

| SQLSTATE | Cases |
| --- | ---: |
| 3F000 | 252 |
| 0A000 | 63 |
| 42883 | 14 |
| 42501 | 6 |
| 42809 | 4 |

The [original schema move comparison](partial-moves.md) separately
measures 15 source errors and six destination errors for temporary
namespaces. [Lean guards](../Tests/TemporaryMoves.lean) cover the
required path facts, ownership, array checks and permission alternatives.
