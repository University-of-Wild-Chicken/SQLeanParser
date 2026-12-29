# ALTER object namespaces and extension dependencies

The public parser, checked interface, and declarative interface cover two PostgreSQL 16 statement families under `sqlean-pg16-object-schema-dependencies-v0.1`.

- SET SCHEMA supports table, view, materialized view, sequence, foreign table, function, procedure and routine targets. The parser retains the IF EXISTS and inheritance forms permitted for each relation command. Raw PostgreSQL grammar validation runs before typed parsing.
- DEPENDS ON EXTENSION and NO DEPENDS ON EXTENSION support function, procedure, routine, index, materialized view and trigger targets. A trigger's identity includes its owning relation. [Grammar](../fixtures/postgresql_grammar/source/src/backend/parser/gram.y) · [Typed parser](../SQLean/AlterObjectParser.lean)

Use `--schema` with a document containing `tables` and `alterObjectState`. The inventory records the database, actor, effective owner privileges, superuser flag, ordinary schemas, usable and writable schemas, effective search path, installed extensions, objects and auto-extension dependencies. Each object has a catalog kind, OID, schema, name, owner, optional parent relation OID and routine input types. The declarative certificate checks both endpoint inventories and gives the resolved object and its transition. A success returns zero columns and `outputAlterObjectState`. [Specification](../SQLean/AlterObjectContract/Spec.lean) · [Native fixture reader](../scripts/check_alter_object_cli.py)

A relation move preserves OIDs and changes the namespaces of its table row type, array type, indexes, owned sequences and constraints. Triggers remain attached to the same relation, and their derived schema follows it. Destination collisions are checked in their catalog namespaces. An owned sequence cannot be moved separately. The current actor needs permission to change the source object and to create in the destination schema. A missing relation with IF EXISTS skips destination lookup. A generic routine moved to its existing namespace still requires destination CREATE. PostgreSQL skips the subsequent ownership check for that routine. [Relation moves](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/commands/tablecmds.c) · [Generic object moves](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/commands/alter.c)

An extension dependency identifies the object's catalog class and OID together with the installed extension. Addition and removal are idempotent. Moving an object preserves the edge. PostgreSQL records an auto-extension edge with `pg_depend.deptype = 'x'`. Adding or removing it requires ownership of the dependent object. The extension may be owned by someone else. [Dependency commands](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/commands/alter.c)

This profile assumes complete namespace occupancy and shadowing information for the reachable identities, and complete metadata for a moved relation's attached objects. It covers ordinary permanent objects with single-scalar input type identities drawn from the supported built-in types, including overloaded routines resolved by their ordered input signatures. A procedure with OUT arguments, an aggregate, a configuration-dependent type identity, partitioned objects, temporary schemas, extension relocation and user-defined namespace hooks require further rules. Other SET SCHEMA productions, including operators, collation and text search objects, remain outside this typed profile. The native gate compares current catalog rows and dependency edges before and after each command and tests repeated edits. [Checker](../SQLean/AlterObjectContract/Checker.lean) · [Lean examples](../Tests/AlterObjects.lean)

## Catalog-addressed namespace changes

The typed parser also accepts schema changes for aggregates, collations, conversions, domains, operators, operator classes and families, statistics, all four text search objects, types and extensions. It preserves the catalog spelling of a type or domain and the input modes and ordered arguments of a routine. Existing relation and ordinary routine forms retain their original API.

The `schemaMoveState` schema document supplies closed object names and visible overloads, the current role's effective privileges, physical namespace columns, normal dependencies on namespaces, extension membership and type satellites. The certificate returns the original object address and the new namespace OIDs for each row and dependency. Type changes include a composite's backing relation, a domain's constraints and an implicit array. The generic PostgreSQL path can succeed when source and destination are identical once the role has destination CREATE. Types and extensions additionally check ownership in that case.

The supported extension transition moves a closed set of generic namespace objects in the extension's original schema. Extensions containing relations or types, interleaved dependent-extension relocation controls, and moves between pinned namespaces can require additional rules. The result assumes the supplied catalog and extension control files are stable during the statement. PostgreSQL object-access hooks and concurrent DDL are external.

The PostgreSQL 16 test reads target and collateral rows by their pre-statement OIDs after each successful original and canonical command. It compares invalid cases against the server's SQLSTATE and checks the original 50-statement cohort and the production-generated witnesses. [Namespace contract](../SQLean/SchemaMoveContract/Spec.lean) · [PostgreSQL comparisons](../scripts/check_schema_moves_cli.py)

## Table-only schema moves

An explicit table list can settle [absent relation targets](alterobject-prerequisites.md)
for moves and extension dependencies. A table list leaves nonrelation
identities and destination privileges open. The
`schema-move-prerequisites` report identifies the source catalog, path
and destination, with routine arity or access method where applicable.
The [destination theorem](../SQLean/SchemaMoveContract/Spec.lean)
requires a closed namespace lookup, matching destination OID and an
actor with superuser or CREATE authority for every certified plan.
The report also links the source resolution and the projected namespace
and dependency rows to that plan.

The [registration replay](../scripts/check_utility_registration_pairs_cli.py)
checks 24 generated pairs in 108 registered comparisons. Each pair has
both a success and a failure on PostgreSQL 16.15. Successful cases
include qualified moves to the existing namespace and relocations into
a different namespace. The gate compares the physical namespace and
dependency rows after each successful spelling.
