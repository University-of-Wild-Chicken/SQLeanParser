# Single-object schema changes

A sole `objectOwners`, `renameState` or `catalogObjects` registration can
establish a move even without a list of physical namespace dependencies.
The [lookup](partial-moves.md) resolves the object and checks CREATE on
the destination first. The [relocation checker](../SQLean/SchemaMoveContract/Relocation.lean)
then verifies ownership and compares the destination keys. The keys include
routine and operator input types, and the method for operator classes and
families. The primary type checks can also reject implicit arrays and
relation row types, with a destination name collision taking precedence
over the relation row restriction for an actual move.

For example, suppose a registered text search dictionary at OID 42010 in
`public` can move to a schema at OID 42011. The reply includes these fields.

```json
{
  "catalogUnchanged": false,
  "address": {"catalog":"pg_ts_dict","oid":42010,"subId":0},
  "namespaceChange": {"schemaOid":42011,"updateNormalDependency":true}
}
```

Update the schema of that address and retarget its existing normal
dependency on the old namespace, if present. Preserve all other locations
and dependency rows. A full [schemaMoveState](alter-object-schema-dependencies.md) still gives
the complete lists. Same-schema operations retain their unchanged result.

## Procedure argument modes

In a catalog with a single `p(OUT v integer)`, PostgreSQL 16.15 can find
the procedure for `ALTER PROCEDURE p(integer) SET SCHEMA dst`.
`ALTER PROCEDURE p(IN integer) SET SCHEMA dst` restricts lookup to input
arguments and fails with `42883`. Procedure and generic routine signatures
preserve argument names and written modes in the schema move AST. The
canonical renderer preserves explicit IN. Plain positional arguments keep
their original ALTER identity and use unmarked argument lookup. These lookups
use `renameState` or `catalogObjects` with the required routine signatures.
The older `alterObjectState` accepts input-only routines under its own
profile.

## What Lean proves

The primary decision transfers to a physical catalog agreeing on the
source address, permissions, destination and relevant keys. A source in
`public` can have an unreported namespace OID. Its physical location must
match the name. Both schemas must be ordinary permanent namespaces.
`Relocation.excludes` rules out a full certificate for an object-level
refusal. `Relocation.certificate` constructs one for every aligned legal
completion of a successful move. The proof checks the resulting registered
keys and proves that the physical update preserves catalog validity.
Extension moves and successful changes involving type satellites still
require the corresponding physical inventory.

## Native replay

The [comparison](../scripts/check_schema_relocation_cli.py) checks 287
previously deferred command and registration combinations, counting both
spellings together. It includes 98 from the earlier partial-move replay.
PostgreSQL accepted 148 and rejected 139. For each acceptance the test
reads both physical lists before the command and again after it inside a
rolled-back transaction. Cases include unrelated overloads, name collisions,
denied access and two default conversions with the same encoding pair and
different names. PostgreSQL allows those conversions to share a destination
after SET SCHEMA.
