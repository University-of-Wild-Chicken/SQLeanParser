# COMMENT ON

The `sqlean-pg16-object-comment-v0.1` profile resolves native PostgreSQL object addresses for tables, indexes, sequences, views, materialized views, foreign tables, columns, schemas, databases, tablespaces and roles. Supply role and namespace data with `--schema catalog.json`. Put the object below under `commentState` in that file for `--postgres-typed` or either assurance tier. The assurance tiers also accept a separate `--comment-state comments.json` file containing just that object. Supplying both sources is an input error.

```json
{"database":"db","actor":"owner","searchPath":["app"],"usableSchemas":["app"],"closedNames":["t"],
 "objects":[{"catalog":"pg_class","oid":17000,"name":"t","schema":"app","owner":"owner","relkind":"r",
             "columns":[{"name":"id","number":3}]}],"comments":[]}
```

Each name in `closedNames` asserts complete resolution for that name across the supported catalogs and schemas. Effective lookup includes implicit search-path schemas in their real order. The input records relation kinds, all live attribute numbers (including applicable system attributes), object OIDs and the current `pg_description` or `pg_shdescription` entries for the registered objects. Attribute numbers keep their physical values after an earlier column is dropped. The current role must own a relation or inherit the owner's rights. Role comments additionally check PostgreSQL's superuser or CREATEROLE and effective ADMIN requirements.

The result includes `commentAddress`, `commentCatalog` and `outputCommentState`. A nonempty string adds or replaces an addressed description. SQL NULL and the empty string remove it. PostgreSQL warns and preserves the catalog for COMMENT ON DATABASE with a missing database. Cross-database relation names and mismatched relation kinds are rejected. Object classes outside the listed syntax and concurrent catalog or privilege changes are outside this profile. The snapshot stays separate from general catalog files so it can be refreshed after external DDL.

## Explicit object inventories

For functions, types, language transforms, constraints, policies and other catalog objects, use the `catalogObjects` inventory. Its `inventory` field has the [rename snapshot](rename-contract.md) format. The same owner data appears at `inventory.owners`, `renameState.owners` or `objectOwners` according to the command.

The optional `closedNames` field on this owner data is a list of catalog and name pairs. For example, an owner snapshot may add the following facts to its existing role, schema and object data.

```json
{"closedNames":[["pg_proc","f"],["pg_namespace","app"],["pg_authid","new_owner"]]}
```

Each entry covers all qualifying rows, including every overload and every schema relevant to resolution. `pg_authid` entries use the role list. Supply only the effective collation for the database encoding at each key. An operator class or family requires the method lookup under `pg_am`, with method kind `i` for an index method. Complete snapshots distinguish absence from missing observations. Without this field the older positive owner lookups and closed rename profile keep their original premises.

An absent schema and an absent object in a usable schema produce different errors. For `ALTER TYPE ... RENAME ATTRIBUTE`, the lookup is in `pg_class`. PostgreSQL can accept this command on a table, including when it has an ordinary row type. A procedure name with omitted arguments first filters visible candidates by kind. An explicit empty argument list can find a function and then fail with SQLSTATE `42809`.

The separate `catalogObjects.closedNames` list covers extension lookup and the objects addressed by comments. A cast or transform lookup can assert completeness for specified OID pairs with `closedCasts` and `closedTransforms`. For example, `"closedCasts":[[23,23],[23,1007]]` says that the supplied `casts` rows fully cover these two source and target types. For transforms the second OID identifies a language. Unknown pairs stay unsupported. An extension membership write needs the prior membership, live ACLs and extension initial privileges. The stock base type case requires a superuser and a null ACL. Adding the base type does not also attach its array type.

Use `statementContexts` to provide a successor snapshot for a later statement. For an extension membership edit, replace `catalogObjects.membership` with the successful `outputMembership`. A shared snapshot checks each input independently. Re-reading by address preserves object identity across name or ownership changes. All results assume stable catalog data and no intervening access hooks or changes by another session.

`scripts/check_address_production_pairs_cli.py` checks 371 grammar pairs on PostgreSQL 16.15 in three private rollback-only catalogs. It repeats the 64 extension membership forms with the existing `plpgsql` extension and tests local ownership, ACL, rename, description and membership transitions. The test pins both spellings before executing commands. It checks failure order, projected rows and missing inventory boundaries.

## Table-only comment targets

For a validated table list, `comment-prerequisites` identifies the
catalog, target, optional column and local or shared description store.
The [address theorem](../SQLean/CommentContract/Prerequisites.lean)
requires a matching object, physical attribute number and authorization
for a write. A certified command without an address must target a missing
database and leave the state unchanged.

With an empty standalone table list, the [missing target rule](closed-object-targets.md)
excludes nine of the 13 generated pairs. A matching table name leaves
all 13 open. The same rule also checks the parent of an attached trigger,
policy, rule or table constraint in the address inventory.

The [registration replay](../scripts/check_comment_registration_pairs_cli.py)
covers 13 generated pairs in 44 registered comparisons. Each open pair
has both a success and a failure on PostgreSQL 16.15. Fixtures include a
column numbered 2 after the first column was dropped, a shared role,
database and tablespace, and warning-only results for absent databases.
The gate checks both SQL spellings and the inline and side-file forms
of the inventory.
