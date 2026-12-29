# Catalog addresses and ownership transfers

With a compact descriptor such as `{"tables":[],"rawModeVariables":[]}`,
`COMMENT` and extension membership commands can return an
`object-address-prerequisites` report. Ownership commands use
`object-owner-prerequisites`. Each report identifies the target catalog
and the relevant lookup keys. The fields describe the spelling in the
typed command. OIDs, ownership, overloads, current descriptions, ACLs
and extension membership still require a registered inventory.

| Operation | Required schema field | Full contract |
| --- | --- | --- |
| COMMENT and ALTER EXTENSION ADD or DROP | `catalogObjects` | [CatalogObjectContract.State](../SQLean/CatalogObjectContract/Spec.lean) |
| ALTER OWNER TO | `objectOwners` | [ObjectOwnerContract.State](../SQLean/ObjectOwnerContract/Spec.lean) |

The [compact checks](../SQLean/ObjectPrerequisites.lean) give two
catalog-independent reasons why a command cannot succeed. Both carry
Lean proofs excluding a certificate of the corresponding full contract.

* `object_address.array_domain` applies when DOMAIN names an implicit
  array, as in `COMMENT ON DOMAIN INT[] IS NULL`. A domain over an array
  can be addressed by its own name. The array of that domain is a
  different type.
* `object_owner.identifier` covers invalid large object OIDs when the
  named recipient still needs lookup. For `ALTER LARGE OBJECT 1.25
  OWNER TO recipient`, an absent recipient gives `42704`. A visible
  recipient lets the server reach the malformed OID and report `22P02`.

An array-domain failure can also be preceded by lookup of the named
extension. The compact report leaves the first SQLSTATE open. A supplied
inventory uses the ordered checks and projects the resulting catalog
rows on success. An omitted descriptor keeps the initial-catalog policy.

## Replay

The [PostgreSQL 16.15 replay](../scripts/check_object_prerequisites_cli.py)
checks 138 generated address pairs and 98 owner pairs. The compact
descriptor rules out eight array-domain forms and one large object form.
Across 12 disposable inventories, each of the other 227 pairs has both a
success and a failure. The replay compares 480 pair and inventory
combinations in source and canonical spellings, including successful
extension attachment and removal, owner changes, and shared subscription
descriptions.

The fixtures use a private extension directory and rollback scopes.
One scope temporarily assigns the name `pg_catalog.int4` to a domain.
`COMMENT ON DOMAIN INT` succeeds there, while `COMMENT ON DOMAIN INT[]`
still fails. This case keeps the scalar spelling conditional even though
the initial catalog would reject it.
