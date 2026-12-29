# Reusing object inventories for PostgreSQL 16 lookup

The [lookup checker](../SQLean/CatalogObjectContract/Lookup.lean) accepts a
schema with `"tables":[]`, one registered inventory and an optional empty
`rawModeVariables` list. The nested owner state supplies explicit
`closedNames`, the effective privileges and a search path without temporary
schemas. A closed name covers all matching objects, including visible
overloads and encoding-compatible collations. Omitted names supply no
negative evidence. A direct registration for the requested command keeps
its existing checker.

| Command | Alternative inventory | Result |
| --- | --- | --- |
| `ALTER … OWNER TO` | `renameState` or `catalogObjects` | The existing owner checker reads the nested owner state and checks its successor, including supported ACL changes. |
| `COMMENT ON` | `objectOwners` or `renameState` | Resolve the address and check authorization. A successful write reports a change to a single description. |
| `COMMENT ON CAST`, `COMMENT ON TRANSFORM` | `conversionState` | Check the registered endpoint pair, ownership and the conversion OID using the [conversion rules](cast-transform-ddl.md#comments-on-conversions). |
| `ALTER EXTENSION … ADD/DROP` | `objectOwners` or `renameState` | Resolve the extension and its owner before the member. A refusal gives the first known SQLSTATE. A membership change still requires dependency and ACL facts. |
| `ALTER … SET SCHEMA` | `objectOwners`, `renameState` or `catalogObjects` | [Resolve source and destination errors or certify a same-schema operation](partial-moves.md). Moving an object to a new schema still requires physical namespace facts. |

For a successful comment, `commentAddress` identifies the catalog, OID
and subobject. `commentCatalog` selects `pg_description` or
`pg_shdescription`. A string in `descriptionChange` inserts or replaces
the row. JSON null deletes it, including for an empty SQL string.
The old descriptions remain unknown, so the report omits
`outputDescriptions` and `catalogUnchanged`. Use `catalogObjects` for a
complete description list.

A separate [dependency inventory](object-dependencies.md) can supply the
missing membership links, endpoint pairs or attached objects alongside
the owner or rename facts. Its results use a separate denominator from
the single-inventory replay below.

## When an incomplete inventory suffices

An owner inventory omits attached objects and signatures that include
output parameters. A `renameState` can supply both. The
[owner projection proof](../SQLean/CatalogObjectContract/Spec.lean)
checks which omitted rows can still affect the result.

* A trigger, rule, policy or constraint needs a parent. Missing relations,
  missing domains, an absent schema and a non-domain type used as a domain
  can fail before the member list matters. A present parent alone cannot
  establish the presence or absence of a member.
* Cast and transform lookup needs both endpoints. The first lookup error
  fixes the result even if the pair table is unavailable. An extension
  membership change still checks the extension and its ownership first.
* A closed large-object OID can establish absence or authorize an owner.
  A different actor may depend on `lo_compat_privileges`. That case stays
  unsupported without the server setting.

Lean proves that the address decision holds for every legal completion
with the same relevant fields. A successful comment has a full certificate
for the resolved address and preserves catalog legality on insertion,
replacement or removal. The refusal theorems exclude a successful
certificate even when the missing description, membership or relocation
rows vary.

## Paired PostgreSQL 16.15 replay

The [CLI replay](../scripts/check_address_lookup_cli.py) compares both the
source and canonical SQL. It uses 236 generated owner and address pairs
over 480 selected cases in 12 private catalogs. Each case is repeated with
two alternative registrations. Another 24 schema moves run in the empty
and populated catalogs. Each row counts an input registration once across
both spellings. All 1,008 contexts returned unsupported on the baseline
CLI binary with SHA-256 prefix `da42419a`.

| Input and command family | Valid | Invalid | Unsupported |
| --- | ---: | ---: | ---: |
| `renameState` for ownership and addresses | 148 | 241 | 91 |
| `objectOwners` for addresses | 40 | 142 | 102 |
| `catalogObjects` for ownership | 97 | 99 | 0 |
| `catalogObjects` for schema moves | 9 | 38 | 1 |
| Total | 294 | 520 | 194 |

The 814 decisions cover at least one supplied context for 248 of the 260
pairs. This count is specific to the alternate inventories. The separate
[compact prerequisites](object-prerequisites.md) and full-catalog checks
have different assumptions. Additional controls check existing routine and
subscription comments, both forms of removal, and incomplete or conflicting
inventories.

The [single-object move checker](schema-relocation.md) resolves nine
changes and a relation row type rejection in the populated catalog. The
extension move still needs physical facts.

The owner projection resolves 29 more of the original cases compared
with parser `0426e277`. Two large-object comments succeed and 27 lookups
fail. The [separate address checks](../scripts/check_object_paths_cli.py)
compare 142 supplied contexts, all previously unsupported. They exercise
six authorized changes, 95 rejections and 41 controls, including a
nonowner under both settings of `lo_compat_privileges`.
