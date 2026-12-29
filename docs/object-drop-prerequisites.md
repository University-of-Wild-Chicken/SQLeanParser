# DROP with an incomplete catalog

A supplied table list leaves object identities, ownership and dependency
edges open. The [specification](../SQLean/ObjectDropContract/Spec.lean)
rules out two kinds of command before requiring the full graph.

* DROP INDEX CONCURRENTLY needs one target and RESTRICT semantics. Inside a
  transaction PostgreSQL reports 25001 before checking these restrictions.
  At top level it reports 0A000 for multiple targets or CASCADE, even with
  IF EXISTS and no matching index.
* An unguarded DROP whose only root names the array through its element type
  cannot remove that internally owned type on its own. The rule leaves a
  guarded miss or a list that can include the owning type open.

`no_certificate_of_blocked` proves that neither case can produce a successful
certificate. The [checker](../SQLean/ObjectDropContract/Checker.lean) emits
`object-drop-prerequisites` when the caller supplies the table list alone.
The contract records the target catalog, count, flags and top-level
requirement. A supplied `objectDropState` lets the checker distinguish the
first error and compute a successor for a supported successful transition.

The [native replay](../scripts/check_removal_production_pairs_cli.py) covers
98 generated object removals in both spellings. Four have conflicting
concurrent options, four have a single array root and 90 need lookup.
Three isolated inventories exercise transaction-block behavior. Eight
concurrent statements also run at top level against an absent index.

## Resolving DROP from a partial inventory

The [lookup rules](../SQLean/ObjectDropContract/Lookup.lean) accept
`objectOwners`, `renameState` or `catalogObjects` alongside `"tables":[]` and an optional
empty `rawModeVariables` list. The inventory identifies the actor,
the effective search path and the complete set of objects for each
registered catalog and name. The setting assumes no temporary schemas.
Unlisted keys in `closedNames` leave their lookups open. For example,
`["pg_class","item"]` closes the relation name `item`. A visible
`item` in this inventory takes precedence over the empty table list,
including in a single `DROP TABLE` or `DROP VIEW`.

* Missing unguarded targets and wrong kinds yield the PostgreSQL
  SQLSTATE. A leading system type or routine is protected by its
  resolved OID. PostgreSQL looks up all targets before checking this
  protection. For example, `DROP TYPE int, missing` fails with
  `42704`, while `DROP TYPE IF EXISTS missing, int` fails with `2BP01`.
* When every target is absent under `IF EXISTS`, the result records
  one null per target and an empty removal list. The catalog is
  unchanged, even with `CASCADE`.
* A live target that could be deleted still needs a dependency
  inventory. Concurrent index drops require transaction facts.
  Column type references require column metadata. The owner list
  alone cannot prove a trigger is absent on a visible table.
  A `renameState` can also supply the attached objects and full
  routine signatures.

Lean proves that the same lookup failure or unchanged successor holds
for every graph extension with the same name projection. The projection
retains any collation data used by the command. A successful no-op
neither constructs nor reports a replacement dependency graph.

The [paired check](../scripts/check_drop_lookup_cli.py) covers 90 object
and 60 routine DROP productions in each of three PostgreSQL 16.15
catalog setups under a superuser. With the table list alone all 150 commands are conditional.
Each row below reuses the same 450 command and catalog pairs, counting
the two spellings once.

| Supplied inventory | Unchanged | Rejected | Conditional |
| --- | ---: | ---: | ---: |
| `objectOwners` | 80 | 276 | 94 |
| `renameState` | 86 | 282 | 82 |

## Authority under an ordinary role

Supply one of `objectOwners`, `renameState` or `catalogObjects` with
`"tables":[]`. The last option uses `inventory` for names and requires
the outer and nested owner lists of closed keys to agree. Descriptions
and extension memberships give no deletion dependency information.

For ordinary actors, each represented schema needs a `pg_namespace`
object with its owner and a closed name key. The actor's effective
inheritance flags determine whether it can act as the owner. The
[lookup proofs](../SQLean/ObjectDropContract/Lookup.lean) recover this
namespace evidence from both object and routine decisions. The checker
keeps the command conditional if a schema owner is unknown.

For example, consider `DROP TABLE public.t, missing` where `t` exists and
`missing` is absent. Without authority over `t` the command fails with
`42501`. Inheriting ownership of either `t` or `public` lets lookup reach
`missing`, which fails with `42P01`. For `DROP TRIGGER tr ON t`, ownership
of `public` alone is insufficient. An authorized removal of a live object
still needs deletion evidence. A single explicit signature such as
`DROP FUNCTION f(int)` now uses the same name lookup as a list of targets.

The [PostgreSQL 16.15 replay](../scripts/check_drop_authority_cli.py)
checks 150 generated pairs across three catalog setups with absent,
present and overloaded targets. Each row below counts the two SQL spellings once
per command and context. The previous checker deferred all 1,800 cases.

| Actor and registration | Unchanged | Rejected | Conditional |
| --- | ---: | ---: | ---: |
| Superuser with `catalogObjects` | 86 | 282 | 82 |
| Ordinary role with `catalogObjects` | 84 | 352 | 14 |
| Ordinary role with `renameState` | 84 | 352 | 14 |
| Ordinary role with `objectOwners` | 79 | 337 | 34 |

There are 377 permission failures among the 1,323 rejections. Another
four explicit function signatures across 18 contexts give 42 missing
signatures, 18 wrong kinds, six permission failures and six authorized
deletions that still require dependency facts. Separate controls vary
inherited schema, table and function ownership.

## Concurrent index removal

A validated active `sessionSettings` inventory with
`transaction_read_only` explicitly off rules out `DROP INDEX CONCURRENTLY`
without a deletion graph. The [transition proof](../SQLean/ObjectDropContract/Spec.lean)
shows that every matching transaction block fails with `25001` before
index count, CASCADE and name lookup. An earlier read-only refusal keeps
`25006`. Across eight concurrent commands, this resolves four open cases
and refines four generic rejections in a writable transaction. The same
eight commands in a read-only transaction retain the existing diagnostic.
