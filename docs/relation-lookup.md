# ALTER lookup using existing PostgreSQL 16 inventories

An `ALTER TABLE` command may require fewer facts than its full successor
catalog. The [standalone table check](closed-alter.md) handles a missing
target using only the supplied table list. With an explicit empty table
list, one registered inventory and
an optional empty `rawModeVariables` list, the parser checks the following
cases. The direct inventory for each command still takes precedence.

* [Ownership inventories](relation-owner-lookup.md) close selected
  `pg_class` and `pg_tablespace` names. They also supply effective ownership
  and relation kind. An owned heap supports nonrecursive row security and
  replica identity settings even when its columns and children are unknown.
* `tableNamespace` closes relation names in the ordered search path.
  An unqualified target absent throughout the path gives `42P01` or an
  unchanged `IF EXISTS` skip. A schema-qualified target needs the same
  absence in that schema, which must occur in the path. A name hit
  leaves the relation kind and ownership unknown.
* `relationSettings` supplies the closed names, search path, relation kinds
  and effective ownership for [relation alterations](relation-alter-prerequisites.md).
  An absent unguarded target gives `42P01`. An absent `IF EXISTS` target
  leaves the catalog unchanged. Permission and kind checks may reject a
  present target. On an owned ordinary table with no children, a missing
  user column rejects an identity edit or DROP EXPRESSION with `42703`.
  The inner IF EXISTS can skip an absent identity or expression on an
  existing column. It cannot skip a missing column. Foreign options on
  such a table give `42809` before any column lookup. [Identity guards](relation-identity-lookup.md)
  also use the table's ownership flag or the sequence link for a
  physical column to decide some edits on existing columns.
* `sessionSettings.hooks.tablespaces` supplies the complete tablespace
  inventory for `ALTER … ALL IN TABLESPACE`. A missing source or destination
  gives `42704`. A superuser moving to the same tablespace leaves the
  catalog unchanged, except for `pg_global` which gives `22023`. The rule
  requires an idle writable session and either no role filter or only
  `CURRENT_USER`, `CURRENT_ROLE` and `SESSION_USER` in that filter.
* `relationAlterState` supplies the closed names and column positions for
  relation settings. The checker tests lookup, ownership, command kind and
  the first action in that order. On an owned ordinary table
  it also accepts `SET WITHOUT OIDS`, row security changes and the three
  replica identities that do not select an index. Named statistics targets
  require a table without children.
  A preceding `SET LOGGED` needs an observed
  permanent table in `relationships.tables`. An absent column can reject
  a storage or compression action before the type setting is needed.

For example, if column `n` on `public.t` has physical position 2,
`ALTER TABLE public.t ALTER COLUMN n SET STATISTICS 20000` produces this
`relationSettingChange` object.

```json
{"schema":"public","name":"t","column":"n","ordinal":2,"statistics":10000}
```

A row security update instead provides `rowSecurity` or `forceSecurity`
and the requested Boolean value. Each change preserves every other field.
The old value may already equal the requested one. The parser does not
construct a full `outputRelationSettings` snapshot from these partial facts.

## Projected settings

The checker describes a field update without requiring its previous
value. This makes an unchanged setting and a changed setting equally
valid. A `catalogUnchanged` claim requires a known no-op or a skip.

* `reset` identifies `storage` or `compression`. Restore the column's type
  default storage or clear its compression code, respectively. The
  `propagateToIndexes` flag copies that setting to the first matching
  physical position of each index, including INCLUDE columns. The column
  `ordinal` is the physical attnum and can follow a dropped column.
* `identity` gives the new replica identity code for DEFAULT, FULL or
  NOTHING. When `clearReplicaIndexes` is true, clear the replica flag
  on all indexes of the table. USING INDEX still needs its own facts.
* `triggerSelection` selects `user` or `all`. USER skips internal triggers.
  A superuser may set ALL without inspecting the triggers first. An
  ordinary owner needs the internal flags to distinguish a permitted
  change from a `42501` refusal. `triggerName` selects a single trigger.
  `triggerMode` supplies the requested firing mode. The corresponding
  fields for rules are `ruleName` and `ruleMode`.

For a named switch, supply the matching single table in `tables` with
`relationAlterState` and the existing `triggerState`, `ruleState` or both.
Each inventory closes the names on its own target. The database, search
path, usable schemas and relation identity must agree. To reject a named
switch with `42704`, the checker needs that inventory and an absent name.
Omitting the inventory leaves the action conditional. The trigger inventory
also supplies the internal flags for ALL. As with other catalog projections,
the input must describe the same actor and instant throughout.

The [Lean proofs](../SQLean/RelationLookup.lean) compare each judgment
with the complete transition on any matching inventory. They cover
skipped commands, exclusions, the order of preparation and updates,
and the propagation of column settings. Both `vacant_agrees` theorems
derive missing targets from the closed namespace. The
[attribute proof](../SQLean/RelationAlterContract/Spec.lean) establishes
the first error independently of unobserved identity and partition data.
The claims assume stable object
identities and effective privileges. Temporary namespace aliases,
concurrent DDL, event triggers and physical rewrites are outside these checks.

## Differential replay

The [PostgreSQL 16.15 comparison](../scripts/check_relation_lookup_cli.py)
uses the 123 conditional relation alterations and 82 conditional relation
settings from the generated production pairs. Each of the 205 pairs has
at least one decided registration. All 846 registrations were unsupported
by the earlier parser with SHA-256 prefix `4056e9b8`. Compared with
`36c87a9e`, 41 additional settings now produce updates and 17 more
alterations give an exact SQLSTATE. Relative to `896b2d99`, another 18
identity edits now have definite results on the same `relationSettings`
snapshot. Three leave the catalog unchanged and 15 give `55000`.

| Supplied inventory | Registrations | Valid | Invalid | Conditional |
| --- | ---: | ---: | ---: | ---: |
| `relationSettings` | 324 | 7 | 244 | 73 |
| `sessionSettings` | 30 | 15 | 15 | 0 |
| `relationAlterState` | 492 | 103 | 312 | 77 |
| Total | 846 | 125 | 571 | 150 |

The replay checks both SQL spellings, compares first errors and applies
each proposed patch to the observed pre-state before comparing the server
post-state. Nine controls exercise dropped-column gaps and row security.
Another 21 checks keep open or inconsistent inventories and unsupported
actions conditional. Supplying only the table list still leaves these 205
generated commands conditional.

The [additional comparison](../scripts/check_relation_setting_updates_cli.py)
tests 337 more registrations of these pairs, all conditional on `36c87a9e`.
With only the namespace inventory, 172 targets are missing and 18 guarded
commands skip. An alternative column inventory yields 35 missing columns
and five wrong relation kinds. Eleven physical-column and replica identity
changes exercise real indexes. In 96 trigger and rule cases PostgreSQL
changes 56 settings, retains 20, rejects 16 missing names and refuses
four attempts to change internal triggers as an ordinary owner.
The check compares both renderings and both assurance levels. It applies
every change to the PostgreSQL pre-state and compares the full projected
row set after the command.
