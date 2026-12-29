# RENAME with an incomplete catalog

The [rename specification](../SQLean/RenameContract/Spec.lean) uses the old
and new identifiers in one namespace. An object that can be renamed must
occupy its source name, and the destination must be vacant. A routine keeps
its input signature. A column or constraint keeps its parent, and an operator
class or family keeps its access method.

`allocation_iff` characterizes this necessary condition. If the names coincide,
only a guarded missing relation can skip the write. An IF EXISTS inside an
attached policy command does not guard the parent lookup. An occupied name
rules out success even when PostgreSQL reports another failure first.
`no_certificate_of_collision` excludes a successful rename certificate for
any state in this case. Passing the name test still leaves lookup, kind,
permissions and dependent names to the [checker](../SQLean/RenameContract/Checker.lean).

With an explicit empty table list, the CLI records `rename-prerequisites`.
The [missing target proof](closed-object-targets.md) resolves guarded
unqualified relation misses under the complete name assumption. Open
cases require more facts. The [PostgreSQL replay](../scripts/check_address_production_pairs_cli.py)
includes both spellings of 87 generated renames.

| Condition | Count | Result |
| --- | ---: | --- |
| Equal names with no way to skip the write | 64 | Invalid |
| Equal names with a guarded relation | 20 | Valid unchanged skip |
| Distinct routine names | 3 | Conditional on lookup |

The replay tests a missing relation and a present table. It also installs a
function and a procedure called `authorization` in separate transactions.
Renaming each directly or with ALTER ROUTINE succeeds with a free destination
and fails with 42723 when the same signature already occupies that name.

## Closed relation names

The [relation lookup proof](../SQLean/RenameContract/Lookup.lean) resolves
the 20 guarded relation and member pairs above when the input supplies
a complete `tableNamespace`. The input has an empty `tables` list and may
include an empty `rawModeVariables` list. An explicit `renameState` takes
precedence. The check applies to the catalog RENAME command after the
ordinary syntax and collision checks.

For example, `ALTER TABLE IF EXISTS t RENAME COLUMN a TO a` succeeds
unchanged when the effective search path contains no relation named
`t`. If a relation is present, IF EXISTS can no longer skip the command.
Any write would require `a` to be both present and vacant in the same
parent. The diagnostic `rename.collision` excludes a write. The server
may report a missing column, duplicate name, wrong kind or insufficient
privilege first.

* Lookup uses the first matching schema. A relation rename to an
  occupied name in that schema also fails. A matching destination in
  another schema does not block the rename. Relation names give no
  information about the names of columns or constraints.
* A missing unguarded parent gives `42P01`. A guard on a policy leaves
  its parent lookup mandatory. The same parent lookup applies to
  attached rules and triggers.
* Each searched schema must be usable and on the registered effective
  path, which includes `pg_catalog`. Temporary schema aliases and
  database-qualified references require more facts. The check assumes
  stable visibility without intervening DDL or event triggers.

Lean proves that the visible schema agrees with the full object lookup
for every matching inventory. Each occupied relation name denotes one
`pg_class` row in its schema. The skip rule keeps the full catalog
projection. A failed check excludes every branch of name allocation.
The unresolved cases admit a possible destination at this stage. A
successful write still requires kind, ownership, membership and
dependency checks in the full contract.

The [PostgreSQL 16.15 replay](../scripts/check_rename_lookup_cli.py)
checks the original and canonical spelling and both assurance modes.
The 20 generated pairs each run against four snapshots. All 20 skip
on the absent snapshot and all 60 other cases fail on an owned heap,
a view or a heap owned by another role. Another 27 cases cover missing
parents, shadowed names, occupied destinations and open member lookups.
Across the 107 statement and snapshot combinations, the namespace
resolves 23 unchanged skips, 10 missing parents and 66 impossible
writes. Eight stay conditional. Separately, the empty table list alone
resolves 23 skips and 13 missing parents among the 47 statements.
Eleven stay conditional. Supplying all candidate relation names in the
table list leaves all 47 open.
Eleven further guard cases check incomplete or conflicting snapshots
and precedence of valid and malformed full rename inventories.
