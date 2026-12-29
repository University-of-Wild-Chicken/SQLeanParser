# Sequence DDL from a namespace and physical counters

`CREATE SEQUENCE` can use a [table namespace](table-ddl-contract.md) to
check the destination and a supplied counter inventory to carry changes
to another command. For example, in a writable `public` schema with
neither a relation nor a type named `fresh`, this statement creates a
smallint sequence.

```sql
CREATE SEQUENCE fresh AS SMALLINT START 2 RESTART 4 CACHE 6 CYCLE
```

The result includes this `sequenceChange`.

```json
{
  "id": {"schema": "public", "name": "fresh"},
  "persistence": "p",
  "params": {
    "type": "smallint", "increment": 1, "min": 1, "max": 32767,
    "start": 2, "last": 4, "called": false, "cache": 6, "cycle": true
  }
}
```

`START` sets the future restart point. `RESTART` sets the stored value and
clears the called flag. A later `ALTER SEQUENCE fresh RESTART` therefore
sets the stored value to 2. The checker validates both the start and the
physical counter against new bounds, including after an integer type change.

## Evidence and lookup order

Supply `tables` and `tableNamespace` with the complete relation and type
names, the effective search path including implicit schemas, the creation
schema and effective CREATE privileges. The
[namespace query](../scripts/table_creation_catalog.py) reads these fields.
Optionally include one of the following inventories.

* `tableStorage` supplies the active temporary namespace and TEMP privilege.
  An owned ordinary table in `simpleParents` can establish a wrong-kind
  failure for ALTER.
* Inline [sequenceState](sequence-ddl.md) supplies the same temporary facts
  and can register the actual sequence, owner and physical parameters.
  This projection requires ordinary sequences without an owning column,
  a matching actor for updates and a schema with default sequence ACLs for
  fresh entries. Entries in `sequenceState.tables` identify table owners.

Unconditional creation checks parameters before checking the destination.
With `IF NOT EXISTS`, the CREATE privilege check comes first. An occupied
target then skips even invalid options. An ALTER miss gives `42P01` or an
`IF EXISTS` skip. A table at the first matching address gives `42809` only
with evidence of ownership, because PostgreSQL can reject an unauthorized
user before reporting the wrong relation kind. A later sequence cannot
override an earlier table. A table list alone leaves the lookup open.

A successful result includes `outputCatalog` and `catalogUnchanged`. Skips
also carry `skipped`. Creation appends a relation, leaving the type names
alone. When `sequenceState` was supplied, the result includes
`outputSequenceState` and the same counters in `outputCatalog.sequenceState`.
Pass the whole output catalog to the next command. A namespace alone
records the new name but cannot determine the owner or current counter
for a subsequent ALTER.

The [Lean checker](../SQLean/SequenceContract/Lookup.lean) proves first-match
lookup under agreement on the path and matching relation names.
`Decision.transfer` derives the skip, insertion or counter update in each
matching [full sequence transition](../SQLean/SequenceContract/Spec.lean).
It excludes every successor on refusal. `Checked.iff_step` connects the
acceptance bit to existence of that transition. The agreement assumptions
for insertions include default ACLs and stable visibility of other objects.
Identity dependencies, ambiguous integer aliases, unresolved ownership and
unobserved type collisions can still require the full checker. The partial
projection excludes WAL, session caches and concurrent DDL.

## PostgreSQL 16.15 replay

The [comparison](../scripts/check_sequence_lookup_cli.py) checks the same
SQL and catalog observations on the previous and current binaries. Each
case counts once for both SQL spellings and both assurance levels.

| Population | Cases |
| --- | ---: |
| 42 generated commands under selected catalog projections | 288 |
| Additional commands for permissions, precedence, shadowing and parameters | 87 |
| Original commands from `src/test/regress/sql/sequence.sql` | 52 |
| **Total** | **427** |

The 52 upstream commands run in source order with the output from each
successful step available to its successor. A rejected step retains the
prior catalog. Intervening queries such as `nextval` are excluded from this
DDL replay. PostgreSQL accepted 38 of these commands and rejected 14.

The prior binary deferred all 427 cases. The current checker agrees with
203 successes and 224 exact SQLSTATEs. The successes include 129 observed
changes, 60 skips and 14 accepted operations that preserved the projected
values. Nineteen separate controls remain unsupported. These measurements
use explicit catalogs. With an explicit empty table list, the
[relation dependency check](cursor-dependencies.md) resolves 24 of the
42 generated commands under the complete name assumption.
