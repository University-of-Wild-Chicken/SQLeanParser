# DROP TYPE and DROP DOMAIN with a closed type inventory

The same command can have a conditional effect, a concrete outcome or an
unresolved lookup. Consider two statements evaluated independently.

```sql
DROP TYPE missing_item;
DROP TYPE IF EXISTS public.missing_item, missing_item CASCADE;
```

With only `{"tables":[]}`, each has a [conditional deletion
effect](object-removal-effects.md). To establish that the name is missing,
supply an inventory that closes every namespace searched for the type.

```json
{
  "tables": [],
  "typeCatalog": {
    "searchPath": ["pg_catalog", "public"],
    "closedNamespaces": ["pg_catalog", "public"],
    "enums": [],
    "relations": []
  }
}
```

The first statement now fails with `42704`. The second skips both targets.
Its `resolvedObjectAddresses` is `[null, null]`, its `removedAddresses`
is empty and `catalogUnchanged` is true. Even with CASCADE, there is no
root from which to follow a dependency edge. The report omits
`outputObjectDropState` because the caller did not supply a graph.

## Which facts close a lookup

* The effective search path contains all visible schemas, including
  `pg_catalog` in its actual position. An unqualified name requires all of
  them to be closed. An explicit qualifier requires that particular schema
  to be closed and accessible on the path.
* Closed namespaces account for all non-stock type names. The checker
  consults registered enums, other types and relation row types. A supplied
  table name also prevents inferring absence. Stock type names, names
  beginning with an underscore, temporary schemas and type modifiers stay
  outside this absence rule.
* Every requested name must be missing. A live name can introduce a
  permission or kind error before a later miss, or require a dependency
  graph. Use [objectDropState](object-drop-catalog.md) to check such cases.

For example, adding an enum called `qty` to `public` makes `DROP TYPE IF
EXISTS qty` require further evidence. The catalog establishes presence.
The actor's authority and the type's dependents remain unknown.

The [specification](../SQLean/ObjectDropContract/Nominal.lean) proves
the result for every legal object inventory matching the supplied
name coverage. Its `Judgment.possible_iff` states that a certificate exists
exactly when the command includes IF EXISTS. The [checker](../SQLean/ObjectDropContract/NominalJson.lean)
retains the ordered lookup paths and corresponding namespace assumptions.
The [public Lean API](../SQLean/StatementContract.lean) carries the
guarded proof for a successful skip. A full deletion graph takes priority.

## PostgreSQL 16.15 comparison

The [regression test](../scripts/check_closed_type_drop_cli.py) follows
131 upstream type and domain drops. It checks both source and rendered
SQL on a private server under an ordinary role. All 131 previously
deferred with either inventory.

| Closed and accessible schemas | Guarded skip | Missing type | Deferred |
| --- | ---: | ---: | ---: |
| `pg_catalog`, `public` | 2 | 125 | 4 |
| Also `no_such_schema`, `testns` | 4 | 126 | 1 |

In the first setup, the type inventory alone does not establish the
existence or accessibility of the two other schemas. The second setup
creates both, grants USAGE and adds them to the effective path. In both
setups the script defers `DROP TYPE _comptype` because the spelling can
name a generated array. PostgreSQL reports a missing type in these two
particular databases. Across both spellings and both setups, the test
records 524 native outcomes. Supplying an additional empty routine
registry gives the same judgments for the first inventory.
