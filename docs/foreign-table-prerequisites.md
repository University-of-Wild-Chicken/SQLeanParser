# Foreign table definitions and schema imports

For unguarded declarations without parents, the [conditional creation
check](foreign-table-creation.md) can derive the local layout and the
requirements for installing it. An equals sign in a table option name
excludes installation, including for wrappers without a validator.

A table list leaves the server, wrapper, mapping, partition hierarchy and remote schema open. The public checker records `foreignState` and `foreignTableState` as inputs for the requested operation. The [bound proof](../SQLean/ForeignTableContract/Spec.lean) excludes a `DEFAULT` marker inside a partition datum list for an unguarded creation. A default partition is legal. A name collision can skip bound processing with `IF NOT EXISTS`.

A compact table list can settle local blockers under the [relation lookup contract](../SQLean/SchemaRelationTargets.lean). The listed tables, named key indexes and stock relations must cover the requested names in the relevant namespaces. An unqualified parent follows the effective search path. A guarded unqualified target uses the creation namespace.

The [dependency theorem](../SQLean/ForeignTableContract/Spec.lean) requires every `INHERITS` or `PARTITION OF` parent to resolve on a successful creation. An absent required parent yields `foreign_table.missing_parent`, including when another parent is present. Local keys, references, exclusions and `LIKE` clauses can give `foreign_table.definition`. Existing exact utility errors retain their SQLSTATE. A guarded statement can skip these checks when its target exists, so the new exclusions require proof of target absence in that case. Missing server or privilege information can affect the first SQLSTATE.

The [compact replay](../scripts/check_schema_relation_targets_cli.py) checks 32 parent failures and three forbidden declarations from the pinned PostgreSQL source. Under the explicit empty table list it also decides 11 additional generated examples, ten missing parents and one guarded `LIKE` clause. Supplying the target or the missing parents reverses the exclusion in dedicated controls. The local test uses servers on a wrapper without a handler or validator.

Partition overrides resolve bare column names against the parent before checking for a duplicate child. With the built-in `postgres_fdw` importer, unknown option names lead to `HV00D`. The same names are left open when the wrapper is unknown.

The [paired PostgreSQL replay](../scripts/check_foreign_table_pairs_cli.py) covers 22 pairs across seven inventories. Two unguarded bounds are impossible. Nineteen pairs have observed successes. Pair 2287 remains conditional because the stock importer rejects its option and other wrappers can provide different import semantics. The import test connects only to its own disposable cluster through a Unix socket and checks an empty remote schema.
