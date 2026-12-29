# PostgreSQL 16 composite, base and range type operations

With an explicit empty table list, the checker still needs to know which
types exist and whether stored values or typed tables depend on them. The
[transition rules](../SQLean/TypeDefinitionContract/Transitions.lean) describe
the inventory used for each decision. Read `typeTransition` together with
`externalConditions`. The original `staticContract` describes the state
needed to decide the command in another catalog. A supplied type inventory,
a nonempty table list or additional context keys disable these rules.
The optional empty `rawModeVariables` list is accepted.

## Editing a standalone composite

For example, the following command can run on a composite without
dependent objects.

```sql
ALTER TYPE entry DROP ATTRIBUTE aa,
    ALTER ATTRIBUTE bb TYPE integer,
    ADD ATTRIBUTE aa bigint;
```

The checker constructs an initial layout from the distinct names in
the DROP and ALTER clauses, in first-occurrence order. Each is a smallint
field. An ADD alone starts with an empty layout. The reported assumptions
identify the owner, schema and absence of other application types.
The unqualified target lives in `public`. Omitting the input catalog selects
the independent bootstrap check, where an absent target gives `42P01`.

| Physical slot | Before | After |
| --- | --- | --- |
| 1 | aa, smallint | dropped |
| 2 | bb, smallint | bb, integer |
| 3 | unallocated | aa, bigint |

Both public AST representations lower to the
[structured type transition](../SQLean/StructuredTypeContract/Spec.lean).
It prepares changes against the old descriptor, then processes drops,
type changes and additions in that order. The report retains null slots
for dropped attributes and PostgreSQL type OIDs, modifiers and collations
for live ones. A rejected transition carries its first SQLSTATE. The
`Edit.rejected` constructor requires a proof excluding every successful
output state under the same assumptions. Unmodeled catalog lookups
remain undecided.

The edit rules cover up to 32 actions on independent user composites,
including array companions of the projected scalar types. They use
the same dependency assumptions with or without CASCADE. They do not
model rewrites of stored values, dependent views or typed tables.

## Other catalog states

* Storage changes use the [base-type transition](../SQLean/TypeDefinitionContract/Checker.lean)
  for a user-owned, variable-length type with plain storage and no
  dependent domains. The report displays both base-type records.
* Composite fields that need stock catalog resolution use the
  [bootstrap name and type checks](../SQLean/InitialCatalog/Definitions.lean).
  The temporary namespace is represented by `pg_temp`.
* [Range creation](../SQLean/InitialCatalog/TypeCreation.lean) checks
  subtype and btree class lookup, collation, support signatures and
  generated names in a stock PostgreSQL 16.15 database. A successful
  report includes both array names, the multirange and the five generated
  constructors. Fresh object identities are compared through their links.

## Replay

The [gate](../scripts/check_type_transitions_cli.py) checks original
and canonical SQL, typed trees, both assurance tiers and the preceding
reports. The private PostgreSQL 16.15 server rolls each trial back.
The comparison reads the physical field positions, base type storage or
the range, array, constructor and cast links as appropriate.

| Upstream input | Valid | Invalid |
| --- | ---: | ---: |
| Composite attribute edits | 27 | 6 |
| Storage edits | 2 | 0 |
| Composite creation | 1 | 10 |
| Range creation | 14 | 7 |
| Total | 44 | 23 |

All 34 generated attribute edits succeed under their specified layouts.
The gate separately checks 15 controls, including repeated changes,
self-reference, rollback after a later failure, multiple storage modes
and a collision with an implicit array name.
