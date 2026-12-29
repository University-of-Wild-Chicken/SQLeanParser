# Conditional creation of standalone composite types

```sql
CREATE TYPE app.pair AS (code varchar(5), scores integer[], title text);
```

Given just `{"tables":[]}`, the checker can determine the layout that
successful creation would install. It leaves the availability of
`app.pair`, the generated array name `app._pair` and the required
privileges to a catalog check. The current role must be able to create
objects in `app`.

The `sqlean-pg16-type-definitions-v0.1` report has status `valid` for this
conditional action. Its `staticContract` records the target, the
`typeDefinitionState` obligation, the conditions and the
`conditional-creation` resolution. The `effect` names the current user
as owner, marks the composite as independent of typed tables, and
describes the following slots.

| Position | Name | Type | Type modifier | Collation |
| ---: | --- | --- | ---: | --- |
| 1 | code | varchar | 9 | default |
| 2 | scores | _int4 | −1 | none |
| 3 | title | text | −1 | default |

The required USAGE list contains `varchar`, `int4`, `_int4` and `text`.
The array element and array type each require a usage fact. The display
width of `varchar(5)` excludes the four bytes included in its catalog
type modifier.

## Conditions and proof

The [Lean plan](../SQLean/TypeDefinitionContract/CompositeCreation.lean)
checks distinct exact attribute names, the 1,600-slot limit, an ordinary
target schema and room for the leading underscore within 63 bytes.
It requires stable stock type bindings with `pg_catalog` first, including
the absence of temporary or user-defined types shadowing those names.
The inventory must close the target names, identify the creation schema
and grant CREATE. The type, its generated array name and the composite
relation must all be free. PostgreSQL can choose a longer array name
after a collision. That situation lies outside this effect.

* `Projected.eval` proves that the full field builder returns exactly
  the projected attributes when all required USAGE facts hold, and
  fails otherwise.
* `usage_iff` relates those requirements to the deduplicated list
  printed in the report.
* `Plan.transition_iff` proves both directions between the conditional
  effect and the [declarative transition](../SQLean/TypeDefinitionContract/Spec.lean).
  The resulting inventory adds the array type and the owned composite
  with those slots. All other entries are unchanged.

The symbolic input allows the empty table list and an optional empty
`rawModeVariables` array. An explicit [type-definition inventory](type-definitions.md)
instead checks the supplied state and the resulting state for legality.
Only the concrete checker emits `outputTypeDefinitionState`. Default
privileges, hooks, locks and concurrent DDL are outside this model.

## PostgreSQL 16.15 replay

The [gate](../scripts/check_composite_creation_cli.py) pins 76 previously
deferred upstream composite declarations. **66 receive conditional
creation effects**. Three use a named schema missing from the initial
database. The test installs those schemas in a private cluster and uses
an ordinary creator role. It reads type and attribute metadata back
from PostgreSQL, checks the generated array name and physical field
order, and repeats the declaration to check the duplicate error.
Both source and canonical SQL run in separate rollback transactions.

Ten upstream declarations still defer. Eight require non-stock or
unresolved type lookups, one uses the pseudo-type `unknown` and one
names the temporary namespace. The gate also covers 13 controls,
including quoted identifiers, arrays, bad modifiers and a 63-byte
type name. Additional checks exercise denied CREATE, sparse USAGE
facts, conflicting catalog information and an already occupied array
name.

```sh
python3 scripts/check_composite_creation_cli.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" \
  --report-json .lake/composite-creation.json
```

Pass `--baseline` with the earlier executable to verify the original
76 deferrals against the same native observations.
