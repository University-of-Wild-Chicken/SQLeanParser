# Conditional schema moves and routine dependencies

For `{"tables":[]}` with an optional empty `rawModeVariables`, the
[Lean checker](../SQLean/SchemaMoveContract/Transitions.lean) can construct
a command-local inventory for an application object. The report keeps the
original registration requirements in `staticContract`. Read the decision
with `externalConditions` and the inventory in `moveTransition`. A supplied
inventory, additional context keys or a nonempty list of tables disables
this projection.

For example, `ALTER TYPE source.pair SET SCHEMA dst` succeeds when both
schemas exist, the actor owns the standalone composite type, and the
destination has room for it and its associated objects. The same SQL
produces `3F000` in the fresh test database and `42710` with an existing
`dst.pair`. The gate exercises all three states.

## What the report tracks

* For a schema move, `before` and `after` give namespace columns and
  ordinary whole-object dependencies on schemas. Each location carries
  the catalog, object OID, subobject ID and namespace OID. These identities
  stay fixed through the move except for the namespace OID. A move within
  one schema can leave the whole projection unchanged.
* A composite type moves with its implicit array and backing relation.
  A domain moves with its array and one local constraint. Only the main
  type has a direct dependency on the namespace. A relocatable extension
  in this model has a single ordinary function member and both move.
* Routines use their input identity. Supported signatures include zero
  arguments, one integer or text, two integers, or two references to
  the same qualified application composite. Aggregates use zero arguments
  or one integer. Binary operators use integer pairs or composite pairs.
  The inventory also covers selected operator classes and families,
  conversions, collations and text search objects.
* An empty table inventory has no extended statistics. The access
  method inventory is stock. Missing statistics and unknown methods
  produce `42704`. The protected table case uses the initial catalog
  evaluator and returns `42501` with system catalog writes disabled.
* For zero-argument routines, `DEPENDS ON EXTENSION` adds the recorded
  auto-extension edge and `NO DEPENDS ON EXTENSION` removes it. The
  extension is installed. The routine is independent of extension
  membership and the edge is assumed present only for removal.

The assumed actor is the bootstrap superuser `sqlean_test` in `postgres`
with effective search path `pg_catalog, public`. The application object
is uniquely identifiable and permissions, namespace availability and
absence of conflicts are explicit assumptions. The local namespace
identities are 2200 for public, 16390 for a custom source and 16391 for
a distinct custom destination. The primary application object typically
uses 16384. Types, their arrays and their associated relation or
constraint use 16385 through 16387. These numbers are local to one
command and cannot identify objects across statements.

Schema moves reuse `SchemaMoveContract.check`. The theorem
`Transitions.determined` proves that two successful certificates for
the same state and command give the same output. Routine dependency edits
use `AlterObjectContract.check`. These checks do not infer the contents of
a live database.

## Native replay

Run [the differential gate](../scripts/check_move_transitions_cli.py)
with `--binary` and `--local-bin` pointing to the parser and PostgreSQL
16.15 binary directory respectively. Use `--report-json` to retain
observations and `--baseline` with the preceding executable to verify the
original unsupported reports. The gate pins both SQL spellings, typed
trees, prior reports and native observations. It installs small relocatable
extensions only in a disposable distribution, reads the catalog columns
and `pg_depend` edges by stable address, maps OIDs to local identities,
and rolls back each fixture.

| Input population | Conditional successes | Missing object or method | Protected table |
| --- | ---: | ---: | ---: |
| 46 upstream statements | 43 | 2 | 1 |
| 45 generated witnesses | 39 | 6 | 0 |

The upstream cohort had 34 `schema_move.catalog` and 12
`alter_object.state` results. Source and canonical forms count once.
All 91 inputs fail in the separate fresh-catalog controls. The successful
decisions above depend on the displayed application inventory.

Eleven additional controls sit outside those counts. Their separate pins
cover integer aliases, routine and aggregate signatures, same-schema moves,
btree and absent access methods, both directions of a dependency edit and
the qualified protected table. The gate checks their source and canonical
forms against the same native catalog projections.
