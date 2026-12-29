# Standalone aggregates, operators and shell types

`CREATE TYPE t` reserves a name. The entry has kind `p` and
`typisdefined = false`. A later `CREATE TYPE t (INPUT=..., OUTPUT=...)`
needs that shell in its starting catalog. In a fresh database the
second statement by itself fails with `42710` before PostgreSQL
looks up either support routine.

The [standalone checker](../SQLean/InitialCatalog/StandaloneDefinition.lean)
handles these steps separately when the caller supplies `{"tables":[]}`,
optionally with an empty `rawModeVariables` list. Each judgment carries
`externalConditions`. It assumes PostgreSQL 16.15, the bootstrap superuser
in database `postgres`, the default search path, an empty public schema,
stock types and routines, and no intervening DDL. A table list on its
own cannot establish those facts.

* For shell creation, `definitionLookup.effect.shell` reports the schema,
  name, owner, kind, definition flag and shell input and output OIDs.
  `staticContract` retains the [registration obligation](definition-prerequisites.md)
  for comparison with other catalogs.
* For aggregates and operators, `definitionLookup.effect` describes
  new catalog rows with symbolic allocation slots. Aggregate rows
  record the state type and transition, final and combine functions.
  Additional support OIDs identify serialization functions or a moving
  state and its transition and inverse. The operator projection includes
  implementation, operand and result types and any commutator and
  negator links. A single-row projection covers a stock negator that
  already has a backlink.
* On failure the effect is null and `definitionLookup.sqlstate` gives
  the first error. The [aggregate checker](../SQLean/CallableDefinitionContract/Spec.lean)
  now converts the `HYPOTHETICAL` Boolean option before checking for
  missing state and transition options. For example,
  `CREATE AGGREGATE f(int) (HYPOTHETICAL=bad)` fails with `42601`.
  Replacing `bad` with `FALSE` reaches `42P13`. Schema authorization
  precedes both checks.

Explicit state takes priority. [Conditional application catalog
registrations](callable-actions.md) and catalog-independent refutations
also keep their existing judgments. For full callable transitions,
`callable_exact` relates acceptance to the underlying
[stock checker](../SQLean/InitialCatalog/Callable.lean).
`callable_failure` rules out a successful stock transition after a
standalone rejection. The judgments concern registration and lookup.
They do not certify execution of an aggregate or a support routine.

## Native comparisons

The [replay](../scripts/check_standalone_definitions_cli.py) checks
source and canonical statements separately in rolled-back PostgreSQL
16.15 transactions. It compares the support inventory, shell properties,
aggregate and operator rows, error origins and SQLSTATEs. The
[67 upstream results](corpus/typed-coverage-v0.37/2026-12-27-definitions-and-lookups/standalone-definitions.json)
use the following distribution.

| Declaration | Valid | Invalid |
| --- | ---: | ---: |
| Aggregate | 6 | 22 |
| Operator | 3 | 4 |
| Base type or shell | 14 | 18 |

Among seven additional generated declarations, three shells register,
three fail on namespace lookup and one requests a different database.
An existing-shell control uses an explicit inventory to reproduce a
duplicate-name failure for a statement accepted in the empty schema.
