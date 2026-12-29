# SET SCHEMA from a closed object inventory

The [typed lookup](../SQLean/SchemaMoveContract/Partial.lean) uses a sole
`objectOwners`, `renameState` or `catalogObjects` registration with
`"tables":[]` and an optional empty `rawModeVariables` list. It relies on
closed object names, the effective search path, schema access, defined
argument types and role privileges. For operator classes and families,
the requested access method must also have a closed `pg_am` key. A full
`schemaMoveState` keeps its existing priority.

The checker resolves the source before checking the destination schema
and the actor's CREATE privilege. Missing objects, wrong kinds and
ambiguous signatures yield a `schema-move-lookup` refusal. Missing
destinations and denied CREATE yield `schema-move-destination`.
For example, PostgreSQL 16.15 returns `42704` for
`ALTER AGGREGATE missing.fresh(missing) SET SCHEMA missing` when the
argument type and source namespace are both absent. Replacing the
argument with `integer` yields `3F000`. The [full checker](../SQLean/SchemaMoveContract/Spec.lean)
and its projections now resolve the argument type first.

When an object is already in the destination, the ordinary catalog path
can return its `address` and `catalogUnchanged: true`. A type also
requires ownership and must be neither a relation row type nor an
implicit array. [Single-object moves](schema-relocation.md) report the
namespace and dependency update when the observed keys determine it.
Successful type changes involving satellite objects and extension moves
still need a physical inventory. Procedure and generic routine moves
preserve nonempty signatures with the written argument modes. The
[signature proof](routine-lookup.md) also covers inputs with no visible
candidates when output-argument metadata is absent.

## Scope of the proofs

`Checked.transfer` proves that the lookup judgment is invariant across
completions agreeing on the observed catalog fields and any consulted
access method. `Checked.excludes` excludes a full relocation certificate
after a refusal. For a same-schema result, `Checked.certificate` produces
a full certificate at the resolved address with no moved rows and
unchanged namespace and dependency lists. The full registration must be
legal, place the resolved row at that namespace OID, and reproduce its
own catalog when its registered locations are reapplied. The partial
reply omits a complete list of namespace rows.

## PostgreSQL 16.15 replay

The [integration gate](../scripts/check_partial_moves_cli.py) runs each
source and its canonical spelling in a private, rolled-back database.
Each row below counts one command occurrence under one registration,
with both spellings checked together.

| Replay population | Cases |
| --- | ---: |
| 33 generated forms across five catalogs with original and missing destinations, each under three registrations | 990 |
| 33 generated forms with a restricted actor in two catalogs, each under three registrations | 198 |
| 18 additional controls across five catalogs and three registrations | 270 |
| Four same-schema and ambiguous routine cases under three registrations | 12 |
| Total | 1,470 |

| Prior status on parser `1bc6ca22` | Valid | Invalid | Unsupported |
| --- | ---: | ---: | ---: |
| Invalid | 0 | 199 | 0 |
| Unsupported | 102 | 1,157 | 12 |

Of 1,271 prior deferrals, 1,259 now have decisions. The missing-argument
precedence correction affects five of the 199 previously rejected
contexts. All 102 successes check physical namespace and dependency
lists before and after the command. There are 42 unchanged cases and
60 moves. The [temporary namespace rules](temporary-moves.md) settle 21 more
cases and the [signature test](signature-order.md) settles three. The
remaining 12 need physical extension metadata or output signatures. Additional guards exercise two
full-registration cases and nine open, conflicting or out-of-scope
inputs. These supplied-catalog measurements overlap the [address replay](address-lookup.md).
All 33 generated forms still require facts beyond the bare table list.
