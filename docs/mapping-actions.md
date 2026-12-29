# Conditional user mapping actions

Consider a change to the current user's mapping on a foreign server.

```sql
ALTER USER MAPPING FOR CURRENT_USER SERVER probe
  OPTIONS (DROP opt, ADD opt 'z', SET opt 'new');
```

If `opt` exists, the first edit removes it. The second appends it at the
end of the option list. The third changes the newly appended value to
`new`. If the mapping exists and the actor is authorized but `opt` is
absent, the first edit fails with `42704`. The failed statement leaves the
catalog unchanged.

## Static contract

With `{"tables":[]}`, the CLI returns `valid` for the **conditional
action**. Its `foreign-prerequisites` contract has resolution
`conditional-user-mapping`. The `effect` field specifies the server, role
reference, authorization alternatives, existence guards and ordered
edits. Each edit records the required presence of its key. For ADD and
SET, `valueFrom` is the zero-based index of the literal in the typed
option list. The action does not duplicate credentials in the report.
The original SQL and its typed tree can still contain sensitive values.

The checker retains the obligation to supply `foreignState`. Only the
[concrete checker](foreign-catalog-contract.md) can produce a successor
inventory. The conditional proof assumes complete role and server
lookups, stable effective privileges, no inherited owner rights and no
intervening changes, event triggers or extension scripts. An installed
validator on the write path requires separate evidence. No foreign
connection is necessary for these catalog checks.

The checker distinguishes PUBLIC, the current actor, the session user
and named roles. A superuser or the direct server owner can change any
mapping. Other actors need USAGE on the server and may change only their
own mapping.

| Command | Missing role or server | Mapping absent | Mapping present |
| --- | --- | --- | --- |
| CREATE | `42704` | Insert with options | `42710`, or skip with IF NOT EXISTS |
| ALTER | `42704` | `42704` | Apply edits in order |
| DROP | `42704`, or skip with IF EXISTS | `42704`, or skip with IF EXISTS | Remove |

CREATE checks authorization **before** the mapping lookup, including
when IF NOT EXISTS might skip creation. ALTER and DROP look up the
mapping first. IF EXISTS can skip a missing mapping but cannot skip a
permission failure for an existing mapping. A denied change reports
`42501`. The existing [clause checks](foreign-prerequisites.md)
reject impossible edits when a guard cannot bypass them. The compact
action excludes option keys containing `=`, invalid names and unresolved
input contexts.

In [Lean](../SQLean/ForeignContract/MappingActions.lean),
`Action.exact` proves that resolving and applying the single mapping
edit matches the foreign catalog transition, including errors and skips.
`Action.preserves` establishes well-formedness of the resulting state.
`Plan.iff_success` relates a successful edit to the existence of a
concrete certificate for that exact successor in both directions.

## PostgreSQL 16.15 replay

The [gate](../scripts/check_mapping_actions_cli.py) checks 118 distinct
upstream SQL inputs on 30 server names, including 49 creations, 32
alterations and 37 drops. Each row below uses all 118 inputs. Tests
run the source and canonical forms independently in transactions that
roll back. For each success, the gate compares the action with the
concrete checker and the reread catalog, including option order.

| Fixture | Success or skip | Missing object or option | Duplicate |
| --- | ---: | ---: | ---: |
| No servers | 13 | 105 | 0 |
| Servers and roles, no mappings | 62 | 56 | 0 |
| Existing mappings without options | 55 | 15 | 48 |
| Existing mappings with seeded options | 65 | 0 | 53 |

Each command succeeds in at least one fixture. Additional controls
exercise the distinction between current and session users, lack of
USAGE, guarded skips, conflicting options and the ordered edit above.
The test wrappers have no handler or validator. The gate accepts
`--baseline` for the preceding executable and `--report-json PATH`
for the paired results.
