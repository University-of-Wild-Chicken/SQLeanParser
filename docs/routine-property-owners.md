# ALTER routine properties from ownership evidence

`ALTER FUNCTION`, `ALTER PROCEDURE` and `ALTER ROUTINE` can reuse one existing
ownership inventory. Supply `tables: []` with exactly one of `objectOwners`,
`renameState` or `catalogObjects`. An empty `rawModeVariables` list is allowed.
The surrounding registration must be legal. The nested owner state must close
the requested `pg_proc` name across its namespaces and supply an effective
search path containing `pg_catalog`. A qualified target needs a usable schema.

For example, `ALTER FUNCTION public.f STRICT` can update the only visible
function called `f` when its owner is inherited by the current user. The result
identifies the OID and the ordered writes in
[`routinePropertyUpdate`](routine-property-prerequisites.md#updating-a-routine-from-its-identity).
The prior strictness is unknown. The checker leaves `catalogUnchanged` and
`outputRoutinePropertyState` absent even when the native command happens to
leave the old values in place.

## Lookup and completion

The [Lean projection](../SQLean/RoutinePropertyContract/Owners.lean) processes
every competing row in search-path order. `Observed.identities_exact` preserves
its OID, namespace, name, owner, routine kind and ordered input types.
`Observed.ownership` characterizes access through superuser status, direct
ownership or an inherited role. Permission to switch to a role alone is
insufficient. Earlier schemas mask equal signatures before PostgreSQL applies
the routine kind filter for omitted argument lists.

Candidate target functions and procedures have stock input types from
`bool`, `int2`, `int4`, `int8`, `text`, `varchar`, `numeric` and `uuid`. The basic
projection of a nonempty argument list needs `pg_catalog` first and closed
`pg_type` rows at the stock OIDs for the requested types. It defers for
an unrepresentable competitor or when a procedure or routine could have
a different match after adding OUT parameters. `Observed.full_guard` and
`independent_lookup` prove that each admitted second lookup preserves the
input result for all consistent placements of OUT arguments.

`Observed.complete` constructs a full certificate for every legal completion
that agrees on name resolution, namespace access, ownership and superuser
status and contains the resolved attribute row. It proves that applying
the reported writes to that row yields the certified updated row. Unrelated
objects, existing settings and support rows may vary. A positive `ROWS`
estimate still requires the set-returning flag. A closed `pg_proc`
name can exclude a missing `SUPPORT` routine. A matching function needs
its return type. [Return facts and exact signature lookup](routine-planner-facts.md)
also cover shadowed types and nested all-argument signatures. `Observed.excludes` rules out certificates for
missing, ambiguous, wrong-kind and unowned targets when candidate lists and
ownership decisions agree. An open name supplies no absence evidence.

## PostgreSQL 16.15 comparison

The [paired check](../scripts/check_routine_property_owners_cli.py) takes the
48 generated pairs left conditional by the tables-only contract. The table
counts each pair once per database setup for one inventory form.

| Database setup | Valid | Invalid | Unsupported |
| --- | ---: | ---: | ---: |
| No target | 0 | 48 | 0 |
| Scalar functions | 41 | 3 | 4 |
| Procedures | 0 | 48 | 0 |
| Set-returning functions | 41 | 3 | 4 |
| Overloaded functions | 2 | 46 | 0 |
| Total | 84 | 148 | 8 |

Across all three forms, 696 of 720 generated observations are decided.
The remaining 24 need the stored set-returning flag.
Another 112 controls exercise explicit signatures, inherited ownership, OUT
parameters, schema masking, type shadowing and incomplete inventories. Across
both cohorts the prior parser deferred all 832 observations. The new checker
accepts 303, rejects 489 and defers 40. Both SQL spellings and both assurance
levels are checked. The test compares native SQLSTATEs and replays successful
updates against the actual ordered `pg_proc` attributes after each command.

Run the script with `--local-bin` pointing to PostgreSQL 16.15 binaries.
For the prior parser add `--baseline --binary PATH`. Both invocations require
the same digest of SQL spellings, native results and original withholding
mask. The status checks account for the 21 previously withheld cases now
settled by the existing inventories.
