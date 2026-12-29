# Conditional routine removal

```sql
DROP FUNCTION effect_probe
```

When no argument list is written, PostgreSQL needs a unique visible
routine. With `{"tables":[]}`, the checker can exhibit a catalog where
the sole visible candidate is an owned, unpinned function with no inputs
and no dependents. The result is valid under those assumptions. The
omission of a signature does not imply that the real function is nullary.

The `routineDropAction` field records the assumed overloads, application
domains and a complete `routineDropState` for this deletion. Supplying
that state explicitly lets the caller inspect the resulting graph and
the exact `removedAddresses`. An explicit empty registry instead produces
`42883` for this example. A second overload can make the name ambiguous
(`42725`). A dependent view can block the default RESTRICT operation
(`2BP01`).

## How the checker chooses and verifies a catalog

The [Lean checker](../SQLean/RoutineDropContract/Actions.lean) accepts
distinct unqualified application names. It uses the input identity
from `pg_proc`, omitting OUT arguments and retaining INOUT arguments.
It selects an ordinary procedure for DROP PROCEDURE and an ordinary
function for DROP FUNCTION or DROP ROUTINE. It supports a limited
set of stock types, including integer arrays, and can bind a visible
application type to a domain over integer.

Each target must resolve in the same catalog with `pg_catalog` then
`public` on the search path. The actor owns each target. The graph
records normal dependencies on the public schema and any application
domains. Application OIDs are local identifiers. Each target has a
closed dependency list with no dependents, extension membership or
internal ownership. A caller with its own registry or dependency state
keeps the existing [lookup and removal rules](routine-drop-prerequisites.md).

The certificate checks the input graph, the selected addresses, the
deletion step, the exact removed addresses and the resulting graph.
`Checked.survives` characterizes every surviving object. `Checked.unique`
proves that another certificate for this command and graph has the same
output. Execution locks, hooks, concurrent DDL and unreported objects
remain outside this contract.

## PostgreSQL 16.15 comparison

The [test](../scripts/check_routine_drop_actions_cli.py) compares 83
upstream statements in both spellings. They name 93 targets, with seven
statements removing multiple routines and 44 targets omitting signatures.
Before setup, three commands succeed, 78 fail with `42883` and two fail
with `42704`. After installing each projected set of targets, the test
checks `pg_proc` and `pg_depend`, performs each removal and verifies that
the targets disappeared. All 83 succeed. Each trial rolls back.

The separate generated grammar probes include 60 routine removals.
The new contract decides 48. Seven with repeated names and five with
stock names still require more information.

```sh
python3 scripts/check_routine_drop_actions_cli.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" \
  --report-json .lake/routine-drop-actions.json
```
