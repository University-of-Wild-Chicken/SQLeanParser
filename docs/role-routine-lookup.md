# Role, routine and session lookup in a bootstrap catalog

The [Lean checker](../SQLean/InitialCatalog/RoleRoutineLookup.lean)
specializes unresolved role, procedure, removal and session requests
when the caller supplies `{"tables":[]}`, optionally with an empty
`rawModeVariables` list. Each judgment assumes the reported PostgreSQL
16.15 bootstrap catalog. An explicit role graph, routine registry,
foreign wrapper inventory or session snapshot retains its own rules.

## Resolution order

* ALTER ROLE and ALTER USER check the role before the database. An
  encoding reset with `SET NAMES` leaves the initially empty persistent
  settings unchanged. GRANT and REVOKE bind recipients before resolving
  the list of roles. Adding the current user to their own group fails
  with `0LP01`. Removing the same absent membership succeeds with a warning.
* ALTER FOREIGN DATA WRAPPER looks up the wrapper before its named
  handler or validator. A missing wrapper gives `42704` even if the
  handler schema is missing too.
* CALL checks argument expressions before resolving the procedure.
  A missing overload gives `42883`. A visible function can instead give
  `42809`. An inferred extended-protocol parameter needs separate evidence.
* A routine name without an argument list can identify a unique pinned
  routine or several overloads. These fail with `2BP01` and `42725`,
  respectively. A guarded removal can skip every missing target. The
  number skipped counts repetitions.
* RESET ALL is an identity operation in the stated idle session with
  no parameter overrides. A session with local or persistent overrides
  requires its own parameter inventory.

For example, both absent targets below produce notices. The later
statements resolve a pinned function and an ambiguous function name.
Each command is checked independently.

```sql
DROP FUNCTION IF EXISTS unseen_a, unseen_a;
DROP FUNCTION pg_catalog.now;
DROP FUNCTION pg_catalog.lower;
```

The result retains any earlier lookup plan in `staticContract` and the
original diagnostic in `roleRoutineLookup.priorDiagnostic`. The
[native test](../scripts/check_role_routine_lookup_cli.py) checks 42
generated probes in both spellings at both assurance levels. Ten succeed
without changing the projected state and 32 fail. The replay compares
catalog rows or session settings before and after the commands, checks
the notices and exercises additional names and explicit input contexts.
