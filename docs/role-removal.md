# Conditional role removal in PostgreSQL 16

```sql
DROP ROLE IF EXISTS reader
```

The actor needs SUPERUSER or CREATEROLE even when `reader` is absent.
With that authority, IF EXISTS leaves the catalog unchanged for a missing
role. Without IF EXISTS, a missing role prevents removal.

If `reader` exists, a non-superuser also needs ADMIN on it and cannot
remove a superuser. The target must differ from the current, session and
bootstrap roles. It must own no schema or database and have no other
blocking dependencies. Memberships involving the target as role or
member are removed. Any surviving grant issued by the target blocks
removal. Without a membership graph, `dropClear` must certify that the
role has no memberships or other dependencies.

## What the report guarantees

The `sqlean-pg16-role-ddl-v0.1` profile covers single ordinary names in
DROP ROLE, DROP USER and DROP GROUP. The conditional rule excludes
reserved `pg_` names.

- With only an explicit empty `tables` list, `valid` or `checked` certifies
  the conditional `roleEffect`. The report retains `rolePrerequisites`
  and supplies no `outputCatalog`. Both success and denial remain possible.
- With complete role names in `schemaState`, a missing unguarded target,
  an active role or a schema owner gives `role.no_transition`. The first
  SQLSTATE still depends on the actor. Guarded absence leaves authority open.
- With a [full role catalog](role-ddl.md), a successful removal deletes
  the role, its memberships and its settings, including database-specific
  settings. The checker recomputes effective privileges from the supplied graph.

For well-formed states with a known current actor, the [Lean proof](../SQLean/RoleContract/Removal.lean)
characterizes exactly when a transition exists and fixes its stored
result independently of cached privileges. The [certificate](../SQLean/RoleContract/RemovalJson.lean)
ties both guarantees to the parsed command.

## Verification

The [native gate](../scripts/check_role_removal_effects_cli.py) checks
source and canonical SQL for 258 upstream drops in isolated PostgreSQL
16.15 transactions. With absent targets, an authorized actor gets 230
missing-role errors and 28 guarded skips. An ordinary actor gets 258
permission errors. With targets present, the gate compares all 258
projected successors and verifies rollback. Seven additional authority
and dependency cases run for each spelling of ROLE, USER and GROUP.

```sh
python3 scripts/check_role_removal_effects_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_role_removal_effects_cli.py --local-bin /usr/lib/postgresql/16/bin --baseline --binary "$PRIOR"
```
