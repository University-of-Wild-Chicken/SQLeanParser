# Conditional routine removal in PostgreSQL 16

```sql
DROP FUNCTION IF EXISTS public.gone(integer) CASCADE
```

With only an empty `tables` list, the checker knows which signature
this command requests. It cannot tell whether the function exists.
The `sqlean-pg16-drop-routine-v0.1` profile returns `valid` or
`checked` for a conditional `routineEffect`. The report retains the
`staticContract` prerequisites and supplies neither `routineDropped`
nor a successor registry.

The rule covers a single FUNCTION, PROCEDURE or ROUTINE with a written
argument list, including `()`. The name must be unqualified or in
`public`. Stock routine names and names starting with `_pg_` are
excluded. The signature must use supported types with unshadowed
built-in names and aliases.

## Applying the effect

A complete `routineRegistry` determines the visible overload. Lookup
checks the input signature and, for PROCEDURE and ROUTINE, also
considers the full argument list. Absence succeeds only with IF EXISTS.
An ambiguous match or wrong kind prevents removal.

For a matching function, the example removes only that identity and
preserves the other definitions in order. Both registries must validate.
The model requires `dropConditions.mayDropAll` and
`dropConditions.noDependents` even for CASCADE. PostgreSQL can also
remove a dependent view under CASCADE. The checker leaves that case
unsupported. Extension ownership, concurrent changes and event triggers
remain external.

The [Lean proof](../SQLean/CallContract/Removal.lean) characterizes
when a certificate exists and proves the resulting registry is unique.
The [report builder](../SQLean/CallContract/RemovalJson.lean) witnesses
both successful removal and failure under different registries.

## Verification

The [gate](../scripts/check_routine_removal_effects_cli.py) pins 271
upstream source and canonical pairs. Of these, 216 FUNCTION, six
PROCEDURE and one ROUTINE gain conditional results. The other 48 retain
`call_environment`.

For both spellings of all 223, a private PostgreSQL 16.15 cluster
checks missing, authorized and unauthorized targets. Missing targets
yield seven guarded skips and 216 errors. Each successful removal
preserves two same-name overloads. Seven controls include wrong-kind,
permission and dependent-view cases. Every trial rolls back.

```sh
python3 scripts/check_routine_removal_effects_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_routine_removal_effects_cli.py --local-bin /usr/lib/postgresql/16/bin --baseline --binary "$PRIOR"
```
