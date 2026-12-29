# CREATE TRIGGER prerequisites

A trigger needs a firing relation. A constraint trigger with `FROM`
also needs the referenced relation. For example, consider this command.

```sql
CREATE CONSTRAINT TRIGGER a AFTER UPDATE ON t FROM u
FOR EACH ROW EXECUTE PROCEDURE f();
```

With a complete inventory of trigger targets, the [typed checker](../SQLean/TriggerContract/TargetLookup.lean)
can rule out registration as soon as either lookup fails.

| Relations in the supplied tables | Decision |
| --- | --- |
| None | `trigger.missing_relation` for `t` |
| Only `t` | `trigger.missing_relation` for `u` |
| Both `t` and `u` | Registration remains open until the trigger metadata is available |

The [specification](../SQLean/TriggerContract/Spec.lean) proves that a
registration resolves each required name to a visible target and that
each such target has a corresponding table descriptor. The checker
rules out a certificate for the exact catalog and for every richer
catalog whose target names are covered by the supplied projection.
The result carries `refutation = closed-trigger-target`. Its
`trigger-prerequisites` object identifies the missing path in
`missingRelation`, preserves the event and handler details and has
no remaining obligations. Earlier failures can determine which SQLSTATE
PostgreSQL reports first. Invoking a trigger handler is a separate step.

## When a table list suffices

The [compact lookup](closed-alter.md#what-the-table-list-must-cover)
requires every possible target on the effective search path or in the
requested schema to be represented by a supplied table name, a named key
index or a stock relation. Views, foreign tables, partitions and temporary
relations count. Omitting one can change the decision. The lookup
conservatively retains obligations for a matching name in another schema,
an incomplete key inventory, database-qualified paths, system names and
identifiers requiring truncation. An inventory containing `triggerState`
or `tableNamespace` uses the detailed registration checks.

The [upstream replay](../scripts/check_trigger_targets_cli.py) compares
both spellings of 399 accepted PostgreSQL 16.15 declarations in both
assurance modes. With `{"tables":[]}`, 389 previously deferred statements
now have missing-target refutations. PostgreSQL reports 376 missing
relations and 13 missing schemas. Nine earlier structural rejections
are unchanged. The command on `pg_description` still needs catalog
information. The native instance reports `42501` for that command.
A separate control using a temporary table named `pg_description`
registers a trigger successfully. Another control shows that a role
without schema access can get `42501` even on an absent target.

## Generated commands

Of 111 generated trigger commands, 64 have misplaced DEFAULT predicates
and 12 have other structural conflicts. These include eight transition
table violations, one timing conflict, one repeated UPDATE OF name,
one decimal WHEN predicate and one statement-level reference to a row
column. Without a supplied schema the initial catalog reports `42P01`
for the other 47 commands and retains the 64 DEFAULT diagnostics.
With an explicit empty namespace, all 111 report `42P01`.

The [generated replay](../scripts/check_trigger_production_pairs_cli.py)
first supplies a descriptor for `witness_1`. The 35 structurally open
commands still require handler and registration evidence. Removing that
descriptor from the compact inventory rules out those 35 registrations
and leaves all 76 structural rejections unchanged. The replay also
compares the original and rendered SQL on six PostgreSQL inventories
covering absence, handler lookup, column lookup, successful installation,
duplicate identity and view targets. The matching ordinary table accepts
35 commands per spelling.
