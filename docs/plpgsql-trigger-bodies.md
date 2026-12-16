# PL/pgSQL trigger invocation contexts

A zero-argument function returning `trigger` receives the PostgreSQL data-trigger variables. The static environment types `TG_RELID` as oid, `TG_NARGS` as integer, `TG_ARGV` as text[], and the operation, level, timing and object names with their built-in types. The generic context checks `RETURN NEW`, `RETURN OLD` and `RETURN NULL`. An event-trigger function instead receives `TG_EVENT` and `TG_TAG` and permits void completion. Calling either function directly from SELECT raises SQLSTATE 0A000.

A schema file can supply the invocation site alongside the ordinary table catalog. For example, an AFTER UPDATE statement trigger can declare the transition relations below.

```json
{"schema":"public","table":"samples","operation":"update","timing":"after","rowLevel":false,"oldTable":"old_rows","newTable":"new_rows"}
```

Place this object under `triggerInvocation`. The checker derives the physical relation's record descriptor, including PostgreSQL type and typmod, for NEW and OLD. Either row can be NULL at execution. A field assignment requires an existing, assignment-compatible field. Transition tables enter the read namespace for embedded SELECT; ordinary mutation targets continue to resolve against the base relation inventory. The specialized certificate verifies the body and excludes normal fallthrough. The CLI exposes this result as `triggerInvocationChecked`.

`TriggerContract.checkRegisteredBody` takes a successful CREATE TRIGGER registration, the OID of a supplied stored definition, and its qualified routine AST. It matches the installed handler OID, schema and name and derives a specialized certificate for every firing event. The caller supplies the body associated with that OID in its catalog snapshot. The registration can be checked separately when the source is unavailable.

The invocation profile covers ordinary tables at BEFORE or AFTER timing. View INSTEAD OF triggers, partition routing, SETOF trigger functions, computed transition-table queries outside the embedded SQL fragment and the catalog functions that expose event-trigger command lists require additional rules. Trigger ordering and the surrounding transaction remain external to the single-firing checks below. The native gate fires BEFORE and AFTER triggers, observes rows and transition relations, invokes a DDL event trigger, and exercises deferred failure and direct invocation. [Native replay](../scripts/check_plpgsql_trigger_bodies_cli.py)

## Row trigger firings with supplied images

The new gate uses 61 function definitions from PostgreSQL 16.15. With
`{"tables":[]}` each remains unsupported for a concrete firing. The 23
existing `trigger-fields` contracts are retained and 38 more functions now
report `trigger-transfer` with the control operations and outstanding
obligations. This applies to explicit table input. Four empty blocks
additionally expose the conditional failure `2F005` at firing. Function creation and the initial database replay stay
separate.

To request a single firing, supply the table descriptors, `triggerInvocation`,
`triggerBinding`, `triggerImages` and an integer `triggerDepth` from 1 to 128.
The binding must match the installed function, ordinary relation, trigger
name, event and timing bits, enabled status, argument count and encoded
argument bytes. The images contain `old`, `new` and `absentTargets`.
Use a positional array for each present record and null for an absent image.
For example, before an INSERT of two fields the images can be
`{"old":null,"new":[3,"red"],"absentTargets":[]}`. The gate reads
`pg_trigger` and `pg_attribute` in the transaction that fires each trigger.
The declaration is installed on a separate ordinary test table. This
does not replay the upstream partition trees, views or foreign tables.

Read `triggerTransfer.descriptorStatus` and `descriptorDiagnostic` for
whole-body binding. The firing judgment follows only the reached commands.
It records notices, warnings, SQLSTATE and the returned row. An AFTER trigger
ignores the return value. A BEFORE trigger that returns NULL suppresses the
operation. The reported `effectiveRow` describes what passes this trigger
boundary. Later triggers, constraints, partition routing and commit are
outside the judgment. In particular, a valid descriptor can still overflow
on a supplied integer, and a missing table in an unselected arm need not
prevent this firing.

For data effects, `triggerRelation` supplies the complete contents of one
additional visible, writable public heap in catalog column order. For
example, `{"schema":"public","name":"child","complete":true,"rows":[[5,8],[5,8]]}`
denotes two rows. Its matching table descriptor is required. The relation
must have no policies, constraints, rules or triggers. The output reports
per-command affected counts and final rows, compared as a multiset with
PostgreSQL. The checked subset includes nullable equality filters,
single-column integer and field updates, deletes and one-row inserts.
A non-strict pair lookup requires at most one matching row. An error returns
no partial table. A missing function requires a separate closed registry
and an explicit `plpgsqlRoutineAbsence` observation.

The dynamic command rule renders only an integer from a trigger image into
one bare INSERT. It parses the complete command before applying its effects.
The other expressions use the declared integer, printable ASCII text and
ISO date subset. The interpreter checks at most 256 steps. Exhaustion,
unsupported operations or incomplete evidence produce no firing proof.
Lean proves determinism, preservation of update cardinality, the delete
survivor condition, skipped IF arms, handler recovery and BEFORE/AFTER
return behavior.

Run `scripts/check_plpgsql_trigger_transfer_cli.py --local-bin` with a
PostgreSQL 16.15 binary directory. Its 310 source and canonical firings
cover 226 successes and 84 errors. Of those, 96 previously deferred calls
now yield 28 successes and 68 failures with supplied evidence. Another
16 reveal value-dependent errors following successful descriptor checks.
The gate also checks 122 unvalued declarations, six descriptor-only inputs
and 58 excluded snapshots. Of the excluded snapshots, 36 formerly received
a descriptor success. They now defer when the explicit firing data are
malformed or insufficient. Each input exercises contract, checked and
typed script reporting.
