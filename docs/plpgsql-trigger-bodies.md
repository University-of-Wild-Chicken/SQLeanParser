# PL/pgSQL trigger invocation contexts

A zero-argument function returning `trigger` receives the PostgreSQL data-trigger variables. The static environment types `TG_RELID` as oid, `TG_NARGS` as integer, `TG_ARGV` as text[], and the operation, level, timing and object names with their built-in types. The generic context checks `RETURN NEW`, `RETURN OLD` and `RETURN NULL`. An event-trigger function instead receives `TG_EVENT` and `TG_TAG` and permits void completion. Calling either function directly from SELECT raises SQLSTATE 0A000.

A schema file can supply the invocation site alongside the ordinary table catalog. For example, an AFTER UPDATE statement trigger can declare the transition relations below.

```json
{"schema":"public","table":"samples","operation":"update","timing":"after","rowLevel":false,"oldTable":"old_rows","newTable":"new_rows"}
```

Place this object under `triggerInvocation`. The checker derives the physical relation's record descriptor, including PostgreSQL type and typmod, for NEW and OLD. Either row can be NULL at execution. A field assignment requires an existing, assignment-compatible field. Transition tables enter the read namespace for embedded SELECT; ordinary mutation targets continue to resolve against the base relation inventory. The specialized certificate verifies the body and excludes normal fallthrough. The CLI exposes this result as `triggerInvocationChecked`.

`TriggerContract.checkRegisteredBody` takes a successful CREATE TRIGGER registration, the OID of a supplied stored definition, and its qualified routine AST. It matches the installed handler OID, schema and name and derives a specialized certificate for every firing event. The caller supplies the body associated with that OID in its catalog snapshot. The registration can be checked separately when the source is unavailable.

The invocation profile covers ordinary tables at BEFORE or AFTER timing. View INSTEAD OF triggers, partition routing, SETOF trigger functions, computed transition-table queries outside the embedded SQL fragment and the catalog functions that expose event-trigger command lists require additional rules. Data, trigger ordering, row suppression, ignored AFTER return values and actual execution remain PostgreSQL behaviors. The native gate fires BEFORE and AFTER triggers, observes rows and transition relations, invokes a DDL event trigger, and exercises deferred failure and direct invocation. [Native replay](../scripts/check_plpgsql_trigger_bodies_cli.py)
