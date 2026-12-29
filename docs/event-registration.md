# Event trigger registration and enablement

A trigger declaration uses a zero-argument function returning
`event_trigger`. An ordinary integer function fails the return-type
check even if it has the right argument list.

```sql
CREATE EVENT TRIGGER demo ON ddl_command_end
EXECUTE FUNCTION pg_backend_pid();
```

The [Lean registration rule](../SQLean/EventTriggerContract/Registration.lean)
checks the event, tag filters, ownership, name and function result using
the event trigger contract. The example reaches `42P17`. A public
application function is assumed installed with the displayed signature
only if the unqualified name cannot collide with a stock routine.
An unmodeled stock handler stays open.

For CREATE the trigger name is free. For ALTER the initial trigger
is enabled in origin mode on `ddl_command_end`, with a specified
public handler and no filters. The theorem `edit_only` shows that
changing enablement preserves the other fields. The `eventRegistration`
field records the relevant catalog before and after the command or
the failing SQLSTATE. Each decision includes its conditions. A supplied
`eventTriggerState` continues through the complete inventory checker.

The [PostgreSQL 16.15 replay](../scripts/check_event_registration_cli.py)
uses a disposable cluster and rolls each spelling back independently.
It installs the required public function or initial trigger and compares
`pg_event_trigger` joined with `pg_proc` before and after each success.
It also checks that altering an absent trigger fails in a fresh catalog.
The [results](corpus/typed-coverage-v0.37/2026-12-27-catalog-and-privileges/event-registration.json)
cover 18 successful declarations, one return-type error and four successful
edits upstream, plus four generated edits. Handler execution is outside
the registration judgment.
