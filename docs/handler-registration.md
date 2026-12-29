# PostgreSQL handler registration

A handler can exist and still have the wrong return type. For example,
the table access method handler cannot serve as an index handler.

```sql
CREATE ACCESS METHOD bogus TYPE INDEX HANDLER heap_tableam_handler;
```

PostgreSQL 16.15 reports `42809`. The [registration rule](../SQLean/HandlerContract/Bootstrap.lean)
supplies the existing handler checker with eight stock function signatures,
seven access methods, four languages and a vacant public conversion
catalog. It assumes the bootstrap superuser and the reported search path.
It applies to the empty table list when each required routine name is
covered and the target meets the namespace and replacement guards.

The `present` theorem ensures that a covered stock name has a function
in the projection. An unmodeled stock function such as `lower` leaves
the obligation open. The [native test](../scripts/check_handler_registration_cli.py)
compares all overloads of the covered names against `pg_proc` and
checks the method inventory against `pg_am`.

Read `handlerRegistration.before`, `after` and `sqlstate` for the
registration outcome. The replay compares the inserted row in
`pg_language`, `pg_am` or `pg_conversion` on success. A failure has
no resulting state. The conditions on encoding conversion include
acceptance of the specified pair by the built-in converter. Later calls
to a registered language or access method are outside the judgment.

The [replay](corpus/typed-coverage-v0.37/2026-12-27-window-and-catalog/handler-registration.json)
records 11 successful registrations and five errors among 16 upstream
statements. The 14 generated scripts all fail lookup under these conditions.
