# Checking a PL/pgSQL body after installation

If a fresh database lacks a type or schema, the definition can fail
before the body runs. SQLean keeps this first error. In the default
profile it can also check the same source under a specific installation.

Save this function as `event.sql`.

```sql
CREATE FUNCTION logspace.record_event() RETURNS trigger AS $$
BEGIN
  NEW.note := NEW.note || 'x';
  RETURN NEW;
END;
$$ LANGUAGE plpgsql;
```

From the repository root, run the built parser on the definition.

```sh
.lake/build/bin/sqlean --postgres-typed < event.sql
.lake/build/bin/sqlean --assurance contract < event.sql
.lake/build/bin/sqlean --assurance checked < event.sql
```

In the first command, `statements[0].static` reports `postgresql.3F000`
because the schema is absent. Its `bodyAssurance` has a second judgment.
After creating the schema, installing the function and firing it once
as a row trigger, the body appends `x` to a non-null text value and
preserves SQL NULL. The other two commands put the body at the top level
and keep the original refusal in `creationAssurance`.

| Field on the body | Meaning |
| --- | --- |
| `installedBody` | The checked entry point, environment and outcome. A null SQLSTATE means success. |
| `externalConditions` | Assumptions including privileges, stock behavior, input bounds and available resources. |
| `invocationAssurance` | The earlier unresolved caller, including its diagnostic and any independent body fact. |
| `directContract` | The original direct obligation when it differs from the caller's obligation. |

To try the same installation in a fresh PostgreSQL 16.15 test database,
run this script with psql from the directory containing `event.sql`.

```sql
BEGIN;
CREATE SCHEMA logspace;
\i event.sql
CREATE TABLE public.probe (note text);
CREATE TRIGGER tg BEFORE INSERT ON public.probe
  FOR EACH ROW EXECUTE FUNCTION logspace.record_event();
INSERT INTO public.probe VALUES (NULL), ('雪') RETURNING note;
ROLLBACK;
```

The two results are NULL and `雪x`. Changing the table to omit the
field falls outside this installation. A caller that supplies a trigger
descriptor gets a separate check against that descriptor.

## When spelling changes the result

Replace both instances of `NEW.note` with `NEW.strict` and give the
table a text column named `"strict"`. PostgreSQL accepts the definition.
The bare reserved word prevents PL/pgSQL from allocating a field datum.
The right-hand lookup raises `42703` when the trigger fires, even on NULL
input. Quoting either field reference as `NEW."strict"` allocates a
shared datum and allows the append. The canonical renderer quotes both.

The following example has a different ambiguity.

```sql
CREATE FUNCTION read_count(current counter_type) RETURNS void AS $$
BEGIN
  GET CURRENT DIAGNOSTICS current = ROW_COUNT;
  RETURN;
END;
$$ LANGUAGE plpgsql;
```

The missing type produces `42704` in a fresh database. After installing
a composite type `counter_type` with one integer field, the parameter
shadows the explicit CURRENT keyword. Validation fails with `42601`.
The same failure occurs when the type is a domain over integer. The
canonical form drops CURRENT, so validation now succeeds for that domain.
The composite remains an invalid scalar destination with `42601` for a
different reason. Disabling body validation postpones the composite
failure until compilation.

These pairs have equal typed trees. Evaluate the exact SQL to be run.
The [name replay](../scripts/check_plpgsql_installed_names_cli.py) compares
both spellings against PostgreSQL, including quoted references, comments
and triggers that reach the end without a return.

## Backend polling

This example checks the loop used by the upstream `test_extensions`
psql script after client expansion. The example PID is illustrative.
Save the following text as `poll.sql` for static checking.

```sql
DO $$
DECLARE c int = 0;
BEGIN
  WHILE (SELECT count(*) FROM pg_stat_activity WHERE pid = 42) > 0 LOOP
    c := c + 1;
    PERFORM pg_stat_clear_snapshot();
  END LOOP;
  RAISE LOG 'test_extensions looped % times', c;
END;
$$;
```

```sh
printf '%s\n' '{"tables":[],"plpgsqlBackendCounts":[1,0]}' > counts.json
.lake/build/bin/sqlean --assurance contract --schema counts.json < poll.sql
```

A cached count can still include a disconnected backend. The first
positive observation increments the counter and clears the snapshot.
The zero ends the loop. The report's `backendPolling` has `clears = 1`,
`logged = 1` and a null SQLSTATE. At an initial counter of 2147483647
the same sequence raises `22003` before any refresh or log message.

The explicit input takes at most 1,024 observations, all ones followed by
one zero. Without counts, the result assumes a zero within the reported
`maxClears` bound. It makes no prediction about when a live peer will exit.
The [Lean rule](../SQLean/PLpgSQL/InlinePolling.lean) proves the refresh
count and outcome for every such finite sequence. The [native test](../scripts/check_plpgsql_polling_cli.py)
uses private sessions, observes the active query, disconnects a peer and
checks cached and refreshed results. Removing the refresh leaves the
program outside this rule.

See the [coverage report](corpus/typed-coverage-v0.37/2026-12-27-installed-bodies/README.md)
for all eleven source occurrences and the separate psql replay.
