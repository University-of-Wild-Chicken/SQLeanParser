# Data triggers that always reach the end

For a data trigger, reaching the end without an explicit `RETURN`
raises SQLSTATE `2F005`. The
[trigger fallthrough checker](../SQLean/PLpgSQL/TriggerFallthrough.lean)
can prove this outcome for **every entry** without a firing site.
For example, both choices below leave the trigger without a return.

```sql
CREATE FUNCTION audit_change() RETURNS trigger LANGUAGE plpgsql AS $$
BEGIN
  IF TG_OP = 'UPDATE' THEN
    NULL;
  ELSE
    IF FALSE THEN RETURN OLD; END IF;
  END IF;
END;
$$;
```

Under an explicit `{"tables":[]}` snapshot the body verdict is `invalid`
at the declarative tier and `rejected` at the checked tier. The
diagnostic is `postgresql.2F005`. In the body report,
`triggerFallthrough.scope` is `every-entry`, `frameUnchanged` is true,
and `control` records the recognized operations in the source. For this example the list
includes the unreachable return because it records the program structure.

A site-dependent return such as `IF TG_OP = 'UPDATE' THEN RETURN NEW;
END IF;` keeps its open contract. An explicit firing can select the
path through the [trigger transfer checker](plpgsql-trigger-bodies.md).
The universal verdict neither claims the function was installed nor
predicts whether a trigger will fire. A `WHEN (false)` clause can skip
the function entirely. The implicit initial catalog still reports
registration and its own invocation evidence separately.

## What is proved

The rule requires the existing typed data-trigger header and control
projection, a scalar trigger result, and a table-only snapshot with no
trigger site or invocation inputs. It applies under the stock PL/pgSQL
handler with built-in operations and sufficient resources.

* `Silent` accepts an empty program, a sequence of `NULL` commands,
  and conditionals whose selected arm and continuation are silent.
  Literal booleans select one arm. For `FOUND` and equality tests of
  `TG_OP`, `TG_WHEN` or `TG_LEVEL` against text, both arms must qualify.
  This avoids using a row value, relation lookup or assumed event.
* `Silent.all_observations` proves normal completion under arbitrary
  metadata choices. `Silent.resume` proves that the existing trigger
  machine can continue with exactly the incoming frame. Its
  determinism gives `Silent.exact`, an equivalence between a complete
  run and the unchanged frame with error `2F005`.
* `Certificate.agrees` proves that a concrete firing certificate
  for the same declaration has the same outcome. A possible path
  to the end cannot establish this result by itself.

## PostgreSQL 16.15 checks

Four unchanged declarations move from conditional to invalid with an
explicit empty table list. They are
[object_address.sql line 36](../fixtures/statement_families/sources/postgres/src/test/regress/sql/object_address.sql#L36)
and [triggers.sql line 1402](../fixtures/statement_families/sources/postgres/src/test/regress/sql/triggers.sql#L1402),
[line 1413](../fixtures/statement_families/sources/postgres/src/test/regress/sql/triggers.sql#L1413)
and [line 2751](../fixtures/statement_families/sources/postgres/src/test/regress/sql/triggers.sql#L2751).
The first declaration still fails registration with `3F000` in a
fresh database because the schema is absent. The native test verifies
that failure before creating the schema for its firing experiments.

[The regression check](../scripts/check_plpgsql_trigger_fallthrough_cli.py)
compares both SQL forms and both assurance tiers with empty and
nonempty table lists. It also checks the previous deferrals, six open
controls, the unchanged initial outcomes and a supplied firing site.
Each of the four original definitions and nine additional programs
is installed in both spellings. Each installation is tested in
17 contexts, comprising six before/after row cases, eight before/after
statement cases including `TRUNCATE`, and three `INSTEAD OF` view
cases. All 442 firings raise `2F005`, with the original data retained.
All 26 skipped firings allow the insert to succeed.

Across the 585 direct PL/pgSQL inputs, explicit empty-table results
are 203 valid, 161 invalid and 221 conditional. The initial-catalog
results remain 311 valid, 226 invalid and 48 conditional.

