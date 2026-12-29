# PL/pgSQL entry with dynamic command text

A PL/pgSQL function that executes a text argument can be installed before
its caller chooses a command. For example, this helper returns the state
of the command it runs.

```sql
CREATE FUNCTION pg_temp.observe(q text) RETURNS text LANGUAGE plpgsql AS $$
BEGIN EXECUTE q; RETURN '00000';
EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE;
END $$;
```

With no `--schema`, the body has `status = valid` at the contract tier
and `status = checked` at the executable tier. Its `commandContext` lists
the exact environments under which the checker established that result.

```json
{
  "kind": "dynamic",
  "policy": "checked-bindings",
  "schema": "pg_temp",
  "installation": "temporary",
  "rule": "discard",
  "bindings": [
    {"tables": [], "plpgsqlCommandText": "SELECT 3 AS a"},
    {"tables": [], "plpgsqlCommandText": "SELECT 7 AS a"}
  ]
}
```

Each binding describes a separate entry in a fresh session. The
`invocationAssurance` field preserves the unbound caller's
`unsupported` status, `plpgsql_dynamic_sql` diagnostic and
`staticContract`. For a specific invocation, pass the complete environment
with `--schema`. The [supplied-command checker](plpgsql-dynamic-sql.md)
checks that input separately and reports `dynamicCommandBinding` when
it can resolve the command. An explicit empty table list alone supplies
no command.

## Checking your own command list

Save the following as `commands.json` to check the example function with
two other commands.

```json
{
  "tables": [],
  "plpgsqlCommandBindings": [
    {"tables": [], "plpgsqlCommandText": "SELECT 29 + 2 AS x"},
    {"tables": [], "plpgsqlCommandText": "SELECT 11 + 2 AS x"}
  ]
}
```

```sh
.lake/build/bin/sqlean --assurance contract --schema commands.json < observe.sql
```

The body response has policy `supplied-bindings`. Every list item is
a complete single-command environment. The result preserves their order,
including repeated entries. Set `plpgsqlInitialCatalog` to true inside each
environment that requires a fresh session. A second input goes in
`plpgsqlCommandSecondArgument` in that same object. See the
[session rules](plpgsql-dynamic-sql.md) for supported shapes.

The request only accepts the empty table list and the command list at
the outer level. The list must be nonempty. Replacing the second command
with `SELECT $1` leaves the body `unsupported` with diagnostic
`plpgsql_command_bindings` because the wrapper supplies no USING parameter.
An incomplete family has no positive entry certificate. To diagnose one
member, submit its environment separately. A handled exception may have
its own single-call contract.

With an explicit command list, the surrounding CREATE result can be
`unsupported` because the request supplies no registration catalog.
The conditional entry check validates installation in its own stated
environment. The [caller-selected replay](../scripts/check_dynamic_bindings_cli.py)
checks 72 further native inputs on both spellings and both assurance tiers,
including SELECT expressions, typed parameters and multi-column JSONB
capture. It also tests 36 lists with a failing final member, malformed
environments and independent per-statement snapshots.

A separate test renames the function and its argument. It checks the
unqualified name and the same declaration in `public`, `pg_temp` and a
supplied schema. Each accepts three additional commands on both spellings.
The checker withholds the entry certificate in `pg_catalog` and in
the reserved `pg_forbidden` namespace.

## Installation and body conditions

The [entry certificate](../SQLean/PLpgSQL/DynamicEntry.lean) links the
original function header and stored body to a checked PL/pgSQL
installation. It uses the [dynamic obligation](../SQLean/PLpgSQL/DynamicObligation.lean)
to determine the command source, result type, session requirements and
remaining checks. `Entry.specialize` supplies both the compiled definition
and a checked target for each listed argument environment. The proof
requires a nonempty list and checks every member with the
[command](../SQLean/PLpgSQL/CommandEntry.lean) or
[session](../SQLean/PLpgSQL/SessionEntry.lean) checker. A missed member
prevents certification of that list.

The contract assumes the stated non-null arguments, stock PostgreSQL
16.15 catalogs and PL/pgSQL settings, no shadowed built-ins and no
intervening changes. The displayed bindings limit the positive body
claim. Other argument texts, planning, data-dependent results, side
effects and runtime errors require separate evidence.

Creation remains independent. Direct assurance keeps `creationAssurance`.
In `--postgres-typed`, `static` describes creation and
`static.bodyAssurance` describes entry. In the frozen population 35
functions install in a new temporary namespace. The original
`CREATE FUNCTION enum_test.observe` fails with `3F000` in a fresh database.
Its `supplied-schema` entry requires creating an empty writable
`enum_test` schema before installing the function. The original creation
failure remains visible.

## PostgreSQL 16.15 replay

The [gate](../scripts/check_dynamic_entry_cli.py) extracts the 36 original
dynamic declarations from the [frozen CLI literals](../scripts/check_literal_statement_coverage.py).
It verifies both SQL spellings and the complete list of arguments against
pinned digests before any native execution. Surrounding fixture statements
are never executed.

| Body rule | Declarations | Bindings per spelling |
| --- | ---: | ---: |
| `discard` | 17 | 34 |
| `prepare` | 10 | 25 |
| `view` | 5 | 10 |
| `stock-probe` | 2 | 4 |
| `jsonb-capture` | 2 | 4 |
| **Total** | **36** | **77** |

Both Boolean branches run for the two helpers that conditionally execute
a prepared statement. The sort helper also prepares `SELECT $1 AS a`
with an explicit integer parameter. The ordered view helper receives
both `id` and `val`. Every call gets a fresh backend and a rolled-back
transaction. The gate checks returned text, JSON and SQLSTATE values
and verifies that no prepared statements or temporary views remain
after the call.

The event-trigger helper returns `42704` because its cleanup attempts
to drop an absent trigger. The gate also tests five caught `42703`
errors from missing columns, eight unsupported argument environments
and seven mutations that must remain outside the entry rule. Mutated
declarations are checked only by the parser.

```sh
python3 scripts/check_dynamic_entry_cli.py \
  --local-bin /path/to/postgresql-16.15/bin \
  --report-json .lake/dynamic-entry.json
```

The gate uses psycopg 3. Select a build with `--binary /path/to/candidate`
or check the prior deferrals with `--baseline --binary /path/to/prior`.
Both runs verify the same creation judgments, unresolved caller contracts
and native outcomes.
