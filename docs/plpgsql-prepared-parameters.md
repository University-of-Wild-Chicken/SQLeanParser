# PL/pgSQL helpers that infer PREPARE parameters

A prepared statement can acquire parameters even when PREPARE has no
type list. PostgreSQL fixes each slot's type at its first coercion.
A later cast uses the existing parameter. This matters to a helper
that prepares a query and then tries to execute it without arguments.

## Example

The [set-operation helper](../scripts/check_set_operations_cli.py)
uses the following control flow in the `set_stage` variant.

```sql
CREATE FUNCTION pg_temp.set_stage(q text, execute_it boolean)
RETURNS text LANGUAGE plpgsql AS $$
DECLARE result text;
BEGIN
  EXECUTE 'PREPARE set_probe AS ' || q;
  IF execute_it THEN EXECUTE 'EXECUTE set_probe'; END IF;
  DEALLOCATE set_probe;
  RETURN '00000';
EXCEPTION WHEN OTHERS THEN
  result := SQLSTATE;
  IF EXISTS (SELECT 1 FROM pg_prepared_statements WHERE name='set_probe') THEN
    DEALLOCATE set_probe;
  END IF;
  RETURN result;
END $$;
```

Save these invocation facts in `call.json` and pass the declaration to
`sqlean --assurance contract --schema call.json`.

```json
{
  "tables": [],
  "plpgsqlInitialCatalog": true,
  "plpgsqlCommandText": "SELECT $2::int AS i, $1::text, $2::bigint",
  "plpgsqlCommandSecondArgument": true
}
```

The body's `preparedParameters` report shows that the second slot stays
integer even though the third output column is bigint.

```json
{
  "parameterTypes": ["text", "integer"],
  "outputTypes": ["integer", "text", "bigint"],
  "missingParameter": null,
  "prepare": "00000",
  "plan": null,
  "execute": "42601",
  "deallocate": "handler",
  "returned": "42601"
}
```

The helper returns normally. Its handler catches the inner arity error
and deallocates the plan. If the flag is false the helper skips EXECUTE,
deallocates on the normal path and returns `00000`.

## Static contract

The [parameter checker](../SQLean/PLpgSQL/PreparedParameters.lean) reuses
the [session command matcher](../SQLean/PLpgSQL/SessionCommand.lean) for
the complete routine, including the command construction, branches,
handlers and plan names. A complete non-null `routineInvocationArguments`
vector can also provide the inputs. The invocation assumes the stock
PostgreSQL 16.15 environment, default resolution of built-ins, access to
the required system views, empty prepared and temporary inventories and
no concurrent catalog changes. Creation is judged separately.

* Plain SELECT target lists, simple filters and VALUES rows contribute
  numbered occurrences in analysis order. A cast determines a slot OID
  without a type modifier. The query retains the result modifier.
  Integer and Boolean literal peers and Boolean contexts can determine
  further slots. A declared signature supplies the initial bindings.
* `Inference.fixed`, `Inference.unique` and `Inference.covers` establish
  preservation of known bindings, uniqueness and coverage of every use.
  An earlier bare reference cannot obtain its type from a later cast.
  Unsupported coercion contexts, unknown declarations and incomplete
  control flow can still defer. Inference checks positions 1 through 256.
* Every filled signature is checked against the original query using
  [DefinitionValid](../SQLean/PreparedContract/Spec.lean). A missing
  lower-numbered slot yields `42P18` only after the query checks against
  the sparse environment. No plan is installed in that case.
  `Outcome.prepared_iff` relates a successful prepare to a unique inferred
  environment and a certified installation and deallocation cycle.
* A nonempty signature rules out zero-argument EXECUTE. The phase helpers
  also analyze a separate EXPLAIN of the original text, which has no
  external bindings. The checker derives the missing bindings and arity
  mismatch. The handler contracts give the observed SQLSTATEs and returned
  text or JSON. No physical plan or query result rows are predicted.

## PostgreSQL 16.15 comparison

The [paired replay](../scripts/check_plpgsql_prepared_parameters_cli.py)
checks 413 distinct declaration and argument pairs from 11 existing test
helpers. Both the original and canonical declaration run in rolled-back
transactions. The replay prepares the same query independently, reads
`pg_prepared_statements`, describes the result fields via libpq, observes
the individual SQLSTATEs and checks the helper's return value and session
cleanup. It compares both assurance levels and the typed body report.

| PREPARE | Separate EXPLAIN | EXECUTE | Invocations |
| --- | --- | --- | ---: |
| 00000 | skipped | skipped | 239 |
| 00000 | skipped | 42601 | 52 |
| 00000 | 42P02 | 42601 | 82 |
| 42P18 | skipped | skipped | 40 |

All 413 bodies were deferred with the preceding executable. Each succeeds
under the supplied invocation facts, including the calls that return a
caught error. The commands include existing array and interval type
modifier probes and repeated and partially declared PREPARE parameters.
Twenty-three controls with incomplete facts, unresolved expressions or
altered handlers remain open. The [Lean tests](../Tests/PLpgSQLPreparedParameters.lean)
also check order, slot limits, type preservation and execution refusal.
