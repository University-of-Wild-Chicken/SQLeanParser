# Conditional creation of PL/pgSQL routines

A PL/pgSQL routine can compile even when its SQL will fail at first use.

```sql
CREATE OR REPLACE FUNCTION public.probe_insert() RETURNS int
LANGUAGE plpgsql AS $b$
BEGIN
  PERFORM 1 FROM absent_rowset;
  RETURN 7;
END
$b$;
```

With `{"tables":[]}`, the typed script derives a conditional insertion in
`staticContract`. It keeps the separate failure to resolve the table in
`bodyAssurance`. Direct `--assurance contract` and `--assurance checked`
put the body first and nest the registration decision in `creationAssurance`.
Their exit codes still follow the body.

## What is certified

The [Lean checker](../SQLean/PLpgSQL/CreationActions.lean) checks both
the routine header and the exact AS literal with the PL/pgSQL validator
enabled. A plan includes a successful derivation from the
[stored block compiler](../SQLean/PostgresScript/PLDefinition.lean).
It reports `conditional-installation`, with an `insertRoutine` effect.
For this example the `registration` fields are as follows.

```json
{"schema":"public","name":"probe_insert","args":[],"result":23,"set":false,"kind":"f"}
```

The input OIDs and result OID identify the signature. The new owner is
the current role. The action refers to the definition's AS literal and
does not copy the body into the report. A `replaceRequested` flag preserves
the written OR REPLACE option. The action only covers its fresh insertion
branch. A matching registry may contain other public routines.

The proof constructs one admissible registration in a stock application
environment. A completion supplies the following facts.

* `tableNamespace` describes `public` and optionally a fresh `pg_temp`.
  The application search path is `public` with implicit `pg_catalog`.
  No application relation or type is present. The effective CREATE grants
  must match `effect.createSchemas` in order after filtering to the
  projected schemas. The `pg_temp` grant represents TEMP permission.
* `routineRegistry` completely describes the public routines. No overload
  may have the requested name. The current user is an ordinary role with
  stock type grants, trusted PL/pgSQL usage and `check_function_bodies`
  enabled. The validator, settings and system objects match the pinned
  PostgreSQL 16.15 projection. No hooks or concurrent DDL intervene.

`Binding.vacant` proves name absence. `Binding.exact` proves that every
matching completion admits precisely the planned catalog row.
`Binding.validated` proves authority on its destination and compilation
of its stored definition. Supplying the full [application schema and
registry](plpgsql-fresh-registration.md) checks the actual binding and
can return a missing-privilege error. An incomplete catalog, a name
collision or a different environment can require more evidence. No
successful invocation is implied.

## PostgreSQL 16.15 replay

The [native check](../scripts/check_plpgsql_creation_actions_cli.py)
compares the source and canonical spellings of 494 distinct declarations
with the same ordinary-role registration checker and a disposable native
cluster. It inspects `pg_proc` in rolled-back transactions. No upstream
routine is invoked.

| Compact creation result | Distinct declarations |
| --- | ---: |
| Public function insertion | 419 |
| Public procedure insertion | 5 |
| Temporary function insertion | 1 |
| Rechecked with [signature layouts](plpgsql-signature-actions.md) | 69 |

Among the 425 conditional insertions, the independent compact body
judgments are 179 valid, 115 invalid and 131 deferred. All 494 body
reports retain their previous results. Replaying with an extra empty
`rawModeVariables` list preserves that input's own body reports and
leaves the insertion decisions unchanged.

The remaining 69 declarations fail in this ordinary-role application
environment. Their errors include missing types, missing relations,
missing schemas, compiler refusals and a privilege error. For example,
a LEAKPROOF function may require a superuser. Disabling body validation
can also admit an otherwise rejected definition. The second check
makes the catalog dependencies and enabled validator explicit. It
admits 46 insertions and reports 23 refusals under those conditions.

```sh
python3 scripts/check_plpgsql_creation_actions_cli.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" \
  --report-json .lake/plpgsql-creation-actions.json
```

For comparison, use `--baseline` with the previous executable to check
the 494 original deferrals.
