# PL/pgSQL registration with explicit schema and type assumptions

Consider a function that writes an execution count into a parameter.

```sql
CREATE FUNCTION target_count(v metric) RETURNS void LANGUAGE plpgsql AS
'BEGIN GET DIAGNOSTICS v = ROW_COUNT; RETURN; END';
```

A fresh application catalog lacks `metric` and PostgreSQL reports
`42704`. An unconstrained integer domain named `public.metric` makes
this a scalar assignment and the function registers. A composite type
with one integer field makes the same target a record. The validator
then reports `42601`.

## Reading the judgment

With `{"tables":[]}` and optionally an empty `rawModeVariables` list,
the [signature checker](../SQLean/PLpgSQL/SignatureActions.lean) runs
after the [stock registration check](plpgsql-creation-actions.md).
Only a concrete refusal there can enter this check. The result is
conditional on the reported catalog projection.

* `plpgsqlSignatureAction.stockDiagnostic` gives the original refusal
  under the stock ordinary-role application profile.
* `schema`, `searchPath` and `types` describe the target and the
  declarations required by this check. A named type may be an
  unconstrained integer or integer-array domain or a composite with
  listed integer fields. The projection chooses one possible layout.
  It does not recover the original database's type definitions.
* `registration` gives the projected `pg_proc` row on successful
  insertion. Built-in types use their OIDs. Application types use
  schema and name because the server assigns their OIDs. A refusal
  leaves this field null and supplies the SQLSTATE through `diagnostic`.
* `externalConditions` requires a fresh target signature, an ordinary
  role with CREATE on the target schema, trusted PL/pgSQL, stock
  settings and `check_function_bodies` enabled. OR REPLACE covers only
  the fresh insertion branch. No application tables are added.

Additional catalog or session facts bypass this compact projection.
For example, keeping the ordinary-role stock application inventory
explicit preserves the missing-type error.

## Lean evidence

The compiler reuses the exact parsed definition and extracted AS
literal. Signature, result and local declaration types can introduce
nominal entries. Delayed SQL expressions cannot. Field and subscript
writes guide the choice of layout. The validator uses the type bindings
and scalar or record storage class. Field types and domain base types
specify concrete catalog assumptions for replay. Field access during
execution remains a separate obligation.

`Resolved` witnesses a legal catalog, schema permission, ordinary role,
enabled validator and successful lookup of each nominal and array type.
`Installation.signature` ties the row to the destination, argument and
result OIDs and set flag. `Installation.compiled` proves compilation
of the stored definition and `Installation.changed` proves that a
successful completion differs from the previously refused state.
`Refusal.excludes` rules out installation under the checked projection.

## PostgreSQL 16.15 replay

The [differential check](../scripts/check_plpgsql_signature_actions_cli.py)
pins the source and rendered SQL and their trees before submitting
either spelling to a private ordinary-role session. It compares both
assurance levels, checks native catalog identities or SQLSTATEs inside
rollback-only transactions and restores the earlier report digest with
every independent body judgment intact. Only the local example above
is invoked.

| Registration result | Distinct declarations |
| --- | ---: |
| Installed | 46 |
| Validator syntax error 42601 | 11 |
| Missing relation 42P01 | 6 |
| Invalid function definition 42P13 | 3 |
| Datatype mismatch 42804 | 2 |
| Insufficient privilege 42501 | 1 |

Five cases supply a destination schema and 44 supply nominal layouts.
The remaining 20 repeat the refusal without adding schema or type
entries. Together with 425 earlier stock insertions, this covers 494
distinct PL/pgSQL declarations under the displayed assumptions.

The 46 new insertions have two valid, one invalid and 43 unsupported
independent body reports. The 23 refusals have one valid, 17 invalid
and five unsupported body reports. Those judgments retain their own
assumptions. Registration does not establish successful invocation.

```sh
python3 scripts/check_plpgsql_signature_actions_cli.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" \
  --report-json .lake/plpgsql-signature-actions.json
```

Use `--baseline` with the earlier executable to verify the 69 original
deferrals against the same native observations.
