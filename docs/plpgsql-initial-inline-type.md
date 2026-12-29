# Missing local types in PL/pgSQL DO blocks

The PL/pgSQL inline handler resolves a local variable's type before it can
evaluate the initializer. In a fresh PostgreSQL 16.15 database, this example
fails with `42704` for `absent_type`. Neither the second type lookup nor the
division by zero is reached.

```sql
DO $$
DECLARE
  x absent_type := 1/0;
  y another_type;
BEGIN
  NULL;
END $$;
```

## What the certificate proves

The [Lean certificate](../SQLean/PLpgSQL/InitialInlineType.lean) identifies
the first local in both the outer typed block and the parsed, decoded DO
string. It requires a plain scalar declaration with an unqualified named
type, no modifiers, and an optional initializer. It checks access to the
inline handler and the closed type inventory for the initial search path
of `pg_catalog` followed by `public`.

* `Refusal.noBinding` rules out each possible binding in that inventory.
  `Refusal.lookup` derives `42704` for ordinary lookup. The certificate
  checks the same failure with the compiler's additional pseudo-type OIDs.
* `Refusal.noCompilation` excludes any successful
  [CompiledBlock](../SQLean/PostgresScript/PLDefinition.lean) derivation.
  Such a derivation would need to bind the same declarations from the
  same stored body. The certificate checks that this binding fails.

For an implicit initial catalog the CLI reports `initialInlineType` on
the command. It includes the variable, type, declaration position,
initializer presence, search path, SQLSTATE and `entry: unreachable`.
The typed script also gives the compiler verdict in `inlineCompilation`.
The separate `bodyAssurance` stays unsupported under the missing type.
An explicit catalog never inherits this stock absence certificate.

## PostgreSQL comparison

The [replay](../scripts/check_plpgsql_initial_inline_type_cli.py) checks the
visible `pg_type` names, the exact diagnostic from PostgreSQL's
`typenameType`, the typed AST and both assurance levels for each original
and rendered command. The seven source statements already had the correct
compiler verdict. The new evidence identifies and proves the failed lookup.

| Source statement | First local type | Initial compilation | Separate run with supplied type |
| --- | --- | --- | --- |
| hstore.sql 292 | `hstore` | 42704 | Success, key `a` stores `b` |
| plpgsql.sql 538, 539 | `test_01` | 42704 | 42804 on the second and first writes respectively |
| plpgsql.sql 862, 863 | `plpgsql_domain` | 42704 | Success, then 23514 in the other block |
| plpgsql.sql 866, 867 | `plpgsql_arr_domain` | 42704 | Success, then 23514 in the other block |

The last column uses separate rolled-back transactions with hstore 1.8,
a two-column composite with strict multi-assignment, or the corresponding
positive-value domain. Each supplied type is checked against the existing
[inline type projection](../SQLean/PLpgSQL/InlineTypes.lean). A partial
explicit context remains unresolved. Nine additional controls cover lookup
order, quoted names, qualified or present types, row types and errors after
successful compilation.

Run the replay with PostgreSQL 16.15 binaries including hstore and Python
with psycopg installed.

```sh
python3 scripts/check_plpgsql_initial_inline_type_cli.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" --report-json /tmp/inline-type.json
```

Use `--baseline` with the preceding binary to require the same outcomes
without the new certificate.
