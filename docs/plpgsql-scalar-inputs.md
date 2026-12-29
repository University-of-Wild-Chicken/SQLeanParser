# PL/pgSQL calls with named scalar arguments

The [scalar checker](../SQLean/PLpgSQL/ScalarCalls.lean) recognizes an identity, an enum label concatenation, a pairwise integer comparison or a Boolean negation of a resolved call. Without the necessary binding, `{"tables":[]}` retains the `routine_signature` diagnostic and a `scalar-input` contract. This contract names the type and operation, with the null branch and optional COALESCE replacement for a comparison.

For the default catalog, see [signature entry with a supplied domain](plpgsql-signature-entry.md).
It checks the original registration failure and the installation needed
to give both arguments the same integer representation.

The following [upstream comparison](../scripts/check_plpgsql_scalar_calls_cli.py) returns true for a null on the left and zero on the right. It returns false for two nulls because the first branch runs before COALESCE.

```sql
CREATE FUNCTION myinteq(myint, myint) RETURNS bool AS $$
BEGIN
  IF $1 IS NULL AND $2 IS NULL THEN RETURN false;
  ELSE RETURN coalesce($1::int, 0) = coalesce($2::int, 0);
  END IF;
END;
$$ LANGUAGE plpgsql IMMUTABLE;
```

```json
{
  "tables": [],
  "routineInvocationArguments": [null, 0],
  "plpgsqlScalarInput": {"type":"myint","representation":"binary-int4"}
}
```

The `binary-int4` projection assumes the named type has the int4 representation and binary casts. It checks the signed integer bounds and preserves nulls. The negating wrapper can accept `function`, its evaluated `arguments` in order, and a successful Boolean or null `result` in that projection. This is an observation about the helper, whose name alone cannot establish its behavior. The enum projection uses `representation` equal to `enum` and a duplicate-free `labels` list with at most 4,096 entries. Non-null inputs must occur in that list.

A successful invocation reports `scalarInvocation.value`. The result assumes an installed routine with the stated types and ordinary PostgreSQL operations. Creation is checked separately. The native replay checks six original and canonical definitions, with 458 calls and 70 incomplete or inconsistent bindings. The same negating wrapper runs against three versions of its helper.

## Deriving a helper result

For the wrapper in `expressions.sql` at line 165, supply the installed
helper's definition in place of the observation. For example, the following
wrapper calls the comparison above.

```sql
CREATE FUNCTION myintne(myint, myint) RETURNS bool AS $$
BEGIN
  RETURN NOT myinteq($1, $2);
END;
$$ LANGUAGE plpgsql IMMUTABLE;
```

```json
{
  "tables": [],
  "routineInvocationArguments": [null, 0],
  "plpgsqlScalarInput": {
    "type": "myint",
    "representation": "binary-int4",
    "definition": "CREATE FUNCTION myinteq(myint, myint) RETURNS bool AS $$ BEGIN IF $1 IS NULL AND $2 IS NULL THEN RETURN false; ELSE RETURN coalesce($1::int, 0) = coalesce($2::int, 0); END IF; END; $$ LANGUAGE plpgsql IMMUTABLE;"
  }
}
```

The [helper checker](../SQLean/PLpgSQL/ScalarHelper.lean) parses the
definition and checks the call name, argument types and order, Boolean result,
function properties and comparison body. Both functions must be installed
in public, with the unqualified call resolving to this helper. The helper
must be immutable. It may be strict. A COALESCE replacement must be the
same nonnegative int4 literal on both sides.

For these arguments, `scalarInvocation.helper.value` is true and
`scalarInvocation.value` is false. With two NULLs, the explicit IF branch
returns false and the wrapper returns true. Declaring this helper STRICT
makes both calls return NULL in either example. A definition accompanied
by an observed result stays unresolved.

`invoke_iff` and `evaluate_iff` relate the evaluator to the strict dispatch,
comparison and SQL NOT rules. `Call.unique` establishes that the same
binding determines both results. [Lean examples](../Tests/PLpgSQLScalarHelper.lean)
exercise default substitution, skipped calls and NULL propagation.

The [native comparison](../scripts/check_plpgsql_scalar_helper_cli.py) checks
both functions in source and canonical form against PostgreSQL 16.15. It
compares both results at each of 36 argument pairs per helper. The previous
parser deferred all 180 invocations with these inputs. Another 28 incomplete
or inconsistent bindings stay unresolved. Creation remains a separate check.

| Helper in `expressions.sql` or variant | Wrapper true | Wrapper false | Wrapper NULL |
| --- | ---: | ---: | ---: |
| Line 155 | 20 | 6 | 10 |
| Line 228 | 21 | 5 | 10 |
| Line 265 | 29 | 7 | 0 |
| Renamed functions with replacement 1 | 29 | 7 | 0 |
| Same variant with STRICT helper | 20 | 5 | 11 |
