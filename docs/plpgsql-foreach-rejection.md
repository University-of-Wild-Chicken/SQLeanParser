# PL/pgSQL FOREACH failures before iteration

PostgreSQL 16.15 accepts this declaration. Every call that enters the
loop with a resolved PostgreSQL array fails before it can emit a notice.

```sql
CREATE FUNCTION inspect_array(anyarray) RETURNS void LANGUAGE plpgsql AS $$
DECLARE x integer;
BEGIN
  FOREACH x SLICE 1 IN ARRAY $1 LOOP
    RAISE NOTICE '%', x;
  END LOOP;
END;
$$;
```

| Argument | First failure | SQLSTATE |
| --- | --- | --- |
| `NULL::integer[]` | The array expression is NULL | `22004` |
| `ARRAY[]::integer[]` | The slice exceeds the rank of an empty array | `2202E` |
| `ARRAY[NULL::text]` | A positive slice requires an array target | `42804` |

With only `{"tables":[]}`, or with one array type in
`routineInvocationTypes`, the argument value remains unknown. The
`plpgsql-body` result is `invalid` at the contract tier and `rejected`
at the checked tier. Its diagnostic is `plpgsql_foreach_rejection`.
The `foreachRejection.possibleSqlstates` list reports all possible first
errors. Registration stays a separate judgment. A supported
[concrete array](routine-body-contract.md#plpgsql-foreach-with-evaluated-arrays)
still yields the exact SQLSTATE under `foreachInvocation`.

## Rule and proof

The order comes from
[`exec_stmt_foreach_a`](../fixtures/plpgsql_grammar/compiler/pl_exec.c).
The stock handler checks a NULL value, then the slice against the array
rank, then the loop target. PostgreSQL arrays have at most six dimensions.
A slice above six therefore gives `22004` or `2202E`, including on an
array target. Slice zero on an array target gives `22004` or `42804`.
Even an empty array reaches the target check at slice zero.

The [Lean checker](../SQLean/PLpgSQL/ForeachEntry.lean) requires a
`void` function with one unnamed `anyarray` input and no routine
properties. It recognizes a direct loop over `$1` with an integer,
integer array, record or pair of integers as target. The declarations
have no initializers. The loop is unguarded, and its body is a recognized
NOTICE or a NULL statement. Handlers and earlier statements are excluded.
The claim assumes a successfully installed function, a resolved array
argument, stock unshadowed types and sufficient resources.

* `Plan.rejects_iff` proves that no permitted rank passes both checks.
* `Rejection.exact` proves that every modeled input fails with the
  first applicable SQLSTATE and an empty notice trace.
* `Rejection.possibleErrors_exact` supplies a legal array input or SQL
  NULL for each advertised code for every modeled element type. It also
  excludes all other codes in the model.

The possible SQLSTATEs describe entries into the loop after argument
specialization. For example, an anonymous `record[]` argument can fail
with `0A000` during specialization before the loop is reached.

## Native replay

The [comparison](../scripts/check_plpgsql_foreach_rejection_cli.py) pins
the upstream declaration at `plpgsql.sql` line 3979, eight additional
rejections and six controls. Both SQL forms are registered and called on
12 arguments each. The 216 calls to rejecting definitions produce the
predicted SQLSTATE in every case. The 144 control calls include at least
one success per definition. Controls include a handler, an early return,
a STRICT function and matching target shapes. Inputs cover NULL, every
rank from zero through six, nondefault lower bounds, NULL elements,
and text, integer and composite arrays.

The preceding parser left the upstream empty-snapshot body unresolved.
It also accepted an integer-array target at slice 7 and slice 2147483647
with only an integer-array type supplied. The rank proof rules out both
acceptances. The initial-catalog replay still checks the original matrix
call separately and retains its exact `42804` result.
