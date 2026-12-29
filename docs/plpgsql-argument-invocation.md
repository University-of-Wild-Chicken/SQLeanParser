# Named PL/pgSQL arguments and results

For a fresh database, see [installing a missing type](plpgsql-argument-entry.md).
The default `argumentEntry` judgment also checks registration and
compilation of the same declaration in the displayed second catalog.

For a compact `{"tables":[]}` schema, [ArgumentInvocation](../SQLean/PLpgSQL/ArgumentInvocation.lean)
can decide first use under the type and input conditions it displays. The
operation comes from the parsed routine. The checker recomputes its entire
open contract and requires a match. It never looks up a source path, routine
name or test index to choose an answer.

Read `bodyContext.facts` together with `externalConditions`. A successful
result means every invocation satisfying these premises succeeds. The
original `staticContract` describes what remains unknown without them.
The invocation assumes an installed function. The independent
`creationAssurance` can use a different catalog. For example, a declaration
can compile with a domain over integer but its delayed array operations
can require a domain over integer arrays. The two profiles cannot be
combined into a claim about a single installation.

## Invocation premises

| Body operation | Required types and arguments |
| --- | --- |
| Domain cast, local assignment, array construction, overwrite or equality | Public, nullable, single-layer domain over the reported stock base, no modifiers, default or constraints. Arrays are empty or one-dimensional with lower bound one. |
| Two decrements by nonnegative integer constants | Same unconstrained integer domain. The argument is NULL or at least `minimumNonNull`, the int4 minimum plus both constants. |
| Scalar identity | The ordinary base type of the input and result is the same. |
| Integer equality | Both operands have the stated scalar type with binary casts to int4. The certificate includes the exact possible Boolean and NULL outputs. |
| Append a suffix | Stock text output for the named enum. All labels and NULL are allowed. |
| Negate a helper result | The named helper must resolve uniquely for the two scalar arguments and return successfully. All three possible Boolean results, including NULL, are covered. |
| Row predicate or integer finalizer | Each listed field has type int4. Physical order is irrelevant. Notices and any row serialization succeed. |
| Divide two fields | When both fields are present the divisor is nonzero and the quotient fits int4. |
| Update an aggregate state | If the row fails the SQL `IS NULL` test and the input increment is present, each addition produces NULL or an int4 value. |

The checker uses the existing domain and scalar planning proofs. The
`subtract` theorem bounds both intermediate subtractions. The
`Admitted.total` theorem constructs a successful composite execution
from field lookups and the arithmetic conditions. Composite division
propagates a NULL numerator even when the denominator is zero.

## Reproduction

Run [the invocation check](../scripts/check_plpgsql_argument_invocation_cli.py)
with the built CLI and PostgreSQL 16.15 binaries.

```sh
python3 -B scripts/check_plpgsql_argument_invocation_cli.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" \
  --report-json .lake/plpgsql-argument-invocation.json
```

The test pins 9 domain, 6 scalar and 4 composite upstream definitions plus
three variants with changed names, fields, constants or suffixes. It checks
both source and canonical SQL with the typed script and both assurance
levels. A temporary server registers each definition under the invocation
profile before use. Across the 44 spellings, 632 calls satisfy the stated
premises. The 44 controls outside those premises exercise integer overflow,
division by zero, and stricter domain checks. Those calls also go through
the CLI with explicit descriptors and arguments to verify the exact
SQLSTATE. `--baseline` expects the compact bodies to remain unsupported
on the previous binary and runs the same native controls.
