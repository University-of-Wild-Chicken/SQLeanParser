# PostgreSQL 16 argument names, defaults and declared results

Consider a visible declaration of
`dfunc(a anyelement, b anyelement DEFAULT NULL, flag bool DEFAULT true)`
returning `anyelement`.

```sql
SELECT dfunc(b => 'dog'::text, a => 'cat');
SELECT dfunc(4, flag := false);
SELECT dfunc(a => NULL);
SELECT dfunc(1, a => 2);
```

The first call binds arguments to positions `[1,0]` in written order.
The typed second parameter determines that the other literal must be
`text`. Position 2 takes its declared default. The second call binds
`[0,2]`, skips position 1 and returns an integer. The third call has no
concrete type witness (`42804`). The last one supplies position 0 twice,
so the signature cannot match (`42883`).

## Scope

`sqlean-pg16-call-bindings-v0.1` handles remaining `function_signature`
and `named_function_signature` obligations on SELECT statements with
`{"tables":[]}` and an optional empty `rawModeVariables`. The original
application obligation is retained in `application`. Each decision assumes
the displayed declarations, PostgreSQL 16.15 operators, casts, collation
availability and an unchanged search path with `pg_catalog` before `public`.
A missing regclass result assumes a negative lookup for the indicated
relation, including the temporary schema.

The regression sources replace `dfunc` several times. The profile uses
the scalar declaration for ordinary calls and a separate set of three
record declarations for `(dfunc(...)).*`. The latter uses the OUT fields
to construct the result columns. The catalog also includes regression
aggregates, test-module functions, schema-qualified functions, page
inspection routines, cube and earth-distance calculations, hstore,
composite fields and named domains. These are conditional analysis results.
Default and function execution, procedure effects, domain checks on values,
permissions and the state of upstream test tables remain outside this check.

## Evidence

[CallBindings.lean](../SQLean/SelectContract/CallBindings.lean) separates
argument order from coercion. The proof for each chosen declaration checks
that every argument has an accepted target type. The slot map is injective,
in range and aligned with the written argument names. Every omitted position
lies in the defaultable suffix. A successful site requires a unique eligible
choice under the profile. The analysis theorem relates its descriptor to any
resolver agreeing on those sites. Ties, unmodeled casts and unknown input
forms remain unsupported unless a specific failure rule applies.

[The replay](../scripts/check_call_bindings_cli.py) covers **151** previously
unsupported statements from the pinned 37,807-statement population. Of these,
23 have named or mixed arguments and 128 are positional. Both spellings
produce 140 valid results and 11 invalid results per spelling.

| SQLSTATE | Count | Analysis failure |
| --- | ---: | --- |
| 42P01 | 7 | Missing relation during regclass input |
| 42883 | 2 | No visible function or implicit conversion |
| 42809 | 1 | Procedure in an expression |
| 42804 | 1 | Missing polymorphic witness |

The 140 successes contain 164 function and 21 aggregate binding sites.
The gate compares the signature inventory with `pg_proc` and checks both
the original and canonical queries using Parse and Describe on an isolated
16.15 cluster. It uses unread view metadata for domain identity, output
collations and the actual named argument positions in 26 successful
`dfunc` calls. Inert declarations replace upstream function bodies.
No tested SELECT is executed. Fourteen additional accepted or rejected
examples, six unsupported boundaries and richer schema controls are
separate from the 151 corpus pairs.

```sh
python3 scripts/check_call_bindings_cli.py --local-bin "$PG_BIN" --binary .lake/build/bin/sqlean
```

Use `--baseline` with the earlier binary and `--report-json PATH` to
compare the two reports. The gate pins earlier application reports,
typed trees, native descriptors, decisions and canonical spellings.
