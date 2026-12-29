# Standalone PL/pgSQL row calls

The compact schema `{"tables":[]}` can now answer a conditional question for a
routine with a missing named result. What would the first `SELECT * FROM
public.<routine>(...)` produce if the result were a standalone composite?

A fresh database still rejects the 18 reviewed declarations with SQLSTATE
`42704`. Compact CREATE uses its own nominal types, including domains. Two
of those checks still fail with `42P01` because a domain cannot provide
`%ROWTYPE`. The separate invocation assumes successful installation with
the exact composite shown in `bodyContext.facts.environment`. No successful
registration is inferred from that assumption. The symbolic invocation
obligations remain in `staticContract`.

The [default composite checks](plpgsql-composite-return.md) also verify
that the unchanged declaration registers and compiles in a separate
installation of the specified composite. In that report the call facts
are in `compositeReturn` and the original caller is in `invocationAssurance`.

## Scope of the conditional result

`SQLean.PLpgSQL.RowInvocation.check?` reconstructs the typed row plan,
checks agreement with the open obligation and constructs an entry context
via `RowEntry.Header.instantiate`. Its descriptor comes from the operation,
with names drawn from the projection or key when needed. The scenario has
no application tables. A helper or sequence is considered missing only
when the stock inventory and the additions in this scenario permit that
conclusion. Explicitly supplied schemas, argument values and row sources
keep their existing checks.

| Operation | Exact ordered fields | int4 arguments | Reviewed results |
| --- | --- | --- | --- |
| Construct a row | x integer, y varchar | none | Five successful calls and one `42804` |
| Return an integer | x integer, y varchar | none | Two `42804` |
| Scan the result name | x integer | none | Four `42809` |
| Read two potentially ambiguous columns | projected names, both bigint | none | Three `42809` |
| SELECT INTO | named key integer | 0 | One `42809` |
| Map over generate_series | t text, i integer, b boolean | 0 | One `42883` for an absent helper |
| Loop with nextval | x integer, y bigint | 1, 1 | One `42P01` for an absent sequence |

A standalone composite has a `pg_class` entry of kind `c`. Attempting to
scan it fails before ambiguity resolution, query execution or tuple
transfer. `Invokes.wrongKind` requires that the body reads the same name
that supplied the result descriptor. Other programs carry a
`RowCalls.Call` witness. The `unique` theorem shows that these judgments
cannot disagree on the outcome for one plan and context.

The counts describe **18 source pairs under one stated context each**.
They do not quantify over every possible descriptor or input. For example,
a table with the same layout makes the scan possible and exposes a variable
conflict in one query. Changing varchar to text can invalidate a positional
row return.

## Replay

After building the CLI, run

```sh
python3 -B scripts/check_plpgsql_row_invocation_cli.py --local-bin "$PG_BIN"
```

The gate checks both source and canonical SQL against an isolated PostgreSQL
16.15 cluster. It checks the fresh CREATE failures separately, then installs
the composite and routine and compares SQLSTATE and all returned cells.
Eleven alternate contexts change the outcome, and two additional renamed
functions check that names and payloads follow the parsed program. The
optional `--baseline` compares the recovered symbolic body and independent
CREATE answer with a prior executable. The optional `--report-json` records
both native observations and the hashes of each statement and binary.
