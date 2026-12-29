# PL/pgSQL stream results and failure order

Two PL/pgSQL functions in PostgreSQL 16.15's regression suite produce
rows from integer series. Their result types depend on a composite
descriptor. The checker validates the descriptor at the point when
PostgreSQL uses it. The timing matters when an expression changes
sequence state or the query produces no rows.

## A RETURN NEXT expression can advance a sequence before failure

The loop in `rngfunc_mat` evaluates `(i, nextval('rngfunc_rescan_seq2'))`
and then transfers the record to its result. Supply the named result
descriptor and both integer bounds as in the
[sequence contract](plpgsql-row-results.md). The live output fields
must be integer followed by bigint. A failure to match the first
tuple raises `42804`. Even though no rows are returned, the first
sequence value has been consumed. An exhausted sequence can raise
`2200H` before any tuple exists.

For example, this invocation reaches one RETURN NEXT with two bigint
destination fields.

```json
{
  "tables": [],
  "plpgsqlCompositeTypes": [{
    "name": "rngfunc_rescan_t", "schema": "public", "exposeUnqualified": true,
    "columns": [{"name": "i", "type": "bigint"}, {"name": "s", "type": "bigint"}]
  }],
  "routineInvocationArguments": [-2, 2],
  "plpgsqlRowSource": {
    "sequence": "rngfunc_rescan_seq2",
    "params": {
      "type": "smallint", "increment": 2, "min": -4, "max": 10,
      "start": -2, "last": -2, "called": false, "cache": 1, "cycle": false
    }
  }
}
```

The checker reports `42804` and a `sequenceEffect` with `nextval` equal
to `[-2]`, `last` equal to –2 and `called` true. The same effect
survives a native rollback. With an explicit observation vector in
place of `params`, supply only the values actually consumed.

Two additional lookup facts can replace `params`. Supply
`"lookup":"absent"` for a closed search with no relation or
`"lookup":"table"` for a visible readable ordinary heap. A reached
nextval then raises `42P01` or `42809`, respectively. An omitted
sequence observation gives neither fact. NULL bounds raise `22004`
and reversed ranges produce zero rows before either lookup or tuple
conversion.

## RETURN QUERY checks its output before the first projection

The `ret_query2` query calls `fipshash(s.x::text)` on each even
integer in a series starting at –8. It projects the call result,
the integer and the Boolean test `s.x > 0`. For example, with an
upper bound of –6, this source describes two calls.

```json
{
  "plpgsqlRowSource": {
    "function": "fipshash",
    "candidates": [
      {"argumentOid": 1043, "resultOid": 20},
      {"argumentOid": 25, "resultOid": 23}
    ],
    "calls": [["-8", 64], ["-6", 36]]
  }
}
```

Here the exact text argument wins over the varchar candidate.
With live fields integer, integer and Boolean in that order,
the result rows are `[[64,-8,false],[36,-6,false]]`.

A candidate list must cover every visible, potentially matching
function after search-path shadowing. Use ordinary scalar functions
with one fixed argument. Each argument OID can occur at most once.
Exclude type-name conversion syntax, defaults, variadic arguments,
polymorphic signatures, procedures, aggregates and set-returning
functions. Supported OIDs cover Boolean, smallint, integer, bigint,
text, varchar and their arrays. The input can also be bpchar or bytea.
The legacy input with only `function` and `calls` assumes a
text-to-text binding.

If no exact text signature exists, PostgreSQL can accept varchar
or bpchar by implicit cast. Both together give `42725`. With no
compatible signature, including an explicitly empty inventory, the
result is `42883`. After resolution, a mismatch of field count,
type or required type modifier raises `42804`. These failures
apply even if the series is empty. The supplied calls must then be
empty, since no projection was evaluated.

Supply successful observations in the serial order of the stock
generate_series scan, with decimal text keys and values of the
selected result type. NULL results and multidimensional arrays use
the [scan input rules](plpgsql-scan-transfer.md). The calculation
assumes the installed program, standard PostgreSQL operators and
casts, complete external facts, no competing changes and no unrelated
errors. The full evaluator generates up to 4,096 series elements.
[Partial series rules](plpgsql-series-bounds.md) also cover early loop
failures beyond this bound. Unknown type OIDs, inconsistent observations
and duplicate candidates leave the invocation unsupported. Creation
remains a separate judgment.

## Evidence

The [Lean derivations](../SQLean/PLpgSQL/StreamTransfer.lean) relate
each loop step to the resulting rows, SQLSTATE and sequence state in
both directions. The `first_effect` theorem identifies the one successful
step before a descriptor error. The projection theorems characterize
absence and ambiguity, the selected output descriptor, required call
keys, result types and row count. The [Lean examples](../Tests/PLpgSQLStreamTransfer.lean)
cover empty input, exhausted sequences, reordered fields and conflicting
observations.

The [PostgreSQL 16.15 comparison](../scripts/check_plpgsql_stream_transfer_cli.py)
uses two pinned declarations and their canonical renderings. It creates
result types with an initial dropped field, checks live field order,
inspects sequence state after errors and counts calls to a volatile
mapper independently of its transactional call log.

| Program | Previously deferred supplied invocations | Accepted | Rejected |
| --- | ---: | ---: | ---: |
| RETURN NEXT with nextval | 300 | 60 | 240 |
| RETURN QUERY over generate_series | 456 | 144 | 312 |
| Total | 756 | 204 | 552 |

Both assurance modes and the typed CLI agree with the native rows,
errors and observed sequence state. Eleven malformed or inconsistent
mapper inputs stay unsupported. These results concern invocations with
supplied descriptors. The initial database still lacks both named row
types.
