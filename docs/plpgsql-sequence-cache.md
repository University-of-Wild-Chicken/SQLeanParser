# PL/pgSQL nextval with a backend cache

A sequence with `CACHE 3` can return −4 while its physical
`last_value` already reads 0. Two calls in the same backend can still
return −2 and 0. The [cache checker](../SQLean/PLpgSQL/SequenceCache.lean)
models both pieces of state for the integer loop in
[the original rngfunc_mat](../fixtures/statement_families/sources/postgres/src/test/regress/sql/rangefuncs.sql#L237).
It extends the [RETURN NEXT rules](plpgsql-stream-transfer.md) for
installed, non-strict functions returning a set of named rows.

## Supplying the unconsumed values

The following example starts just after the backend has returned −4.

```json
{
  "tables": [],
  "plpgsqlCompositeTypes": [{
    "name": "rngfunc_rescan_t", "schema": "public", "exposeUnqualified": true,
    "columns": [
      {"name": "c0", "type": "integer"},
      {"name": "c1", "type": "bigint"}
    ]
  }],
  "routineInvocationArguments": [-2, 6],
  "plpgsqlRowSource": {
    "sequence": "rngfunc_rescan_seq2",
    "params": {
      "type": "smallint", "increment": 2, "min": -5, "max": 6,
      "start": -4, "last": 0, "called": true, "cache": 3, "cycle": false
    },
    "backendCache": [-2, 0]
  }
}
```

The loop uses the two reserved values, then reserves 2, 4 and 6.
The sixth attempt reaches the limit. The body reports SQLSTATE
`2200H` and discards its rows. The following `rowInvocation.sequenceEffect`
survives that failure.

```json
{"nextval": [-2, 0, 2, 4, 6], "last": 6, "called": true, "backendCache": []}
```

Changing `c1` to `integer` makes the receiver reject the first tuple
with `42804`. The expression has already returned −2. The physical last
value stays 0 and the remaining backend cache is `[0]`. A NULL loop bound
gives `22004` before any sequence access. An empty range produces zero
rows even if the receiver would reject a tuple.

## Scope and evidence

* Supply both int4 bounds, the live result descriptor, the exact sequence
  name and parameters, and the complete ordered suffix in `backendCache`.
  Supply `[]` for an empty cache. Omitting the field leaves the reservation
  unknown for cache sizes above one. The checker accepts cache sizes
  2 through 256 and spans of up to 4,096 iterations.
* The backend holds the latest reservation whenever its cache is nonempty.
  It may consume pending values without changing physical state. A refill
  takes the first value under the sequence's cycle policy, then reserves
  up to `cache - 1` further values without wrapping. Only a limit can
  shorten that block. Pending values must replay from a legal predecessor
  through the supplied physical last value.
* The invocation assumes an installed declaration, stock PL/pgSQL
  behavior and operators, the supplied fields in live order, and a
  visible sequence with permission for stock `nextval`. Competing sequence
  changes, stale blocks held across other backends' reservations, hooks,
  unrelated errors, recovery and WAL state are outside this model.
  The fresh-catalog creation judgment remains separate and unresolved.
* `next_iff` and `loop_iff` prove agreement with step rules in both
  directions. `Certificate.unique` fixes the complete result for the
  supplied evidence. `Certificate.preserves` and `Valid.replay` show the
  final state passes reservation validation again, including after an
  error. `drain` proves that consuming a reserved prefix leaves physical
  state unchanged. `cache_one` proves agreement with the existing
  single-value sequence semantics at cache size one.

## PostgreSQL 16.15 comparison

[The regression check](../scripts/check_plpgsql_sequence_cache_cli.py)
uses one unmodified upstream declaration with nine sequence settings,
two cycle policies, two initial backend states, two descriptors and six
argument pairs. Each descriptor has a dropped leading attribute. A
separate `nextval` replay checks sequence effects. The test also consumes
the predicted backend suffix after the real call and verifies physical
state, including after statement errors.

| Body result | Distinct invocations |
| --- | ---: |
| Success | 159 |
| NULL loop bound (`22004`) | 144 |
| Sequence limit (`2200H`) | 24 |
| Receiver mismatch (`42804`) | 105 |
| Total | 432 |

The prior binary deferred all 432. The gate checks each source and
canonical rendering at both assurance levels. Twenty additional
incomplete, inconsistent or out-of-scope inputs must remain deferred.
These counts measure conditional invocations of one declaration.
They leave the count of open declarations without invocation facts unchanged.

