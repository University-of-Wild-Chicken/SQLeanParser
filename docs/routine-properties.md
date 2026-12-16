# ALTER FUNCTION, PROCEDURE and ROUTINE properties

The typed PostgreSQL parser and the `sqlean-pg16-routine-properties-v0.1` contract cover routine volatility, strictness, SECURITY DEFINER/INVOKER, LEAKPROOF, parallel safety, COST, ROWS, planner SUPPORT, and routine SET and RESET clauses. The checker binds the routine to a catalog OID, checks ownership and kind, and returns its successor `pg_proc` attributes. PostgreSQL rejects repeated singleton options. Multiple SET and RESET clauses act in source order. Procedures accept security and configuration options. [Specification](../SQLean/RoutinePropertyContract/Spec.lean) · [PostgreSQL implementation](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/commands/functioncmds.c)

Use `--schema` with `tables`, the `alterObjectState` inventory used for object namespace moves, and `routinePropertyState`. The latter supplies existing routine attributes by OID, the effective values of supported settings, and planner support functions taking one internal argument. With an input-only signature, parameter names are optional and do not change the selected OID. Successful reports return `outputRoutinePropertyState` with zero statement columns. [Complete input fixture](../scripts/check_routine_properties_cli.py) · [Object identity rules](alter-object-schema-dependencies.md)

The checker enforces superuser authority for enabling LEAKPROOF and selecting a planner support function. A support function must return internal. Its OID becomes the routine's support field. A user-defined support function receives a normal dependency edge. PostgreSQL omits the edge for a pinned support function. The native test exercises installing an ordinary support function, replacing it with a pinned one, and replacing it again.

## Routine lookup

For an explicit input signature, PostgreSQL first picks the visible routine
with that signature. A mismatched routine kind gives SQLSTATE `42809`.
Without the argument list, each visible signature hides equal signatures in
later schemas before filtering by routine kind. Zero matches give `42883`
and multiple matches give `42725`. A missing explicit schema gives `3F000`.
The inventory must include all relevant signatures across the supplied
effective search path. The profile covers functions and procedures with
the input types in the object identity rules.

## Planner estimates

COST and ROWS use PostgreSQL's stored single-precision values. ROWS applies
to set-returning functions. The contract converts decimal literals to
binary64, then rounds to binary32 using nearest-even at each step. It
computes both steps with integers. This follows the PostgreSQL 16.15
[numeric option reader](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/commands/define.c#L73-L95)
and [ALTER FUNCTION checks](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/commands/functioncmds.c#L1316-L1404).
The modeled platform uses IEEE binary64 and binary32 with gradual underflow.

For example, `COST 2.25` is exact. `ROWS 16777217` rounds to 16777216,
while `ROWS 16777219` rounds to 16777220. PostgreSQL checks positivity
after conversion. A tiny positive value that rounds to zero gives SQLSTATE
`22023`. Positive overflow is represented as the JSON string `"Infinity"`.

The `cost` and `rows` fields retain their JSON number shape for finite
estimates. The output writes the exact stored number. To extract these
fields from PostgreSQL, use `procost::float8` and `prorows::float8` in
the JSON projection with the default `extra_float_digits`. A decimal
representation of that promoted value can be read back into the checker.
The previous integer-only input remains supported. Token spelling is
limited to 256 bytes after removing the sign, with decimal exponent
magnitude at most 512. Larger spellings require a separate conversion rule.

The PostgreSQL 16.15 [integer scanner](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/parser/scan.l#L1287-L1299)
handles separators for integer tokens through 2147483647. Floating option
tokens use [floatVal](https://github.com/postgres/postgres/blob/REL_16_15/src/include/nodes/value.h#L74)
and stop at the first separator on the modeled platform. For example,
`COST 1_000` stores 1000 and `COST 1_000.25` stores 1.

## Per-routine configuration

The checker preserves the order and spelling of stored `proconfig` entries.
A SET replaces an existing entry in place. RESET or SET TO DEFAULT removes
it. RESET ALL clears the list. Singleton property errors precede processing
of the ordered SET and RESET actions.

The supported Boolean USERSET names are `enable_seqscan`, `enable_indexscan`,
`enable_hashjoin`, `enable_bitmapscan`, `enable_hashagg`, `enable_indexonlyscan`,
`enable_mergejoin`, `enable_nestloop`, `enable_partition_pruning`, `enable_sort`
and `jit`. The profile also checks `work_mem`, `maintenance_work_mem`, the
aliases `sort_mem` and `vacuum_mem`, and the four millisecond settings
`statement_timeout`, `lock_timeout`, `idle_session_timeout` and
`idle_in_transaction_session_timeout`.

Memory values use kB by default. Decimal quantities with B, kB, MB, GB and
TB suffixes use PostgreSQL's [unit rounding](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/utils/misc/guc.c#L2456-L2498).
The millisecond settings accept decimal quantities with us, ms, s, min, h
or d. Each multiply or divide rounds through binary64. The result rounds
to the next smaller unit and then to the nearest integer millisecond.
Configuration quantities are limited to 128 ASCII bytes and a decimal
numerator and denominator at most 10^200. The checker defers radix-prefixed
configuration strings such as `'0x40'`. An unquoted SQL integer token
such as `0x40` has already become decimal 64 when the routine sees it.
An accepted SET retains its value spelling after parsing in the
[configuration array](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/utils/misc/guc.c#L5930-L5998).

For FROM CURRENT supply the effective session value under the canonical
setting name in `routinePropertyState.current`. Use a Boolean for a Boolean
setting and the exact SHOW display string for a quantity. The following
fragment gives three independent current values.

```json
{
  "current": [
    ["enable_indexscan", false],
    ["work_mem", "2MB"],
    ["statement_timeout", "8s"]
  ]
}
```

Without the corresponding session fact, FROM CURRENT stays unsupported.
Existing stored routine settings do not establish the session value.
The native comparison checks both SQL spellings, property error order,
unchanged unrelated rows and repeated transitions using earlier output.

Execution of the routine body, planner behavior, hooks, commit and the
truth of user-declared volatility or leakproof assertions remain external.
[Lean tests](../Tests/RoutineProperties.lean)
