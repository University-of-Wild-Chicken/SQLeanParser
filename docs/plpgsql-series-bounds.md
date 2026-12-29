# PL/pgSQL series with partial observations

The [series checker](../SQLean/PLpgSQL/SeriesBounds.lean) can decide an
invocation even when a callback trace or an integer limit is missing.
It also recognizes failures that stop an integer FOR loop before its
full range is generated. The body result carries `seriesBounds`.
A separate creation judgment still determines whether the declaration
can be installed. These rules assume the installed, non-strict function
and the same visible result descriptor and stock execution conditions
as the [full stream rules](plpgsql-stream-transfer.md).

## When no helper can run

The upstream [ret_query2](../fixtures/statement_families/sources/postgres/src/test/regress/sql/plpgsql.sql#L2876)
starts its series at −8 and keeps even integers. This input supplies
a concrete limit of −9 and both [upstream helper signatures](../fixtures/statement_families/sources/postgres/src/test/regress/sql/test_setup.sql#L293).

```json
{
  "tables": [],
  "plpgsqlCompositeTypes": [{
    "name": "record_type", "schema": "public", "exposeUnqualified": true,
    "columns": [
      {"name": "x", "type": "text"},
      {"name": "y", "type": "integer"},
      {"name": "z", "type": "boolean"}
    ]
  }],
  "routineInvocationArguments": [-9],
  "plpgsqlRowSource": {
    "function": "fipshash",
    "candidates": [
      {"argumentOid": 17, "resultOid": 25},
      {"argumentOid": 25, "resultOid": 25}
    ]
  }
}
```

The expression passed to the helper is text. The bytea overload does
not accept that argument implicitly. The text overload returns text,
which fits the first output field. The resulting rows and helper calls
are both empty. Removing the text overload gives `42883`, even with
the same empty series. A receiver mismatch also fails before evaluation.

For any series starting at −a with positive divisor d, the first
selected integer is −(⌊a/d⌋ × d). The theorem `first_iff` proves the
series has no selected keys precisely when a non-NULL limit is smaller
than this integer. A NULL limit also gives no keys. The theorem
`silent` proves that every successful completion of the input evidence
has zero calls and the reported outcome, including a lookup or receiver
error. With neither values nor calls, the [earlier planning rules](plpgsql-series-planning.md)
can still settle several cases.

## When the trace determines the rows

Remove `routineInvocationArguments` from the example. For a supplied
text helper with the same signature and known observations, add
`"calls": [["-8", "first"], ["-6", null]]` inside `plpgsqlRowSource`.
The checker returns `[["first",-8,false],[null,-6,false]]`. Both −6 and
−5 are possible limits. No unique limit is claimed.

The checker uses the last observed key as a candidate bound and validates
the entire ordered projection, including its types and keys. This rule
requires a nonempty complete trace and admits up to 4,096 integers in
the witness range. The optional NULL flag must allow a non-NULL limit.
All compatible series are ordered by inclusion. Equal observed lengths
then force identical keys. The theorem `same_result` establishes the same
output for every compatible limit. Helper observations are supplied facts.
The checker does not execute the helper to derive those values.

## When an integer loop stops early

For [rngfunc_mat](../fixtures/statement_families/sources/postgres/src/test/regress/sql/rangefuncs.sql#L237),
the inclusive range from −2,147,483,648 to 2,147,483,647 would require
4,294,967,296 iterations. A missing sequence or an ordinary table under
the same name prevents the first nextval. An incompatible RETURN NEXT
receiver attempts just one nextval. If that succeeds, the sequence
advances even though the result fails with `42804`. Exhaustion can instead
raise `2200H` at this first step or later with a compatible receiver.

For a permitted, non-cycling CACHE 1 sequence, the checker follows up to
4,096 steps to find exhaustion. The theorem `exhausted` proves that
extending the range cannot change the trace once this happens.
`early_correct` connects the reported failure and sequence effect to
the full loop relation. Long successful loops and failures requiring
a longer prefix stay open.

## PostgreSQL 16.15 comparison

The [native replay](../scripts/check_plpgsql_series_bounds_cli.py) checks
both SQL spellings and both assurance modes. One case counts once per
declaration and supplied context.

| Input to the body checker | Cases | Accepted | Rejected | Deferred |
| --- | ---: | ---: | ---: | ---: |
| Concrete limit and signatures, no callback trace | 304 | 72 | 208 | 24 |
| Complete nonempty trace, no limit | 76 | 76 | 0 | 0 |
| Long sequence loop | 104 | 0 | 104 | 0 |
| Total | 484 | 148 | 312 | 24 |

All 484 cases were previously deferred. The 24 remaining inputs reach
a helper with unknown results. Four of the trace cases use both
original helper declarations. The replay verifies sequence state after
rollback and compares the same traces under adjacent limits. Fourteen
additional guards check malformed or contradictory evidence. Both
upstream PL/pgSQL declarations still require a named type in the fresh
database.
