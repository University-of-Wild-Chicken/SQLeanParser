# PL/pgSQL series decisions before the first row

[SeriesPlanning](../SQLean/PLpgSQL/SeriesPlanning.lean) uses the typed
[stream rules](plpgsql-stream-transfer.md) to decide some bodies without
argument values or a trace of database effects. A body decision assumes
successful installation with the stated live row descriptor. In the fresh
catalog, both upstream definitions below fail registration with `42704`
and their invocation judgments remain open.

## RETURN QUERY

For [ret_query2](../fixtures/statement_families/sources/postgres/src/test/regress/sql/plpgsql.sql#L2876),
this partial schema states that no visible scalar overload of the helper
exists.

```json
{
  "tables": [],
  "plpgsqlCompositeTypes": [{
    "name": "record_type", "schema": "public", "exposeUnqualified": true,
    "columns": [
      {"name": "a", "type": "text"},
      {"name": "b", "type": "integer"},
      {"name": "c", "type": "boolean"}
    ]
  }],
  "plpgsqlRowSource": {"function": "fipshash", "candidates": []}
}
```

The body fails with `42883` for every integer limit, including NULL.
Omitting the helper inventory instead leaves resolution open. For a
complete inventory of visible ordinary unary scalar functions, the checker
resolves the text argument first. An exact match wins. Competing implicit
matches can produce `42725`. After resolution the receiver checks the
three projected types against the live fields in order, reporting
`42804` on mismatch. These decisions assume stock operators and casts,
no other overload mechanisms, and no helper evaluation at plan time.

With a matching descriptor and a unique binding, for example
`"candidates": [{"argumentOid": 25, "resultOid": 25}]`, a top-level
`"routineInvocationNulls": [true]` proves an empty result. Without that
NULL fact, success still depends on the limit and helper behavior.
`Certificate.sound` relates the decisions to every admissible completion
of the projection in the existing stream semantics. The only compatible
trace for a decided case contains zero helper calls.

## Integer FOR

For [rngfunc_mat](../fixtures/statement_families/sources/postgres/src/test/regress/sql/rangefuncs.sql#L237),
supply its composite descriptor and `"routineInvocationNulls": [false, true]`
with no row source. The upper bound fails with `22004` before any
`nextval` call. If both flags are true, PostgreSQL reports the lower bound
first. The result holds for every value of the other bound and leaves
every modeled sequence state unchanged. Two non-NULL flags alone leave
the loop open.

The body report exposes `seriesPlanning` with the phase, SQLSTATE, and
zero helper or sequence calls. Creation remains a separate judgment.
[Concrete bounds or a complete observation trace](plpgsql-series-bounds.md) can settle additional inputs. Fully supplied invocations retain their existing evaluation path.

## Evidence

The [PostgreSQL 16.15 gate](../scripts/check_plpgsql_series_planning_cli.py)
compares the original and canonical SQL in both assurance modes and the
typed CLI. Of 188 partial environments over these two definitions, all
previously deferred, 164 now have decisions.

| Outcome | Environments |
| --- | ---: |
| Empty result | 24 |
| Missing or incompatible helper (`42883`) | 18 |
| Ambiguous helper (`42725`) | 6 |
| Receiver mismatch (`42804`) | 80 |
| NULL loop bound (`22004`) | 36 |
| Matched helper with limit still unknown | 24 |

The replay checks volatile helper calls using a sequence counter, varies
the limit across empty and populated series, and tests absent, non-sequence,
fresh and exhausted sequence targets. Additional malformed or incomplete
contexts must stay deferred. These counts describe supplied environments
and leave the fresh-catalog statement counts unchanged.
