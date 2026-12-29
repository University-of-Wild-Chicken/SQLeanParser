# PL/pgSQL calls returning named rows

An empty table list leaves named results unresolved. For a supported body, the `row-result` contract names the required row and records whether it returns a set. This check leaves installation open. The [row entry theorem](../SQLean/PLpgSQL/RowEntry.lean) relates the existing invocation context to a visible, unambiguous descriptor. The [call checker](../SQLean/PLpgSQL/RowCalls.lean) then derives a value or invocation failure using that same descriptor.

Supply a visible table in `tables` or a standalone type in `plpgsqlCompositeTypes`. Both use live columns in order. Dropped attributes have no JSON entry. For a call with inputs, supply the evaluated integers or nulls in `routineInvocationArguments`. Optional `routineInvocationNulls` must agree position by position. A strict function with a null input skips the body. In a FROM query, that yields one all-null row for a scalar result and no rows for a set.

A body that reads other data needs `plpgsqlRowSource`. The supplied observations must cover the operations actually executed.

| Operation | Required observations |
| --- | --- |
| Table scan or SELECT INTO | `scans` contains one array of rows per query, in execution order. A second RETURN QUERY needs a second scan. |
| Variable conflict | One scan with two bigint fields. An ambiguous name fails during resolution even for an empty table. |
| Integer loop with nextval | `sequence` names the sequence. Supply either `nextval` with the observed bigint values in order or `params` with the initial CACHE 1 state. A null bound or empty loop needs neither. |
| Filtered generate_series | `function` names the scalar helper. Each entry in `calls` is an input string and the corresponding text or null result. |

The full evaluator generates up to 4,096 integers. [Partial observations](plpgsql-series-bounds.md) can also establish an early failure in a longer loop. The checker leaves unresolved inputs open if the body reaches an operation without enough evidence.

For example, this invocation reads the first matching row in the supplied order.

```sql
CREATE FUNCTION pick_one(int) RETURNS items LANGUAGE plpgsql AS $$
DECLARE r items%ROWTYPE;
BEGIN
  SELECT * INTO r FROM items WHERE id = $1;
  RETURN r;
END;
$$;
```

```json
{
  "tables": [{"name":"items","schema":"public","exposeUnqualified":true,
              "columns":[{"name":"id","type":"integer"},{"name":"label","type":"text"}]}],
  "routineInvocationArguments": [2],
  "plpgsqlRowSource": {"scans":[[[1,"first"],[2,"match"],[2,"later"]]]}
}
```

Pass the JSON file to `--schema` with `--assurance contract` or `--assurance checked`. The invocation result contains `rowInvocation.rows` equal to `[[2,"match"]]`. With `--postgres-typed`, the same result appears under `static.bodyAssurance`.

The [native replay](../scripts/check_plpgsql_row_calls_cli.py) checks 18 definitions in original and canonical form. It compares 194 invocations and 180 incompatible inputs, then checks four strict calls and eight Unicode width cases. It distinguishes typed assignment, explicit casts and positional RETURN. Assignment to varchar(3) can discard trailing spaces, while losing another character raises 22001. An explicit cast truncates at the character boundary.

## Converting fields of a named row

The [field conversion rules](../SQLean/PLpgSQL/RowCoercion.lean) follow three paths for an integer and a quoted string in a row constructor.

* Ordinary assignment to a variable of the result type converts the fields from left to right. Surplus fields are discarded. Missing fields become SQL NULL. A fixed-width character field pads with spaces.
* An explicit cast requires the right number of fields. A bare string can fail the destination input check during analysis, before the first field is evaluated. A string already cast to varchar waits for execution.
* Returning an anonymous row or a record compares the fields by position, type and modifier. A mismatch fails with `42804`.

For example, consider `ROW(32768, 'bad')` and a composite type with smallint and integer fields. Assignment fails with `22003` on the smallint. An explicit cast to the composite fails with `22P02` on the bare string. Changing the expression to `ROW(32768, 'bad'::varchar)` makes the smallint overflow occur first in both cases.

The checker uses stock input functions, assignment casts and UTF8 character widths. For numeric and floating targets the value report covers exact integers. For fixed-width character results the padding limit is 4,096 characters. Other representations can still require more information. Ordinary assignment assumes the default PL/pgSQL settings for multi-assignment.

The [PostgreSQL 16.15 replay](../scripts/check_plpgsql_row_coercion_cli.py) checks six upstream functions across 148 descriptors in both spellings. Of 888 cases, 226 previously waited for conversion rules, 142 returned a generic rejection and 12 were incorrectly accepted. The other 508 decisions agree with the earlier checker. The new results match 103 successes and 785 failures. Another 60 cases cover character widths, numeric boundaries and the order of errors.

## Integer loops using nextval

The [sequence rules](../SQLean/PLpgSQL/RowSequence.lean) predict each call using the same parameter fields as the sequence DDL checker. For example, this source describes a sequence before its first call.

```json
{
  "plpgsqlRowSource": {
    "sequence": "rngfunc_rescan_seq2",
    "params": {
      "type": "smallint", "increment": 2, "min": -3, "max": 3,
      "start": -2, "last": -2, "called": false, "cache": 1, "cycle": false
    }
  }
}
```

Supply the visible result descriptor with integer and bigint fields and both integer bounds in `routineInvocationArguments`. The unqualified sequence name must resolve to the supplied visible sequence. Stock nextval must be permitted. The caller must have no outstanding cached values and no competing activity on this sequence.

A four-iteration call in this example consumes –2, 0 and 2, then fails with `2200H`. The report omits result rows and records `rowInvocation.sequenceEffect` with `nextval` equal to `[-2,0,2]`, `last` equal to 2 and `called` true. These advances survive rollback. A null loop bound fails before the first call with `22004`. A reversed range succeeds with no rows and no sequence lookup.

The [sequence replay](../scripts/check_plpgsql_row_sequence_cli.py) tests 196 previously deferred calls in both spellings. The checker matches 109 successes, 67 null-bound errors and 20 exhausted sequences. The replay compares the state after rollback with the state after individual native calls. It exercises cycles, ascending and descending steps, extreme bigint increments and the first call after setval. Eleven guards keep unexpected inputs and unsupported cache settings open.
