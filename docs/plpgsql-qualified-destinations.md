# Block-qualified PL/pgSQL destinations

In a PL/pgSQL block named `src`, the destination `src.r.x` can select field
`x` of the outer record `r` even when a nested block declares another
record named `r`. Consider this statement inside the nested block.

```sql
UPDATE cache SET val = 105 WHERE id = 1
RETURNING val INTO STRICT src.r.x;
```

The [earlier parser](corpus/typed-coverage-v0.37/2026-12-23-qualified-loops/frontier/README.md)
stopped at `src.r` and attached `.x` to `val`. The resulting SQL read
`RETURNING "val"."x" INTO STRICT "src"."r"` and PostgreSQL reported
`42P01` when the function ran. Rendering and reparsing produced the
same incorrect tree.

The [parser](../SQLean/AdvancedParser.lean) now keeps all three parts
of the destination together. The [typed tree](../SQLean/AdvancedSyntax.lean)
retains the original RETURNING expression and the ordered fields of
each destination. For this example its `mutationRows` node carries
the following `dest` value.

```json
{
  "qualifiedInto": {
    "strict": true,
    "targets": [{"blockName": "src", "name": "r", "field": "x"}]
  }
}
```

The same path representation applies to SELECT, EXECUTE, INSERT, UPDATE,
DELETE, data-modifying WITH, FETCH, and GET CURRENT or STACKED DIAGNOSTICS.
When a list includes both `src.r.x` and `r.x`, only the first carries a
block name. A two-part path may denote a record field or a variable in
a named block. Resolving that distinction requires declarations. Quoted
dots stay within the identifier, so `"src.r".x` and `src."r.x"` remain
different two-part paths.

## Where the destination ends

The PostgreSQL [procedural scanner](../fixtures/plpgsql_grammar/compiler/pl_scanner.c)
can read three components as a single datum. For the following inputs,
the PL/pgSQL compiler removes the INTO clause before parsing the SQL.
The destination is `src.r.x` in both cases.

| Source | SQL after removing the destination | Value written |
| --- | --- | ---: |
| `SELECT z INTO src.r.x.id FROM cache z` | `SELECT z.id FROM cache z` | 1 |
| `SELECT (ARRAY[9]) INTO src.r.x[1]` | `SELECT (ARRAY[9])[1]` | 9 |

The [regression test](../scripts/check_plpgsql_qualified_destinations_cli.py)
checks these operand trees against separate SQL inputs. It also compares
the return values and stored rows of the original and rendered functions
on PostgreSQL 16.15. The [68-case replay](corpus/typed-coverage-v0.37/2026-12-23-destinations/destinations/README.md)
records all results, including the preceding parser's failures.

These checks establish parsing and behavior for the recorded invocations.
A static judgment for a routine body requires separate evidence about
the declarations and catalog available to the checker.
