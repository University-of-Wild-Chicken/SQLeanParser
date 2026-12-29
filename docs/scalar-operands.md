# PostgreSQL 16 scalar operands

With a visible aggregate `aggfns(integer,integer,text)` returning
`public.aggtype[]`, consider these inputs.

```sql
SELECT aggfns(DISTINCT x,y,z ORDER BY y DESC) AS ordered
FROM (VALUES (3,4,'a')) v(x,y,z);

SELECT aggfns(DISTINCT x,y,z ORDER BY x+3)
FROM (VALUES (3,4,'a')) v(x,y,z);
```

The first query describes a column named `ordered` of type
`public.aggtype[]`. The second produces SQLSTATE `42P10`. The sort
expression has a well-defined integer type, but it is absent from the
aggregate argument list. The check first binds the source columns and
resolves the exact aggregate signature. A missing column or an unmodeled
sort operator leaves this rule inapplicable.

## Contract

[ScalarOperands.lean](../SQLean/SelectContract/ScalarOperands.lean)
refines a deferred `pg_scalar_operands` decision for `{"tables":[]}`
with optional empty `rawModeVariables`. The schema does not establish
which extensions or routines are installed. The answer states its
catalog assumptions in `externalConditions` and preserves the original
SELECT or view profile. The `scalarOperands` object records the selected
rule, bindings, fields, collations, optional view name and SQLSTATE.

The Lean certificate requires the compact schema and a successful
derivation from the typed statement. The module proves uniqueness of the
derived plan, membership of successful operator lookups in the signature
inventory, the equality test for a known polymorphic element type, and
the correspondence between the DISTINCT order check and membership among
bound argument columns. These results cover the modeled fragment. The
PostgreSQL differential test checks agreement on concrete statements.

| Rule family | Upstream statements | Valid | Invalid |
| --- | ---: | ---: | ---: |
| Point distance with numeric precision and scale | 10 | 10 | 0 |
| Prefix operators on hstore, integer arrays and bigint | 5 | 5 | 0 |
| Integer array operators, dimensions and equality | 9 | 9 | 0 |
| Aggregate arguments and ordered inputs | 20 | 16 | 4 |
| Explicit variadic arrays | 6 | 5 | 1 |
| Whole row with ordinality | 1 | 1 | 0 |
| Text pattern comparison between rows | 1 | 0 | 1 |
| Recursive windows | 2 | 2 | 0 |
| XML input and serialization | 17 | 15 | 2 |
| **Total** | **71** | **63** | **8** |

The 71 distinct upstream inputs comprise 62 SELECTs and nine view
definitions. Each view assumes a fresh name and row type, including when
the command allows replacement. The stored fields appear inside
`scalarOperands`. The DDL itself returns no columns. All eight errors
are SELECTs. Four are DISTINCT order errors. The others are an explicit
array element mismatch (`42883`), a multi-column row comparison without a
btree strategy (`0A000`), and two malformed XML inputs (`2200N`).

Operator cases assume the displayed signatures from cube, earthdistance,
hstore, intarray and the two prefix declarations using factorial. Aggregate
and variadic calls depend on the stated application signatures. XML input
uses the existing UTF8 XML contract with `xmloption=CONTENT`. The judgment
covers analysis and registration. Runtime errors, query results, function
execution and recursive termination remain outside it.

## Replay

```sh
python3 scripts/check_scalar_operands_cli.py --binary .lake/build/bin/sqlean \
    --local-bin "$PG_BIN" --report-json /tmp/scalar-operands.json
```

The gate checks original and canonical SQL, typed trees, both assurance
tiers and explicit empty raw variables. It pins the older checked and
declarative results separately for `--baseline`. A disposable PostgreSQL
16.15 cluster verifies the signature inventory and uses Parse and Describe
without executing the SELECTs. Rolled-back view registrations expose
column names, types, typmods and collations. A void result uses the wire
descriptor directly. Additional controls change expressions, names and
types, and check refusal boundaries and richer schemas. The upstream
counts exclude these controls and generated production pairs.
