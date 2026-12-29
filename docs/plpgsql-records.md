# PL/pgSQL row variables and composite results

A table name, standalone composite type or `%ROWTYPE` reference in a local declaration obtains its ordered fields from the supplied PostgreSQL catalog. Supply standalone CREATE TYPE attributes in `plpgsqlCompositeTypes`, using the same schema, name, visibility and column metadata as a table. PostgreSQL permits the type in routine signatures and variable declarations and rejects it as a FROM relation with SQLSTATE `42809`. Schema-qualified and unqualified references use the same visibility rules as table scans. The row variable can hold NULL in every field, including a field backed by a table column declared NOT NULL. PostgreSQL enforces the table's storage constraints when it writes the table. [Row type and field rules](../SQLean/PLpgSQL/Spec.lean)

```sql
CREATE FUNCTION lookup_sample(k integer) RETURNS public.samples LANGUAGE plpgsql AS $$
DECLARE
    result public.samples%ROWTYPE;
BEGIN
    SELECT s.id, s.reading INTO STRICT result FROM public.samples s WHERE s.id = k;
    RETURN result;
END
$$;
```

A `RECORD` declaration starts without a field descriptor. A SELECT INTO, cursor FETCH INTO or query FOR assignment establishes its named fields from the checked query. Those fields can subsequently be read or written. An empty fetch or select can still supply a descriptor and NULL field values. Assignments into fixed rows check columns by position with the admitted assignment conversions. A named row can also receive a ROW constructor or NULL. Nested declarations shadow the outer variable. The current proof retains a known dynamic descriptor across subsequent statements and requires it to stay compatible across control-flow joins. It can report `unsupported` when PostgreSQL permits assigning a record a new shape. The profile admits unique field names with default collations for variables. An input parameter with a named composite type exposes its fields and has a permanent positional alias. Writing a field through the named variable preserves its declared descriptor when the function returns the positional alias. Anonymous ROW constructors assigned to RECORD use positional field names such as `f1`. A bare string or NULL inside a row retains the PostgreSQL unknown-type OID. The checker preserves that OID when returning the whole record. Reading such a field and changes of record shape can require further information. [Checker](../SQLean/PLpgSQL/Checker.lean) · [Query binding](plpgsql-relational-queries.md)

A PL/pgSQL function may return a table's composite type, anonymous `record`, or SETOF either. RETURN and RETURN NEXT accept a visible record, NULL, a direct ROW constructor, or a row cast to a known composite type. A direct constructor retains the types and type modifiers of its individual expressions. An explicit cast to the result type can coerce those expressions before returning. RETURN QUERY checks its ordered descriptor. For a named result, checks compare the column count, type identities and required type modifiers. A function with a single composite result must exclude normal fallthrough. For an anonymous result, the returned value must have a known descriptor or be NULL. For a caller with an explicit column definition list, supply its ordered attributes in `plpgsqlExpectedRecord`. For example, `[{"name":"x","type":"integer"},{"name":"y","type":"varchar(3)"}]` checks this invocation against the corresponding concrete descriptor. Without that metadata the anonymous-record certificate includes a condition on callers that request a concrete descriptor. PostgreSQL can raise 42804 when that condition fails. CREATE OR REPLACE checks the identity of the named composite return type, including when two tables have identical columns. [Routine rules](../SQLean/RoutineContract/Spec.lean) · [Replacement rules](../SQLean/CallContract/Spec.lean)

The PostgreSQL 16 gate exercises actual returned fields, sets with NULLs, strict and empty queries, record fields in loops, cursor fetches, anonymous caller descriptors and creation versus invocation failures. It also checks a compatible replacement using qualified and unqualified names for the same table and an incompatible replacement using two distinct table types. [Native gate](../scripts/check_plpgsql_record_cli.py) · [Lean regressions](../Tests/PLRecord.lean)

The named-composite gate compares routine definitions and actual invocations for eight upstream functions. The caller can select an unconstrained record as a value, while selecting the same function in FROM with typed columns can fail with SQLSTATE `42804`. [Native descriptor and return checks](../scripts/check_plpgsql_composite_types_cli.py)

## Repeated field reads in an integer loop

Consider a function with a local `v RECORD` and this body.

```sql
BEGIN
  SELECT 1 AS a INTO v;
  FOR i IN 1..2 LOOP
    SELECT v.a AS b INTO v;
  END LOOP;
  RETURN v.b;
END
```

The first iteration reads `a` and replaces the row with one named `b`.
The second iteration fails with SQLSTATE `42703` when it tries to read
`a` again. With one iteration the same function returns 1. With zero
iterations the row still has field `a`, so the terminal read of `b` fails.

The [first-use rule](../SQLean/PLpgSQL/AssignmentEntry.lean) handles
a single integer field, literal int4 bounds, a unit step in either direction
and one unconditional field copy into the same local record. After two
iterations the descriptor has stabilized or the read has failed. Lean proves
that checking at most two assignments gives the same field lookup outcome
as the full range. The `record-loop` result requires agreement with the
typed residual block. Registration remains a separate judgment. Computed
bounds, explicit steps, filters and arithmetic projections are outside this rule.
