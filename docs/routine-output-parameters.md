# PostgreSQL routine output parameters

Functions and procedures can declare IN, OUT and INOUT arguments. PostgreSQL also accepts IN OUT and places the mode either before or after the name. RETURNS TABLE declares named set-returning function columns. The typed syntax retains the modes, the table descriptor and optional explicit RETURNS type. The parser preserves quoted parameter names. Variadic arguments, default expressions and composite-valued parameters still need independent rules. [Syntax](../SQLean/AdvancedSyntax.lean) · [Parser](../SQLean/AdvancedParser.lean)

```sql
CREATE FUNCTION neighbors(n integer) RETURNS TABLE (x integer, y integer)
LANGUAGE plpgsql AS $$
BEGIN
    x := n;
    y := n + 1;
    RETURN NEXT;
END
$$;
```

SQL functions number their IN and INOUT arguments. Their final command must provide a column of an admitted type for each output position. Its target labels can differ from the declared output names. PL/pgSQL gives every declared position a positional alias, including each OUT and table column. OUT and INOUT variables are writable. A bare RETURN or normal fallthrough yields the current output variables for an ordinary output function. With SETOF or RETURNS TABLE, bare RETURN NEXT appends those variables and RETURN QUERY checks the query descriptor. The checker checks each assignment, query and returning statement in lexical scope. Successful CREATE reports expose the declared descriptor in `routineOutputColumns`. An unnamed, single OUT result in a function uses the function name as its column label. The same declaration on a procedure yields `column1`. The native gate checks both field names and values, including NULL. [Routine judgments](../SQLean/RoutineContract/Spec.lean) · [PL/pgSQL judgments](../SQLean/PLpgSQL/Spec.lean)

Routine creation identifies an existing definition by schema, name and input type OIDs. A replacement preserves existing input names and the result type and set-returning flag. For a procedure that returns a row, or for a function with multiple output parameters, the output descriptor includes the field names, ordering and types. A single scalar OUT function can rename its output. Two scalar functions can use different declaration spellings and retain the same kind, input signature and output type. [Registry transition](../SQLean/CallContract/Spec.lean)

Top-level SQL CALL supplies every declared position, including placeholders for OUT values. PostgreSQL counts these placeholders toward the 100-argument invocation limit. A procedure may declare more than 100 OUT-only positions. Its successful contract reports the ordered nullable output columns and the resolved routine's input types. Search-path precedence during CALL uses all call positions. DROP FUNCTION checks input types. DROP PROCEDURE and DROP ROUTINE also admit an unambiguous full declared type list. SQL privileges, data values, side effects, and invocation errors remain conditions of execution. [CLI verification](../scripts/check_routine_outputs_cli.py) · [Lean regressions](../Tests/RoutineOutputs.lean)
