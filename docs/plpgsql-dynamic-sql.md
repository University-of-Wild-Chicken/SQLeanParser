# PL/pgSQL dynamic SQL

The typed parser supports EXECUTE, RETURN QUERY EXECUTE and FOR ... IN EXECUTE. For an EXECUTE statement, INTO [STRICT] may appear before or after USING. A single literal SELECT, INSERT, UPDATE or DELETE is parsed into the SQL statement AST. The renderer serializes that statement as a quoted command. Computed commands, unsupported literal SQL and multi-command strings retain their PL expression in the AST and yield `unsupported` at the contract tier. The independent validity relation has no rule certifying such command text. [Parser](../SQLean/AdvancedParser.lean) · [Template validity](../SQLean/PLpgSQL/Spec.lean)

```sql
CREATE FUNCTION above(k integer) RETURNS SETOF integer LANGUAGE plpgsql AS $$
BEGIN
    RETURN QUERY EXECUTE 'SELECT id FROM samples WHERE id > $1 ORDER BY id' USING k;
END
$$;
```

USING expressions are checked in the PL caller's scope. Inside the template, each SQL parameter refers to the USING position with that number. Column references resolve against SQL relations. A PL local with the same name is invisible inside the command text. Additional unused USING expressions are allowed and checked. Each parameter carries its value's type OID, nullable flag, and the default collation for that type. Untyped strings and NULL use text. Data-modifying templates check targets, assignments and RETURNING against the supplied catalog. [Child statement rules](../SQLean/WithContract/Spec.lean) · [Checker](../SQLean/PLpgSQL/Checker.lean)

INTO and query loops use the SQL output descriptor to check writable scalar targets or establish the descriptor of a record. RETURN QUERY checks the descriptor against the declared SETOF element. A command with no RETURNING cannot populate a target list or a result set. FOR loops may receive zero rows, so an ordinary scalar function still needs a return path after such a loop. [Row assignment](plpgsql-records.md) · [Fallthrough rules](../SQLean/PLpgSQL/Flow.lean)

Execution depends on the actual parameter values, data, permissions, constraints and exceptions. In particular, INTO STRICT raises P0002 for zero rows and P0003 for multiple rows. Ordinary EXECUTE leaves FOUND unchanged and records the processed row count for GET DIAGNOSTICS. The PostgreSQL 16 gate checks those outcomes on invocation, as well as discarded results, multirow DML RETURNING, table reads, scoped parameters and deferred errors. [Native comparisons](../scripts/check_plpgsql_dynamic_cli.py) · [Lean regressions](../Tests/PLDynamic.lean)
