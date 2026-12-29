# PL/pgSQL cursors

Function, procedure and DO bodies can declare a bound cursor, open it, fetch one row into scalar variables, move it, close it, or iterate over its row record. The cursor query uses the PL/pgSQL SELECT contract with the supplied table catalog. PostgreSQL's SCROLL and NO SCROLL options are retained. The default leaves the portal's scrollability to the planner. [Typed syntax](../SQLean/AdvancedSyntax.lean) · [PL query scope and output](plpgsql-relational-queries.md)

```sql
CREATE FUNCTION sum_ids() RETURNS integer LANGUAGE plpgsql AS $$
DECLARE
    rows CURSOR FOR SELECT id FROM samples ORDER BY id;
    total integer := 0;
BEGIN
    FOR item IN rows LOOP
        total := total + item.id;
    END LOOP;
    RETURN total;
END
$$;
```

The declaration judgment checks the query using names visible at that point in the block and records the ordered names, types, nullability and collations of its output columns. OPEN uses that bound query even if an inner declaration shadows an outer variable used in the query. The bound query reads the variables' values when opened. Cursor formals have named scalar types. The cursor name qualifies a formal in its query. OPEN and cursor FOR check actual expressions in the caller's lexical scope. Positional entries use their source index, and named `:=` entries occupy the named slot. Each formal must receive exactly one argument. A FETCH target list must match the query's width, allow the admitted column conversions, and accept NULL in every target because the portal can run out of rows. A successful fetch of a row containing NULL still sets FOUND to true. A MOVE updates FOUND without assigning any values. PL/pgSQL rejects FETCH directions that syntactically request multiple rows, even `FETCH FORWARD 1`. NEXT, PRIOR, FIRST, LAST, ABSOLUTE and RELATIVE can fetch a row. MOVE can take a count or ALL. [Declaration and action judgments](../SQLean/PLpgSQL/Spec.lean)

A cursor FOR introduces its own record, even when a scalar with the same name already exists. Its fields take their types from the bound query. The outer scalar becomes visible again after the loop. The profile supports scalar field reads and default-collation, uniquely named record columns. Labeled EXIT and CONTINUE use the loop's normal control-flow rules, including zero iterations. A scalar RETURN inside a cursor loop alone cannot guarantee a return value. [Control-flow rules](../SQLean/PLpgSQL/Flow.lean)

An action certificate establishes scope and type requirements. A separate portal model records PostgreSQL 16's initially NULL variable, open portal, and retained name after CLOSE. Given a processed-row count, it derives FOUND, row versus NULL assignment, and the abstract successor position. It uses the SQL cursor rules for backward scans. An unknown position can require additional execution information. Normal cursor-loop completion closes its portal and restores a previously NULL cursor variable. These rules assume an isolated transaction-local portal name, successful evaluation and query execution, and the supplied effective scrollability. [Portal observations](../SQLean/PLpgSQL/Portal.lean)

PostgreSQL can create a function whose first invocation raises 22004 for an unopened cursor, 34000 for a closed portal, 42P03 for a repeated OPEN, or 55000 for a backward scan on a forward-only portal. A missing table referenced in a bound query can also fail at first invocation. The native gate compares CREATE FUNCTION and invocation separately, in original and canonical spelling. [PostgreSQL gate](../scripts/check_plpgsql_cursor_cli.py) · [Lean regressions](../Tests/PLCursor.lean)

An unbound `refcursor` variable or routine parameter can hold a caller-supplied portal name. `OPEN c [NO] SCROLL FOR SELECT ...` records the checked query's result descriptor. `OPEN c FOR EXECUTE ... USING ...` accepts a constant SELECT template and checks its numbered parameters against the USING expressions. A subsequent FETCH uses the recorded descriptor. A caller can also supply a refcursor for MOVE or CLOSE. FETCH from an externally opened portal requires its descriptor. A computed SQL string and a sequence that might retarget the cursor remain unsupported. The block assumes an unqualified `refcursor` resolves to the built-in `pg_catalog.refcursor` (OID 1790). [Scope and descriptor rules](../SQLean/PLpgSQL/Spec.lean)

A function can return a refcursor and the caller can fetch from it within the same transaction. When the variable is NULL, PostgreSQL generates a name and assigns it at OPEN. A NULL constant fails there with SQLSTATE 22005. A constant initialized with a literal portal name can open that portal. The supplied name must be free at OPEN and must identify a live portal at FETCH, MOVE or CLOSE. Six exact upstream regression definitions exercise both constant cases, a caller-named portal, an automatically named portal, and backward movement with static and dynamic queries. [PostgreSQL refcursor gate](../scripts/check_plpgsql_refcursor_cli.py)


A bound cursor variable can also carry a portal name. The checker admits explicit assignments, scalar reads and cursor FOR in bodies with isolated portal use. A loop with a preassigned name retains it after completion. A loop that opened a NULL variable restores NULL. Upstream's `forc01()` demonstrates both outcomes and uses cursor arguments for two independent invocations. Bodies that combine such name assignments with an explicit FETCH need more alias information. PostgreSQL can fetch from a caller-supplied portal with a different query descriptor. [Bound-name native controls](../scripts/check_generate_series_cli.py)


An ungrouped `SELECT * FROM table` supplies a physical relation identity for `WHERE CURRENT OF` in an UPDATE or DELETE. The checker compares that identity to the write target and checks the assignments against the real table columns. A cursor FOR owns its bound portal during iteration. An unbound refcursor obtains its scan from a prior OPEN FOR with a suffix that preserves its binding. The datum can hold a generated portal name or a name chosen by the caller.

A live, positioned portal can update the fetched row. A second DELETE of a row already deleted can complete with FOUND false. PostgreSQL raises `24000` before the first row or after the final row, `34000` for a closed named portal and `42704` for an unset cursor parameter. Cursor plans over joins, inheritance and partition scans and externally opened portals need additional evidence. The native gate updates the actual data in both upstream `forc01()` variants. [RETURNING and INTO](plpgsql-positioned-returning.md) · [Positioned-write comparisons](../scripts/check_plpgsql_positioned_cli.py)
