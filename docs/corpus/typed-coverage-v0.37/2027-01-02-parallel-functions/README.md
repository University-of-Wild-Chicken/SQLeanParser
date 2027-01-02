# Parallel declarations on installed PL/pgSQL functions

The [replay](../../../../scripts/check_parallel_function_plans_cli.py)
uses four distinct EXPLAIN statements from PostgreSQL 16.15.
In `select_distinct.sql`, the same statement appears once with a
parallel-unsafe identity function and again with a parallel-safe
definition. In `select_parallel.sql`, two queries use a restricted
identity function and one uses a safe function that adds ten.

For each of the five occurrences the driver checks the plan and its
SELECT child with the public-qualified declaration and with its printed
form. Each of these 20 contexts includes the installed routine and the
nine supplied tables. The [baseline](parallel-before.json) records
their earlier deferrals. The [paired report](parallel-function-plans.json)
also checks 43 controls against their prior results. Ten are invalid
and 33 stay open. These installation facts leave the table-only
and explicitly empty routine registry measurements unchanged.

The [Lean contract](../../../../SQLean/SuppliedParallelCall.lean)
binds the named argument or `$1` to a single int4 input and checks
the body and return type. It checks a projection, DISTINCT, or a SUM
with the same call in GROUP BY. The descriptor calculation uses
the argument type and optional integer addition. It does not predict
overflow, function evaluation order or the planner's choice of workers.

The driver tests an important limit of that calculation. In
`SELECT ten, sp_parallel_restricted(ten) AS ten FROM tenk1 ORDER BY ten`,
PostgreSQL reports `42702`. Replacing the identity call with its input
makes the two outputs identical and changes that result to success.
The contract leaves this collision open.

Native checks cover 84 descriptions, 30 plans and 30 executions
of the SELECT children on bounded data. The parser checks both
source and printed SQL through 126 typed requests and 252 direct
assurance requests.

## Verification

All 98 integration checks passed, including the 16,940 installed-routine
cases and the 21,247-case static replay. After cleanup, all 22 repeat
checks passed. All 17 repeated JSON reports matched byte for byte.
The [verification record](verification.json) identifies both parser builds,
Lean trust inventory and check sources. The final scan found no Lean
intermediates.
