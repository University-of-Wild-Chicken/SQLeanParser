# Ordered expression resolution

The [expression checker](../SQLean/SelectContract/ExpressionResolution.lean)
refines deferred SELECT, CREATE VIEW and PREPARE commands. It can also
check the leading WITH query in an INSERT and the target of a recursive
DELETE. The caller supplies `{"tables":[]}`, optionally with an empty
`rawModeVariables` list. The checker preserves the earlier diagnostic
in `expressionResolution.priorDiagnostic` and retains any existing
`staticContract` for application lookup.

The returned judgment depends on the displayed `externalConditions`.
These include a stock PostgreSQL 16.15 catalog, an empty public schema,
no temporary objects or search path changes, and the right to create
a new object under the indicated name. An empty table list alone
cannot establish these conditions. Explicit routine and type inventories
use their own checks.

## Order of transformation

Consider these inputs under the stated assumptions.

| Expression | First failed lookup | SQLSTATE |
| --- | --- | --- |
| `missing_outer(missing_inner(1))` | `missing_inner` | 42883 |
| `missing_outer(1::missing_type)` | `missing_type` | 42704 |
| `missing_inner(1)::missing_type` | `missing_type` | 42704 |

PostgreSQL transforms a function's arguments before seeking a routine.
For a cast it looks up the target type before processing the operand.
A PREPARE parameter declaration can similarly fail before the referenced
tables in the query are examined.

The Lean `First` witness records the ordered transformation that reaches a
lookup. A `Refutation` also checks the relevant inventory.
`Refutation.noCandidate` rules out both routine and type candidates, since
function notation can express a type conversion. Anonymous row projections
are checked separately. For operators, missing overloads depend on operand
types even when the operator name exists.

## PostgreSQL comparison

The [native replay](../scripts/check_expression_resolution_cli.py) checks
both spellings against a disposable PostgreSQL 16.15 installation. The
extended protocol parses and describes queries without executing them.
Successful projections also have their collations checked through a
temporary registration inside a rolled-back transaction. Anonymous record
outputs use Describe directly, with a separate collation check on the
persistable text column.

View and PREPARE commands register definitions in separate sessions.
The checks compare stored view columns, prepared parameter types and
Describe output. The protocol omits prepared result collations. For
these examples the check uses the stock output type's default collation.
The checks make no assertion about execution, side effects, cardinality
or termination.

The [upstream replay](corpus/typed-coverage-v0.37/2026-12-27-definitions-and-lookups/expression-resolution.json)
covers 109 SELECTs, 13 view definitions, eight PREPARE commands and two
INSERT statements whose first WITH query requires a missing function.
A further DELETE fails with 42P01 after its recursive producer has
passed query validation and the target lookup fails.
There are 27 successes and 106 failures. Controls also install previously
missing routines and a type to show how those catalog changes affect
the same SQL.
