# Resolving functions in FROM

A range function can fail before PostgreSQL has any result columns to
describe. Consider the following command.

```sql
SELECT * FROM absent_range(a := 7);
```

With the stock PostgreSQL 16.15 namespace and empty public schema, this
reports `42883`. Defining a function that takes the named integer argument
and returns a set of integers makes the same query succeed. An empty
table list alone leaves that distinction open.

The [lookup checker](../SQLean/SelectContract/TableSourceLookup.lean)
uses the displayed additional conditions when the caller supplies
`{"tables":[]}`, optionally with an empty `rawModeVariables` list.
An explicit routine inventory, a nonempty table list, or another
context field disables this rule. Earlier checks for supplied bindings,
known signatures and argument-order errors keep their precedence.

## What the report certifies

Read `tableSourceLookup` with `externalConditions`. The `priorReason`
field identifies the open table-call or descriptor obligation. Where
available, `staticContract` preserves the earlier application plan.

* For an absent unqualified call, the checker requires an ordered
  analysis failure and a matching source in the same query. The
  source can occur on either side of a join. In ROWS FROM only the
  first expression is used as a required call because later slots may
  contain type modifiers. The theorem `Missing.excludes` rules out both
  routine and type-conversion names in any visible inventories covered
  by the stock lists.
* Anonymous records give another meaning to function notation. In
  `SELECT * FROM f1(ROW(1,2))` the first field supplies the result,
  even with no routine named `f1`. The [field lookup](../SQLean/InitialCatalog/Query.lean)
  recognizes synthetic names in both fresh and compact environments.
  The [typed rule](../SQLean/InitialCatalog/TableCalls.lean) checks
  the index, reads the corresponding argument and returns an integer,
  bigint or Boolean descriptor for the supported literals. A selected
  string literal or NULL still has type unknown inside ROW, so using
  it as a standalone function table fails with `42804`.
* A view or PREPARE command can fail during transformation of its
  child query. A SQL function can fail validation of its first FROM
  call. These outcomes assume that the surrounding names are available
  and the relevant validation settings are enabled.
* Separate rules analyze descriptors, including the prohibition on
  column definition lists for scalar functions, and identify an
  unavailable temporary namespace. Successful object-address queries
  require checked input scopes and output descriptors.

## PostgreSQL comparison

The [native test](../scripts/check_table_source_lookup_cli.py) pins
the source text, canonical rendering, typed trees and prior reports
before sending a command to PostgreSQL. It uses Parse and Describe for
SELECT and rolls back the utility commands. For `42883` it checks
the reported function name and verifies the absence of both routine
and type candidates. For successful queries, a disposable view
exposes the output names, type OIDs, typmods and collations without
executing the query.

The [103 upstream comparisons](corpus/typed-coverage-v0.37/2026-12-27-catalog-and-privileges/table-source-lookup.json)
cover 72 SELECTs, 24 views, six PREPARE commands and one SQL function
definition. Two queries succeed, 97 commands fail with `42883` and
four more fail with `3F000`, `42704`, `42804` or `42601`.
These checks concern analysis and registration under the recorded
assumptions. Data, runtime side effects and execution are external.
