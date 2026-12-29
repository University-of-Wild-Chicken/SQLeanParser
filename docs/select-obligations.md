# SELECT binding obligations and joint catalog evidence

A supplied empty table list leaves the visible routines and nominal
types open. For example, PostgreSQL 16.15 gives three different results
for the same query in databases with the same empty user table list.

```sql
SELECT * FROM probe_x(1) WITH ORDINALITY AS t(a,b,c);
```

* Without a binding the server reports 42883.
* With a scalar integer function it reports 42P10 because three aliases
  cannot cover a single result field and the ordinality column.
* With a function returning two integer fields it accepts the query and
  describes two integers and a bigint.

The declarative CLI retains `unsupported`, its original diagnostic and
`evidence: none`. Its `staticContract` of kind `select-application`
records a necessary binding condition for one call. This example requires
at least two fields before ordinality. The checker does not choose an
overload, assume a set-returning function or infer columns from aliases.

## What the contract proves

`SQLean.SelectContract.Obligations` defines a syntactic `Required` relation
and an abstract binding model. `Analyzed visible q` requires a visible
binding at every such site. Given the site's proof, `necessary` derives
the path, alternatives, minimum descriptor width and, for routine
candidates, arity interval and formal name membership. `impossible`
shows that excluding all such candidates contradicts that model.
An interval accounts for default and variadic arguments. A one-argument
call conservatively keeps type conversion possible. Unqualified positional
calls on potentially composite inputs also keep field projection possible.

`ObligationLookup.check?` provides the site proof. It follows a target,
mandatory operand, predicate, range call, or first call of a function
table. It avoids assigning aliases shared across ROWS FROM members to one
member. Argument tags distinguish integer literal widths and booleans
from unknown strings, NULL and unresolved expressions. They describe
inputs before coercion. The contract preserves visible binding, argument
coercion, result type, any needed range descriptor and analysis of the
enclosing query as open obligations. It does not establish that meeting
these necessary conditions suffices, that the selected call causes the
first server error, or that the abstract binding model is complete for
PostgreSQL. The executable assurance may still reject outside this model.

## Decisions and their premises

`sqlean-pg16-select-obligations-v0.1` also certifies simple projections
of bounded decimal tuple identifiers, an OID-returning call cast to
regnamespace, and scalar calls receiving a visible stock regclass literal
followed by int4 literals. The tuple block interval is −2147483648
through 4294967295 and the offset interval is 0 through 65535. The
call proof checks a unique signature from the pinned function inventory
and reports the procedure OID. The external conditions require the stock
declarations and inputs, no intervening overloads, temporary types or
hooks, and visibility of the named stock relations.

`sqlean-pg16-joint-select-v0.1` additionally takes the simultaneous
inventory used by the SELECT requirements gate.

```json
{
  "tables": [],
  "routineRegistry": {"searchPath": ["public"], "definitions": []},
  "typeCatalog": {
    "searchPath": ["pg_catalog", "public"],
    "closedNamespaces": ["pg_catalog", "public"],
    "enums": [], "relations": []
  }
}
```

Both decoders must succeed. The routine inventory must be concrete,
the type snapshot well formed and both effective paths must put the
unmodified pg_catalog before public. Nonempty routine definitions,
enums, other types and relation snapshots disable this rule.
`JointLookup.Projection` transports equality of the decoded table lists
and a checked empty environment. Each `Evidence` constructor carries
an existing proof for that table component and statement. The CLI
retains the underlying profile as `derivationProfile`, its external
conditions, and the additional joint premises. The rule only applies
after earlier declarative checks defer. A missing prerequisite need not
be the first SQLSTATE PostgreSQL emits. No contract asserts execution
success, object contents or privileges.

## Pinned replay

This table records the original comparison. Later checks decided 74
[catalog projections](catalog-projection.md), 977 [functions in FROM](range-projection.md),
345 [scalar projections](function-projection.md), 560 [extension
expressions](extension-projection.md), 368 [named literal casts](type-projection.md)
151 [text search calls](search-projection.md), 493 [calls with explicit
bindings](call-actions.md), 371 [cast expressions](cast-actions.md),
170 [polymorphic and other calls](call-resolution.md) and 188 further
[table function calls](range-actions.md) from the 4,311 deferrals in
the first row. That leaves 614 SELECTs deferred. The regression
test checks each new report before reconstructing the historical
comparison. Results for the two inventories together are unchanged.

The population is 13,253 distinct accepted SelectStmt slices in the
PostgreSQL 16.15 vendored corpus. The two rows below overlap.

| Supplied profile | Prior unsupported | New valid | New invalid | Still unsupported | With new conditional metadata |
| --- | ---: | ---: | ---: | ---: | ---: |
| Empty table list | 4,315 | 4 | 0 | 4,311 | 2,434 |
| Both inventories above | 1,090 | 406 | 220 | 464 | 0 |

Of the 626 newly decided joint inputs, the table-only profile already
decided 402 valid and 220 invalid. The other four are the new compact
successes. Conditional metadata covers 1,199 table function descriptors,
1,176 function signatures, 36 table function calls and 23 named signatures.
At that checkpoint all 2,434 were outside decision coverage.
The new rules give conditional results for 1,322 of those applications
and keep their earlier requirements in `application`.

Run `scripts/check_select_obligations_cli.py --binary EXE --local-bin PG_BIN`.
Use `--baseline` with the preceding binary. The gate pins both spellings,
all prior deferrals, current reports, and the unaffected remainder after
removing only the reviewed metadata. It checks both assurance modes for
new decisions and compares Parse and Describe for the revised inputs.
PostgreSQL receives no Bind or Execute for corpus statements. Two
recursive collation errors depend on live collation availability and
are checked against the server inventory. The five adjacent SELECT
gates accept `--before-obligations` to retain their preceding controls.
