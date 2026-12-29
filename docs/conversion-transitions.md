# PostgreSQL 16 cast and transform registrations

A table list gives no information about installed base types, languages
or functions. A compact input such as `{"tables":[]}` can still support
a conditional judgment. The checker states the assumptions in
`externalConditions` and the exact inventory in
`conversionTransition.before`. Read the result against that inventory.
For a specific database supply its [conversionState](cast-transform-ddl.md).
Omitting the schema selects the separate fresh-database profile.

For example,

```sql
CREATE CAST (integer AS date)
  WITH FUNCTION sql_to_date(integer) AS ASSIGNMENT;
```

fails with `42883` in the fresh database. The compact judgment requires
a visible unary function from `int4` to `date`. Under this assumption it
derives a cast with method `f`, context `a` and an outgoing dependency
on the application function. The two endpoint types are pinned. A
function with a different signature does not establish this judgment.

## How the checker selects a catalog

The [Lean projection](../SQLean/ConversionContract/Transitions.lean)
applies after catalog-independent exclusions. It requires an explicit
empty table list with at most an additional empty `rawModeVariables`
list. Each statement receives an independent inventory. Its assumptions
include a superuser, `pg_catalog` before `public`, complete named
lookups and no concurrent DDL, event triggers or shadowing.

* The stock endpoint fragment covers integer, bigint, real, double
  precision, text, date and integer arrays. The checker looks for
  occupied stock cast addresses before projecting a new registration.
* For an application endpoint, a scalar base type has the physical
  layout of its stock counterpart, or that of `int4` in the absence of
  a stock counterpart. A function cast assumes a unary application
  function with the resolved source and target types. The explicit
  argument list must resolve to the installed signature.
* A transform uses a visible language and a stock or projected handler.
  The latter takes `internal` and returns `internal` for FROM SQL or
  the transformed type for TO SQL. Replacement starts with a registered
  FROM SQL handler and preserves the transform's identity while changing
  its outgoing dependencies.
* An unguarded DROP can remove a pre-existing application cast with
  method `i` or a transform with one FROM SQL handler. Guarded removals
  use a vacant address, with unregistered application endpoints. The
  inventory distinguishes the resulting no-op from a removal.

The ordinary [transition checker](../SQLean/ConversionContract/Checker.lean)
validates the proposed inventory and the typed command. A successful
`Registration` witnesses a legal initial state, the specific transition
and a legal successor. Each reported refusal also requires a proof
excluding every successor for that state and command. The shown
SQLSTATE comes from the ordered checker. The proof excludes success
and does not independently establish server error priority.

`staticContract` retains the earlier registration prerequisites for
callers supplying another state. `conversionTransition.after` shows
the conditional successor on success and is null on failure. The
projection assigns local identifiers to application objects. It
does not predict a newly allocated OID. Registration checks alone
cannot establish the meaning of binary representations or the runtime
behavior of a conversion function.

## Differential replay

The [native comparison](../scripts/check_conversion_transitions_cli.py)
pins the source texts, canonical SQL, typed trees and earlier reports
before any DDL reaches PostgreSQL 16.15. Each spelling runs in a new
transaction that rolls back. The setup creates separate base types with
stock input and output representations. Test languages use a local
language handler. These stand-ins need only the displayed catalog
properties. The tests never call conversion handlers or run code in
the test languages.

| Population | Valid | Invalid |
| --- | ---: | ---: |
| Upstream CREATE CAST | 21 | 2 |
| Upstream DROP CAST | 8 | 1 |
| Upstream CREATE TRANSFORM, including OR REPLACE | 7 | 2 |
| Upstream DROP TRANSFORM | 7 | 0 |
| Separate generated grammar witnesses | 40 | 19 |

For both spellings the comparison checks SQLSTATE, types, effective
rights, signatures, the addressed catalog rows and dependency edges
before and after the command. It relabels application OIDs consistently
and checks preservation of the identity across replacement. Further
controls replay the explicit inventory, register into an occupied address
and remove binary-cast privileges. The [broader catalog tests](../scripts/check_conversion_pairs_cli.py)
exercise both accepting and rejecting contexts for each of the 59
generated witnesses.
