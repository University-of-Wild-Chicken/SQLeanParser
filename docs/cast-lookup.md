# Conditional cast and transform lookup

The [standalone checker](../SQLean/InitialCatalog/CastLookup.lean)
handles a deferred conversion request with `{"tables":[]}`, optionally
including an empty `rawModeVariables` array. It assumes the bootstrap
superuser in PostgreSQL 16.15, an unmodified `pg_catalog` before an
empty `public` schema, no temporary objects or concurrent changes and
only the initial languages. Read `externalConditions` before using
the result. An empty table list cannot establish these catalog facts.

The earlier application registration and [explicit inventory
checker](../SQLean/ConversionContract/Checker.lean) take precedence.
The conditional result preserves `staticContract` and the prior
diagnostic. Its `castLookup.before` is a projection for the requested
lookups. To replay the decision, pass this value as `conversionState`
for the same statement. The projection omits unrelated types, functions,
languages and casts. A different statement can need a larger inventory.

## Resolution and evidence

The checker resolves each endpoint using the normal conversion identity
lookup, including supported type modifiers. It retains the requested
direction of a physical `pg_cast` row. The inventory covers 23 stock
scalar types and 85 registered casts among them. A cast possible by I/O
can still lack a catalog row.

| Command under these assumptions | Result | First decisive check |
| --- | --- | --- |
| `CREATE CAST (smallint AS int) WITH FUNCTION missing_handler` | `42883` | An absent unqualified function is resolved before the duplicate cast check. |
| `DROP CAST IF EXISTS (smallint AS int) CASCADE` | `2BP01` | The registered cast is pinned. Neither option permits removing it. |
| `DROP CAST (varchar AS int)` | `42704` | The cast key is absent. |
| `CREATE TRANSFORM FOR numeric LANGUAGE absent_lang (FROM SQL WITH FUNCTION abs)` | `42704` | The missing language is detected before handler resolution. |
| `DROP TRANSFORM IF EXISTS FOR numeric LANGUAGE absent_lang` | Valid | The absent language allows a skip without any catalog change. |

All successes carry a proof of
`ConversionContract.Transition state command state`. All refusals
retain the checker's SQLSTATE and prove that no successor of the
projected state satisfies the [transition relation](../SQLean/ConversionContract/Spec.lean).
For guarded DROP CAST the pin proof rules out both deletion paths and
both ways of skipping a missing address. Array endpoints, unobserved
layouts and known handler names cannot be treated as absent by this
lookup. A caller can supply its own types, handler signatures, language
or cast rows to obtain a different decision.

## PostgreSQL replay

The [native test](../scripts/check_cast_lookup_cli.py) checks both SQL
spellings, typed trees, earlier obligations, executable and declarative
reports, and explicit inventory replay. It uses a private cluster and
rolls back each command. Among 89 formerly deferred raw fixtures, ten
guarded removals skip missing transforms. PostgreSQL reports 31 missing
languages or casts (`42704`), 28 missing functions (`42883`) and 20
pinned casts (`2BP01`).

The test also varies 61 language or handler references and checks ten
cases outside the rule. A directed matrix runs DROP CAST with CASCADE
for all 529 ordered pairs, with and without IF EXISTS. Of those 1,058
controls, 1,010 use this lookup and 48 already had a conversion
transition. The matrix yields 170 protected addresses, 444 missing
addresses and 444 skips. A changed explicit state tests that the
bootstrap assumption cannot override a caller's inventory.
