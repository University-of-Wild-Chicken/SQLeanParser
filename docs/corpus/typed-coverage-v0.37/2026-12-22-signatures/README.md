# PostgreSQL 16.15 privilege inquiries, replication and polymorphic returns

The checker decides **116 more distinct statements** with `{"tables":[]}`.
It resolves 55 privilege inquiries and 19 SQL function declarations.
It also rejects 42 publication and subscription commands. The other
37,269 statements keep their status, diagnostic code, output columns
and collations. The [comparison](supplied-statements.json) identifies
each change by source and SQL hash.

## What the catalog supplies

The two replays use the same 37,385 distinct SQL slices accepted by
PostgreSQL from 286 upstream files. Each statement starts from the same
snapshot. The initial database supplies inventories installed by initdb.
An explicit empty table list leaves other inventories unspecified.

| Catalog | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| [Initial database](checkpoint.json) | 9,570 | 27,815 | 0 |
| [Empty table list, previous parser](../2026-12-22-aggregate-scopes/supplied-statements.json) | 6,083 | 13,781 | 17,521 |
| [Empty table list, current parser](supplied-statements.json) | 6,157 | 13,823 | 17,405 |

The [privilege rules](../../../privilege-inquiry-overloads.md) select
among 87 stock signatures in 14 families. They assume stock casts and
no competing visible overloads. For example, the first argument in
`has_table_privilege(42, 'orders', 'SELECT')` selects the overload with
a role OID. The [native check](../../../../scripts/check_privilege_calls_cli.py)
reads the chosen procedure OID from a temporary view and rolls back the
transaction. It never runs the inquiry. The result establishes a typed
Boolean call. The actual privileges can still depend on the database.

The [replication checks](../../../replication-prerequisites.md) exclude a
successful local change for 11 CREATE PUBLICATION, eight ALTER PUBLICATION,
16 CREATE SUBSCRIPTION and seven ALTER SUBSCRIPTION statements. The
[native comparison](../../../../scripts/check_replication_declarations_cli.py)
uses both empty and populated inventories without contacting a publisher.
The first SQLSTATE differs for 24 of these 42 commands. The proof leaves
error order to the catalog-specific check.

## What remains with an empty table list

Five of the 104 reported reasons account for 7,287 of the 17,405
deferrals. The table counts the first reported reason per statement.
Resolving that reason can expose another requirement.

| Diagnostic | Previous | Current |
| --- | ---: | ---: |
| `ddl_shape` | 2,558 | 2,558 |
| `function_signature` | 1,346 | 1,291 |
| `table_function_descriptor` | 1,259 | 1,259 |
| `relation_alter.catalog` | 1,125 | 1,125 |
| `cast_type` | 1,054 | 1,054 |

## SQL and PL/pgSQL bodies

The [SQL syntax replay](../../../../scripts/check_sql_source_bodies.py)
produces 431 typed bodies from 434 declarations. The remaining three
produce declaration trees. With body validation enabled, PostgreSQL
rejects two malformed SQL strings with `42601` and a two-string
definition with `42P13`. The [PL/pgSQL syntax replay](../../../../scripts/check_plpgsql_source_bodies.py)
gives 583 ordinary typed bodies and two typed compiler rejections
for the 585 direct definitions and blocks.

The [body comparison](supplied-bodies.json) counts occurrences.
These populations overlap the statement replay. Registration, body
validity and invocation have separate judgments.

| Body and environment | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| 434 SQL declarations, initial database | 163 | 181 | 90 |
| 585 direct PL/pgSQL definitions and blocks, initial database | 311 | 226 | 48 |
| 434 SQL declarations, [empty table list](explicit-sql-replay.json) | 182 | 85 | 167 |
| 585 direct PL/pgSQL definitions and blocks, empty table list | 214 | 162 | 209 |

The [SQL projection proof](../../../sql-polymorphic-projection.md)
covers 21 occurrences of 19 distinct definitions with projections,
CASE, text literals or a typed NULL. Their previous invocation obligations
remain available under `invocationAssurance`. For each spelling the
[native gate](../../../../scripts/check_sql_polymorphic_projection_cli.py)
compares 119 successful calls and three rejected calls. Of the original
90 polymorphic SQL declarations, 69 still need a body decision.

Seven more [PL/pgSQL bodies](../../../plpgsql-polymorphic-construction.md)
now have a return proof for each resolved and compiled argument frame.
The [native gate](../../../../scripts/check_plpgsql_polymorphic_construction_cli.py)
compares 218 successful calls and 12 refusals at Parse across both
spellings. It also checks six compilation failures and four controls
for compatible multiranges. The latter remain open because reusing a
validator result can change the outcome. Seven of the 18 polymorphic
PL/pgSQL bodies still need a decision. Two additional psql templates
produce one invalid and one deferred result with an empty table list.

The [open index](open-obligations.tsv) tracks the 90 SQL and 48 PL/pgSQL
body occurrences that still need evidence in the initial database.

## Grammar and generated inputs

The [statement family replay](postgresql-typed-families.json) has typed
examples for 124 of 125 families. PostgreSQL always rejects the remaining
family, `CREATE ASSERTION`. The [production replay](typed-production-incidence.json)
accounts for all 3,284 rules. Of these, 3,273 occur in accepted typed
examples, ten lead to native parser errors and one cannot be reached
from source text. That rule requires `WITH_LA` in a position where neither
`TIME` nor `ORDINALITY` can follow.

The [grammar audit](../../../production-pair-boundary.md) covers all
[20,985 reachable positional parent–child pairs](pair-boundary.json).
Of those, 1,361 appear only on rejected inputs in the generated suite.
All 37,385 accepted upstream slices give typed parses. Rendering preserves
PostgreSQL acceptance and the top-level node type throughout that set.
PostgreSQL produces identical raw trees for 34,147 of them.
Of the 422 rejected upstream slices, 393 fail at the grammar stage.
The other 29 yield typed trees with matching rejection contracts.

The [remaining 3,238 renderings](rendering-differences.json) fall into
18 groups by the kinds of changes recorded by the
[classifier](../../../../scripts/postgresql_raw_tree_differences.py).
In 1,523 cases the only difference is an explicit ascending sort order.
For example, `SELECT 1 AS x ORDER BY x` renders as
`SELECT 1 AS "x" ORDER BY "x" ASC`. Another 454 differ only in the
representation of a comma list and a CROSS JOIN. Tree differences alone
cannot establish whether the two statements behave identically. General
equivalence for longer grammar paths and arbitrary nesting remains open.

The [separate generated-input replay](input-comparison.json) with an
empty table list retains 633 valid, 3,171 invalid and 2,400 deferred
judgments on 6,204 scripts. The 462 type names retain 103 valid, 10
invalid and 349 deferred judgments. The same inputs with an explicit
empty raw-mode variable list have the same outcomes.

## Reproduction

Use the [preceding checkpoint](../2026-12-22-aggregate-scopes/README.md)
binary as `$PRIOR`. The [comparison script](../../../../scripts/audit_supplied_statements.py)
checks the pinned SHA-256 of the accepted input set. The vendored report
is the output of `scripts/check_vendored_postgresql_cli.py`.

```sh
python3 scripts/audit_supplied_statements.py --baseline "$PRIOR" \
  --vendored-report .lake/postgresql-vendored-statements.json \
  --report-json .lake/supplied-statements.json
```

## Verification

The local worktree based on `3bbe0db7` produced parser SHA-256 `e2ae881924127f178681e805a24ee4c129b27c71cb0dcf184ef319d370f95138`. The warning-as-error build completed all 2,529 jobs. Both Lean test suites, 1,577 Python tests and 89 fixture and review checks passed. The four entry point audits checked between 55,372 and 55,383 theorems each. The verifier matched 1,269 inputs and 1,264 compiled artifacts.

The first import audit caught a lexer dependency in the replication rules. The rules now use an independent integer reader. The [trust guard](../../../../scripts/check_lean_trust.py) and its [negative tests](../../../../scripts/test_lean_trust.py) check this boundary. During a second preliminary run, a separate probe exposed an oversized numeric argument that the privilege checker accepted after a cast. PostgreSQL refuses that input with `22003`. The checker now defers those calls and checks OID inputs on either side of NULLIF.

We stopped both preliminary runs and repeated verification on the final binary. The two local batches covered 103 and 519 integration checks. On the final binary, 620 passed on the first attempt. Two tests still expected deferrals. The [stock action test](../../../../scripts/check_initial_stock_actions_cli.py) now requires the local replication obstruction for incompatible startup options or repeated publications. The [call resolution test](../../../../scripts/check_initial_call_resolution_cli.py) checks that an integer parameter name gives PostgreSQL error 42883. Both reruns passed on the same binary, bringing the total to 622. The [subscription option checks](../../../../scripts/check_initial_subscription_options_cli.py) also distinguish duplicate options and publication names from cases requiring catalog evidence.

For each binary, replaying the SQL in source order and in hash order gave identical statuses, diagnostic codes, output columns and collations. The native checks cover all 116 changed statements. All 20 fresh report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 13,902 ignored Lean intermediates plus four files from the temporary static library build. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup. Another 32 public checks passed in both source and rendered form, including OID inputs, numeric deferrals, replication errors, SQL projections and PL/pgSQL constructors.
