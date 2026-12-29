# PostgreSQL 16.15 alteration targets, foreign keys and routine bodies

SQLean produces typed trees for **37,385 of 37,385** SQL slices accepted
by PostgreSQL in 286 upstream files. The [grammar checks](#grammar-and-generated-inputs)
account for all 3,284 productions and 20,985 reachable adjacent pairs.
A [PL/pgSQL cursor example](../../../postgresql-16-typed-coverage.md#positioned-writes-with-returning)
shows why this leaves longer combinations open.

With only an empty table list supplied, static analysis decides
**23,119 of 37,385** statements (61.8%). The [comparison](supplied-statements.json)
records 1,202 new decisions and 36,183 unchanged results. It checks
verdicts, diagnostics, output columns and collations in two input orders.

## What the catalog supplies

Each statement starts from the same catalog. The initial database has
the objects installed by initdb. In the second replay, `{"tables":[]}`
provides only a table list. Every rule states which objects that list
must cover.

| Environment | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| [Initial database](checkpoint.json) | 9,570 | 27,815 | 0 |
| [Empty table list, previous parser](../2026-12-22-stored-targets/supplied-statements.json) | 6,187 | 15,730 | 15,468 |
| [Empty table list, current parser](supplied-statements.json) | 6,213 | 16,906 | 14,266 |

| Newly decided statements | Valid | Invalid |
| --- | ---: | ---: |
| ALTER TABLE actions and settings | 5 | 1,069 |
| CREATE TABLE with foreign keys | 0 | 107 |
| SQL routines with stock operator profiles | 21 | 0 |

The [ALTER TABLE proof](../../../closed-alter.md) requires a complete
account of possible targets on the search path or in the named schema.
The [native replay](../../../../scripts/check_closed_alter_cli.py)
checks 1,664 accepted commands. It preserves 590 earlier judgments.
PostgreSQL reports 1,000 missing relations and 69 missing schemas in
the newly rejected group. Five unqualified `IF EXISTS` commands skip
their targets. A qualified name can require schema access even for a
guarded command. PostgreSQL returned `42501` for a role without USAGE
in the permission control.

The [foreign key proof](../../../table-creation-prerequisites.md#referenced-tables-and-columns)
requires all possible referenced tables. The [native replay](../../../../scripts/check_table_foreign_keys_cli.py)
checks 129 declarations. Of the 107 new rejections, PostgreSQL first
reports 101 missing relations, two missing schemas, two unknown types
and two unknown collations. The proof rules out success even when a
different dependency fails first. Possible self-references and guarded
creation need more evidence.

## Remaining static checks

The five most frequent diagnostics account for 5,791 of 14,266 deferrals.
Resolving one dependency can expose another.

| First diagnostic | Previous | Current |
| --- | ---: | ---: |
| `ddl_shape` | 1,442 | 1,335 |
| `function_signature` | 1,291 | 1,291 |
| `table_function_descriptor` | 1,259 | 1,259 |
| `cast_type` | 1,054 | 1,054 |
| `object_drop.catalog` | 852 | 852 |

## SQL and PL/pgSQL bodies

The [SQL syntax replay](../../../../scripts/check_sql_source_bodies.py)
yields 431 typed bodies and three declaration trees. With body checking
enabled, PostgreSQL rejects two malformed SQL strings with `42601`
and one two-string definition with `42P13`. The [PL/pgSQL replay](../../../../scripts/check_plpgsql_source_bodies.py)
yields 583 ordinary typed bodies and two typed compiler rejections.

The [body comparison](supplied-bodies.json) counts occurrences. The
same source can contribute both a statement and a body. Registration,
body validity and invocation have separate judgments.

| Body and environment | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| 434 SQL declarations, initial database | 163 | 181 | 90 |
| 585 direct PL/pgSQL definitions and blocks, initial database | 311 | 226 | 48 |
| 434 SQL declarations, [empty table list](explicit-sql-replay.json) | 235 | 85 | 114 |
| 585 direct PL/pgSQL definitions and blocks, empty table list | 219 | 162 | 204 |

The [SQL operator rules](../../../sql-polymorphic-operators.md) add
22 declarations at 21 distinct texts. In total, 74 of 90 polymorphic
SQL declarations have proofs for their reported argument profiles.
For example, numeric arguments can satisfy an addition contract while
text cannot. The [native checks](../../../../scripts/check_sql_polymorphic_operators_cli.py)
compare 149 successful calls and 12 errors per spelling. All 90
declarations retain separate caller obligations.

The [PL/pgSQL rules](../../../plpgsql-polymorphic-projection.md)
add two array constructors and a function that emits a notice. Of 18
polymorphic bodies, 12 have proofs across resolved calls, two require
ordinary arrays and four are open. The [native checks](../../../../scripts/check_plpgsql_polymorphic_projection_cli.py)
observe 344 calls. The vector controls distinguish conversion failure
from a strict function skipping a NULL argument. These body decisions
leave the creation judgments unchanged.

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

The [generated-input replay](input-comparison.json) records 640 valid,
3,399 invalid and 2,165 deferred judgments among 6,204 nonempty scripts
with an empty table list. ALTER TABLE accounts for all 177 changes,
including 170 failures and seven guarded skips. The 462 type names keep
103 valid, ten invalid and 349 deferred judgments. Supplying an empty
raw-mode variable list leaves those results unchanged.

## Reproduction

Use the [preceding checkpoint](../2026-12-22-stored-targets/README.md)
binary as `$PRIOR`. The [comparison script](../../../../scripts/audit_supplied_statements.py)
checks the pinned SHA-256 of the accepted input set. The vendored report
is the output of `scripts/check_vendored_postgresql_cli.py`.

```sh
python3 scripts/audit_supplied_statements.py --baseline "$PRIOR" \
  --vendored-report .lake/postgresql-vendored-statements.json \
  --report-json .lake/supplied-statements.json
```

## Verification

The local worktree based on `3bbe0db7` produced parser SHA-256 `d27fbceeac7c2480f984c27474d645e573d9a92724d674e3c8349a810bf5ce42`. The warning-as-error build completed all 2,565 jobs. Both Lean test suites, 1,577 Python tests and 89 fixture and review checks passed. The four entry point audits checked between 55,895 and 55,906 theorems each. The verifier matched 1,287 inputs and 1,282 compiled artifacts.

The [import audit](../../../../scripts/check_lean_trust.py) checks that the [alteration rules](../../../../SQLean/ClosedAlter/Spec.lean) and [foreign key rules](../../../../SQLean/DDLContract/ForeignKeyRequirement.lean) are independent of their executable checkers. [Negative tests](../../../../scripts/test_lean_trust.py) exercise the import restrictions. PostgreSQL can clip a long name so that a generator alias shadows a parameter. The checker now requires exact names. Six [native controls](../../../../scripts/check_sql_polymorphic_operators_cli.py) check shadowing at the 63-byte limit. Two preliminary lookup checks assumed that an empty inventory would still defer an absent table. The [shared fixture](../../../../scripts/check_relation_lookup_cli.py) now supplies the target for those checks. Separate pair checks remove it and verify each new result.
Of the 630 local integration checks on this build, 627 passed on the first run. The other three expected deferrals for [a missing foreign key target](../../../../scripts/check_create_table_initial_cli.py), [a guarded alteration](../../../../scripts/check_table_shape_failures_cli.py) and [a notice with a single argument](../../../../scripts/check_plpgsql_polymorphic_return_cli.py). The revised tests check the new outcomes and nearby cases that still need more information. All three reruns passed on the same binary. The four new checks also reproduced the previous parser's behavior against PostgreSQL 16.15.

For each binary, replaying the SQL in source order and in hash order gave identical statuses, diagnostic codes, output columns and collations. The native checks cover all 1,202 changed statements. All 20 fresh report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 14,100 ignored Lean intermediates plus four files from the temporary static library build and three temporary Lean object files. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup. Another 56 public checks passed in both source and rendered form, including all 12 new alteration, foreign key, operator, array and notice cases. The separate cursor example reproduced the documented parse error in both assurance tiers.
