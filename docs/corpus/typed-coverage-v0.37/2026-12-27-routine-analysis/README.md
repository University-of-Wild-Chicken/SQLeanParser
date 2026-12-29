# PostgreSQL 16.15 routines, inline blocks and role settings

The [frozen survey](literal-contexts.tsv) contains 11,026 typed statement
occurrences from 8,891 raw-accepted scripts in 806 test drivers. After
checking each statement independently against two starting catalogs,
**246 occurrences still have an open check**, down from
[340](../2026-12-27-query-analysis/README.md). The 94 resolved occurrences
comprise 61 routine declarations, 11 DO blocks and 22 role commands.
No previously decided stage changed its verdict or diagnostic.

The [change index](literal-contexts-changes.tsv) records 136 previously
open checks by profile and stage. Eight explicit registrations also
gained a separate body result. One occurrence may require several checks.

| Stage | Fresh valid | Fresh invalid | Explicit valid | Explicit invalid |
|---|---:|---:|---:|---:|
| Statement | 13 | 7 | 40 | 38 |
| Existing body | 7 | 10 | 3 | 6 |
| Inline compilation | 3 | 0 | 3 | 6 |
| Newly reported body | 0 | 0 | 5 | 3 |

## Registration and entry

The [routine comparison](stock-routine-analysis.json) checks both
spellings of 157 routines and inline blocks, including 72 reviewed
cases with new decisions. Only these 72 cases enter the isolated
PostgreSQL server. Each experiment rolls back. The
[driver](../../../../scripts/check_stock_routine_analysis_cli.py)
also checks both assurance levels directly 380 times in total and
compares the earlier reports under a supplied variable environment.

The [routine rules](../../../../SQLean/InitialCatalog/RoutineAnalysis.lean)
check input and result OIDs, missing dependencies, Boolean procedure calls
and PL/pgSQL declarations. When a compact table list is supplied, the
[public parser](../../../../Main.lean) can repeat the stock check under
explicit additional assumptions. A table list alone cannot prove the
absence of functions or types. The stock conditions include the unmodified
system catalogs, empty public schema, default search path and enabled
language validators. A richer supplied environment takes precedence.

* PostgreSQL registers a SQL procedure containing both `SHOW work_mem`
  and `SHOW no_such.extension_setting`. At invocation the second statement
  fails with `42704`. The new explicit judgment separates the two phases.
* A PL/pgSQL block can open a cursor, replace its local name and fail at
  `FETCH` with `34000`. The [inline checker](../../../../SQLean/PLpgSQL/InlineAnalysis.lean)
  verifies the original declarations and writable destinations, leaving
  the runtime failure in the outer report.
* A Boolean expression can have a known type even when its value is null.
  In a stock environment `CALL p(NOT found)` fails with `42883` when no
  procedure accepts that argument.

The 62 calls per spelling include 46 specializations of seven SQL
definitions. The [binding checks](../../../../SQLean/InitialCatalog/RoutineBindings.lean)
use the six stock range types or seven scalar types and their arrays.
For anonymous record, the caller gives the descriptor before analysis.
For a function returning `anyelement` with a final Boolean SELECT, Boolean
and text accept the assignment. The other five tested types fail with
`42P13`. Each binding has its own result. A successful family requires at
least one admissible binding. Other argument types and arbitrary runtime
values remain outside these judgments.

The [record regression](../../../../scripts/check_sql_polymorphic_operators_cli.py)
also exercises a two-column `SETOF record` result. The caller specifies
`index` as an integer and `value` as the array element type. The parser
reports both fields for each of seven element types. A scalar
`recordField` in a projection describes a single column named `x`.

In the separate [fresh replay](../../../../scripts/check_fresh_static_replay.py),
all 14,925 inputs retain their outer verdicts, including two empty scripts.
Only `r11263` changes its nested report. The checker can now verify
compilation of a block that reads `PG_ROUTINE_OID` into a local `oid`.
These replay counts are independent of the frozen survey.

## Role settings and type names

The [role rules](../../../../SQLean/InitialCatalog/RoleSettingsAnalysis.lean)
use the bootstrap role, stock configuration and no prior login defaults.
The [role comparison](stock-role-settings.json) checks 22 commands in
both spellings. It distinguishes stored settings, resets of absent rows,
credential edits and rejections. Credential checks concern acceptance
only. The report contains no password values.

The [type-name rules](../../../../SQLean/InitialCatalog/RegistryInputs.lean)
distinguish SQL aliases, quoted identifiers, qualified catalog names and
array bounds. All nine open `regtype` cases in the earlier
[230-query replay](query-variants.json) now match PostgreSQL Parse and
Describe. The [expanded comparison](stock-regtype.json) contains 5,547
pairs, including those nine cases. In each stock profile, 5,530 new
decisions comprise 2,652 matching descriptors and 2,878 matching first
errors. Thirteen earlier decisions and four unresolved spelling or
modifier controls are unchanged. The expanded comparison is separate
from the 11,026-statement survey.

## Remaining checks

The [open index](open-statements.json) lists the original and canonical
SQL, driver names and diagnostics across 44 AST kinds. Of the 246
occurrences, [161 need an outer judgment and eight need a body judgment](literal-contexts-deferred.tsv).
The [remaining 77](literal-contexts-stages.tsv) need only an invocation
check, including 39 dynamic SQL cases and 29 polymorphic ones. All
inline-compilation obligations in this survey have decisions. A complete
statement AST can still require a caller, a concrete command string or
additional catalog facts. These bounded counts do not measure all possible
PostgreSQL statements.

| Profile | Outer valid | Outer invalid | Outer open | Body valid | Body invalid | Body open |
|---|---:|---:|---:|---:|---:|---:|
| Fresh | 4,562 | 6,349 | 115 | 143 | 34 | 8 |
| Explicit | 5,122 | 5,766 | 138 | 116 | 27 | 8 |

## Reproduction

See the [verification record](verification.json) for the parser, source,
toolchain, test drivers and artifact hashes. The fresh profile uses no
schema file. The explicit profile uses `{"tables":[]}`. Each statement
starts from the same snapshot. The results do not incorporate the effects
of earlier statements in a script.

From the repository root set `PG_BIN` to the pinned PostgreSQL 16.15
binary directory and `PRIOR` to the previous executable identified in
the verification record. Use the built parser and the CI Python dependencies.

```sh
python3 scripts/check_stock_routine_analysis_cli.py --local-bin "$PG_BIN" --report-json .lake/stock-routine-analysis.json
python3 scripts/check_stock_role_settings_cli.py --local-bin "$PG_BIN" --report-json .lake/stock-role-settings.json
python3 scripts/check_stock_regtype_cli.py --local-bin "$PG_BIN" --report-json .lake/stock-regtype.json
python3 scripts/audit_stock_query_variants.py --local-bin "$PG_BIN" --prior-binary "$PRIOR" --report-json .lake/query-variants.json
python3 scripts/audit_cli_literal_contexts.py --local-bin "$PG_BIN" \
  --prior-binary "$PRIOR" \
  --inventory docs/corpus/typed-coverage-v0.37/2026-12-27-query-analysis/literal-contexts.tsv \
  --index .lake/literal-contexts.tsv --deferred .lake/literal-contexts-deferred.tsv \
  --stages .lake/literal-contexts-stages.tsv --changes .lake/literal-contexts-changes.tsv \
  --report-json .lake/literal-contexts.json
python3 scripts/index_open_literal_contexts.py --replay-dir .lake --report-json .lake/open-statements.json
```
