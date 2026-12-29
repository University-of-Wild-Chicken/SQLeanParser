# PostgreSQL 16.15 routine entry and catalog commands

The [frozen survey](literal-contexts.tsv) contains 11,026 typed statement
occurrences in 8,891 scripts accepted by the PostgreSQL raw parser. Of
[160 previously open occurrences](../2026-12-27-relation-commands/open-statements.json),
**81 now have no outstanding checks** in either starting catalog.
One more has a static body judgment and still needs invocation arguments.
The [remaining 79](open-statements.json) consist of 78 caller-dependent
occurrences and one subscription.

## Decisions by stage

| Starting catalog | Statement valid | Invalid | Open | Body valid | Invalid | Open |
|---|---:|---:|---:|---:|---:|---:|
| Fresh database | 4,603 | 6,422 | 1 | 150 | 35 | 0 |
| Explicit empty table list | 5,178 | 5,847 | 1 | 123 | 28 | 0 |

The statement counts use all 11,026 occurrences. The body counts use only
the independent body judgments present in each profile. Each statement
starts from the same snapshot. A compact table list can receive a conditional
answer under the reported assumptions about PostgreSQL 16.15, the actor,
search path, installed objects and session state. An explicit application
catalog can instead supply different bindings. A valid judgment applies
at its stated stage and does not guarantee execution.

The [change list](literal-contexts-changes.tsv) records 121 new statement
decisions, 16 new body decisions and two new invocation requirements for
the same dynamic function, one per profile. No earlier decision was
reversed. The replay checks the original source span, AST and canonical SQL.

| Check | Occurrences reviewed | New fresh decisions | New explicit decisions | Direct CLI checks |
|---|---:|---:|---:|---:|
| [Conversions, routines and handlers](stock-callable-analysis.json) | 16 | 13 | 14 | 108 |
| [Databases, collations and settings](stock-locale-analysis.json) | 19 | 14 | 13 | 152 |
| [Namespace changes and definitions](stock-namespace-analysis.json) | 14 | 11 | 14 | 168 |
| [Routine entry and CALL](stock-routine-entry.json) | 9 | 9 | 9 | 72 |
| [Configuration and C declarations](stock-resource-analysis.json) | 2 | 2 | 2 | 16 |
| [COPY](stock-channel-analysis.json) | 9 | 4 | 9 | 72 |
| [CREATE TABLE AS and EXPLAIN](stock-destination-analysis.json) | 6 | 6 | 6 | 72 |
| [Logical replication](stock-publisher-analysis.json) | 8 | 4 | 7 | 44 |
| **Total** | **83** | **63** | **74** | **704** |

The eight comparisons exercise both spellings and the public contract
and checked modes. They also preserve the earlier results under a richer
test schema. A native comparison uses a disposable private PostgreSQL
cluster. The exact scope differs for external operations as described below.

## Registration, compilation and invocation

[Routine entry](../../../../SQLean/InitialCatalog/RoutineEntry.lean)
retains the registration verdict separately from a body check. For
example, a missing parameter type produces `42704` before the PL/pgSQL
validator installs argument aliases. Supplying that type as an integer
domain can reveal the duplicate name `$1` and produce `42P13`. A
different function returning NULL succeeds with a nullable integer domain.

Two temporary functions catch `42883` in an exception block and return
the SQLSTATE as text. The check requires an empty temporary namespace
apart from the installed function. A recursive call, a different handler
or a supplied helper changes those premises. Event trigger loops use the
stock output descriptors. A guard on a dropped object's type can raise
`P0001`. Calling `pg_typeof` on the internal command field is supported
without converting the field itself to text.

The dynamic inspection function prepares a query and creates a temporary
view from it. Its static check verifies the frame and command prefixes.
The [invocation tests](../../../../scripts/check_collation_inspection_cli.py)
check supplied query and path arguments, including duplicate output names
and a missing source relation. The original text supplies neither argument.

## What remains

The [stage index](literal-contexts-stages.tsv) has 146 outstanding
invocation judgments over 78 occurrences. The fresh profile contributes
77 and the explicit profile contributes 69. The [contract export](invocation-contracts.json)
retains each exact set of conditions and obligations. Join to the
[open statement index](open-statements.json) on `sqlSha256` and `ordinal`.

| Caller evidence still needed | Occurrences |
|---|---:|
| Dynamic SQL text and any companion arguments | 40 |
| Concrete polymorphic input types or caller result shape | 29 |
| Named argument type bindings | 6 |
| PL/pgSQL row or result descriptors | 2 |
| Local domain binding for an anonymous block | 1 |

The sole [open statement](literal-contexts-deferred.tsv) is a subscription
that permits publisher contact. Its outcome depends on the local catalog,
publisher and slot state. The detached subscription tests use `connect=false`.
They check local registration without a publisher connection. Five external
COPY projections check descriptors, options and assumed channel privileges.
The tests use internal query metadata and protocol output, without executing
the requested programs or writing the requested files.

These results quantify the fixed survey. They leave universal grammar
equivalence and complete static validity for arbitrary catalogs open.

## Reproduction

The [verification record](verification.json) identifies the parser binaries,
Lean and Python sources, and reports. Set `PG_BIN` to the pinned PostgreSQL
16.15 binary directory and `PRIOR` to the previous parser. Use the repository
root and the CI Python environment.

```bash
for group in callable_analysis locale_analysis namespace_analysis routine_entry \
             resource_analysis channel_analysis destination_analysis publisher_analysis
do
  python3 "scripts/check_stock_${group}_cli.py" --local-bin "$PG_BIN" \
    --report-json ".lake/stock-${group//_/-}.json"
done
python3 scripts/audit_cli_literal_contexts.py --local-bin "$PG_BIN" \
  --prior-binary "$PRIOR" \
  --inventory docs/corpus/typed-coverage-v0.37/2026-12-27-relation-commands/literal-contexts.tsv \
  --index .lake/literal-contexts.tsv --deferred .lake/literal-contexts-deferred.tsv \
  --stages .lake/literal-contexts-stages.tsv --changes .lake/literal-contexts-changes.tsv \
  --report-json .lake/literal-contexts.json
python3 scripts/index_open_literal_contexts.py --replay-dir .lake \
  --report-json .lake/open-statements.json --invocations-json .lake/invocation-contracts.json
```
