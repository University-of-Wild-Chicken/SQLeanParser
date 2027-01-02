# Installed PL/pgSQL plan filters

The [filter driver](../../../../scripts/check_installed_explain_filters_cli.py)
checks 15 queries from `explain.sql` and three from `memoize.sql`.
Each SELECT runs with only its required helper installed and with
all three installed. Each inventory appears with public-qualified
definitions and with the printer's definitions. That gives 72 previously
unsupported contexts. [Earlier reports](filters-before.json) and
[paired results](installed-explain-filters.json) cover 46 controls too.

The [Lean caller rule](../../../../SQLean/SuppliedExplainFilter.lean)
requires the actual text cursor loop, the Boolean-controlled loop
over a formatted command, or the JSONB accumulator. It resolves
a single public signature and reconstructs the literal passed to
`FOR ... IN EXECUTE`. The command passes through the grammar and
the typed parser. Its child gets a separate descriptor derivation,
including the lateral reference in the memoize query.

The outer SELECT and execution have different outcomes in one case.
PostgreSQL describes the result of `explain_filter` as text. Opening
its cursor with both ANALYZE and GENERIC_PLAN enabled raises `22023`.
The outer contract records that failure in
`explainFilter.executionSqlstate`. A missing table or unbound SQL
fragment does not justify a success under this profile. The driver
also checks that a helper named `_int8_tbl` cannot override an
implicit array conversion for an unknown literal. PostgreSQL
rejects the malformed array input with `22P02`.

## Inferred parameters

The [generic-plan driver](../../../../scripts/check_supplied_generic_explain_cli.py)
also tests the embedded SQL directly. In the query below, PostgreSQL
infers int4 for the only parameter from the column on the left of
the equality.

```sql
EXPLAIN (GENERIC_PLAN)
SELECT unique1 FROM tenk1 WHERE thousand = $1;
```

The [inference rule](../../../../SQLean/SuppliedGenericExplain.lean)
requires a single visible int4 column at that comparison and checks
the whole query with the inferred binding. It records OID 23 in
`inferredParameterOids`. Seven shapes run with the nine public
tables alone and with an explicitly empty public routine registry.
All 14 earlier `parameter_binding` rejections become valid.
The [prior](generic-before.json) and [paired](supplied-generic-explain.json)
reports also retain 42 controls. An explicit parameter environment
still takes precedence. Wider types, additional occurrences and
parameter gaps remain outside the inference rule.

These measurements apply to different inputs. The 72 installed
contexts describe the callers. The 14 corrections describe standalone
EXPLAIN statements. The table-only SELECT and non-SELECT cohorts
retain their original totals.

## Verification

All 102 integration checks passed, including the 16,940 installed-routine
cases and the 21,247-case static replay. After cleanup, all 24 repeat
checks passed. All 19 repeated JSON reports matched byte for byte.
The [verification record](verification.json) identifies both parser builds,
Lean trust inventory and check sources. The final scan found no Lean
intermediates.
