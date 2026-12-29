# PostgreSQL 16.15 parameters, catalog queries and PL/pgSQL calls

SQLean now constructs typed trees for **all 11,026 statement occurrences**
in the [literal survey](literal-contexts.json). The last syntax gap was
`SELECT $0::int`. PostgreSQL accepts its syntax and rejects the parameter
during analysis with SQLSTATE `42P02`. SQLean now makes that distinction.

Across both catalog profiles, **474 occurrences still have an open check**,
down from [694](../2026-12-27-statement-contexts/README.md). This number
counts each script and statement ordinal once. It includes unresolved
calls even when the body has a conditional derivation.

## Which checks changed

The [comparison](literal-contexts-changes.tsv) records each changed
stage, its old and new status and diagnostic, and the report hashes.
The two parsers ran on the same scripts. Every previously typed AST
and canonical spelling was preserved. Previously settled judgments
remained in place.

| Change | Distinct occurrences | Fresh judgments | Explicit judgments |
|---|---:|---:|---:|
| First typed tree and parameter rejection | 1 | 1 | 1 |
| Catalog queries | 219 | 217 | 69 |
| Inline execution in a fresh session | 2 | 2 | 2 |
| PL/pgSQL bodies under displayed arguments | 39 | 1 | 39 |

Of the 260 previously open occurrences that gained decisions, 220 now
have all reported checks settled. The 39 routines still require caller
inputs. One cursor block still needs a compilation judgment. The new
conditional body reports expose 40 additional open caller checks across
the two profiles.

### Parameter zero

The [expression specification](../../../../SQLean/SelectContract/ExpressionSpec.lean)
excludes slot zero from ordinary SQL parameter environments. An earlier
failure can take precedence. For example, PostgreSQL reports `42P01`
for a missing relation before it analyzes the target parameter.
The [parameter checks](zero-parameters.json) cover 36 source and canonical
pairs, four malformed inputs and 294 CLI assurance checks. They include
prepared statements, SQL functions, inline blocks and PL/pgSQL functions.

The [PL/pgSQL rule](../../../../SQLean/PLpgSQL/ZeroReturn.lean) checks
registration separately from the first call. For a function whose only
statement is `RETURN $0`, the test calls it with the integer 2. An ordinary
integer result has no such slot and the call fails with `42P02`. With a
matching `anyelement` or `anycompatible` argument and return type, the
initial polymorphic result variable holds NULL. The tests also cover a
local explicitly named `"$0"`.

### Catalog and session assumptions

The [catalog checker](../../../../SQLean/InitialCatalog/CatalogSelect.lean)
uses stock PostgreSQL 16.15 metadata when the earlier checker needs a
system catalog snapshot. It requires the default search path, unshadowed
built-ins and the stated initial catalog. The [native comparison](catalog-query-parameters.json)
checks the SQLSTATE or output names and type OIDs for all 286 new
profile judgments. It also checks 152 retained judgments and 219 reports
with an application table. Both spellings went through Parse and Describe
without executing the queries.

Of the 219 texts, 163 contain the literal client placeholder `%s`.
All 163 fail analysis when sent verbatim. For example, PostgreSQL can
read `=%s` as the operator `=%` followed by the identifier `s`. The
remaining 56 texts have 39 native successes and 17 errors. In the fresh
profile, 38 of those successes gained decisions and one was already
valid. In the explicit profile, 15 gained decisions. The other 24 retain
the earlier `relation_binding` rejection against a supplied empty table
list. A live server has system relations missing from that list. The
native agreement count covers newly decided cases only.

The [inline checks](../../../../scripts/check_inline_catalog_cli.py)
exercise both sides of two [session assumptions](../../../../SQLean/InitialCatalog/SessionExecution.lean).
With empty `application_name`, dynamic execution of the setting has no
command to run. Setting it to `SELECT absent_column` instead produces
`42703`. A rebound cursor name fails with `34000` when the named portal
does not exist. With that portal already open, the block consumes its row.

### Registration and invocation

The [invocation checks](plpgsql-invocation-context.json) cover 38
functions and one procedure. The [checker](../../../../SQLean/PLpgSQL/DynamicInvocationContext.lean)
reports the exact conditions for the command, including the catalog and
any required flag or prepared statement. PostgreSQL ran both spellings
with 83 concrete bindings. The procedure also raised `22004` on a NULL
command. The results do not establish behavior for arbitrary caller SQL.

## Remaining work

The [inventory](literal-contexts.tsv) contains 11,455 strings from 806
test drivers, including setup commands and unexpanded templates.
PostgreSQL's raw parser accepted 8,891 scripts, of which 695 contain
multiple statements. Each statement uses the same starting snapshot
without applying earlier commands. Fresh means no schema argument.
Explicit means `{"tables":[]}`. Additional conditions appear in the
individual contracts.

| Profile | Outer valid | Outer invalid | Outer open | Body valid | Body invalid | Body open |
|---|---:|---:|---:|---:|---:|---:|
| Fresh | 4,509 | 6,288 | 229 | 136 | 24 | 25 |
| Explicit | 5,029 | 5,659 | 338 | 108 | 18 | 17 |

The [statement and body index](literal-contexts-deferred.tsv) has 376
occurrences with open outer checks and 32 with open body checks.
Fourteen overlap, leaving 394 occurrences in 381 scripts.
The [additional stage index](literal-contexts-stages.tsv) has 156
unresolved inline compilation and invocation judgments on 86 occurrences.
Six overlap the first index, so the union is 474.

The [remaining query observations](remaining-queries.json) pair 134
of these occurrences with native results from a fresh PostgreSQL 16.15
cluster. Parse and Describe returned descriptors for 56 and errors for
78. Each canonical spelling matched its source. Of the 134, 82 need
decisions in both profiles, 12 only in the fresh profile and 40 only
in the explicit profile. The most common missing check is function
signature resolution, with 33 fresh and 36 explicit cases. All 134
remain in the open inventory. The survey does not measure completeness
over all PostgreSQL syntax or language bodies.

## Verification and reproduction

The [verification record](verification.json) identifies the local
executables, implementation files, tests and PostgreSQL revision.
Both the fresh and [explicit](supplied-statements.json) replays preserve
the 37,385 accepted upstream statements. The [fixed catalog](catalog-comparison.json),
[additional statements](additional-comparison.json) and [utility checks](utility-coverage.json)
preserve the earlier results on 2,801, 5,239 and 169 inputs respectively.
The inventories can overlap.

Run from the repository root with the built parser, the Python test
dependencies, `PG_BIN` pointing to PostgreSQL 16.15 and `PRIOR` pointing
to the previous executable identified in the verification record.

```sh
python3 scripts/audit_cli_literal_contexts.py --local-bin "$PG_BIN" \
  --prior-binary "$PRIOR" \
  --inventory docs/corpus/typed-coverage-v0.37/2026-12-27-statement-contexts/literal-contexts.tsv \
  --index .lake/literal-contexts.tsv --deferred .lake/literal-contexts-deferred.tsv \
  --stages .lake/literal-contexts-stages.tsv --changes .lake/literal-contexts-changes.tsv \
  --report-json .lake/literal-contexts.json
python3 scripts/check_zero_parameters_cli.py --local-bin "$PG_BIN" \
  --report-json .lake/zero-parameters.json
python3 scripts/check_catalog_query_parameters_cli.py --local-bin "$PG_BIN" \
  --report-json .lake/catalog-query-parameters.json
python3 scripts/check_plpgsql_invocation_context_cli.py --local-bin "$PG_BIN" \
  --report-json .lake/plpgsql-invocation-context.json
python3 scripts/audit_deferred_query_inputs.py --local-bin "$PG_BIN" \
  --report-json .lake/remaining-queries.json
```
