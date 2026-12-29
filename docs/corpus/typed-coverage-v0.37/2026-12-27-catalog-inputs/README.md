# PostgreSQL 16.15 catalog inputs and PL/pgSQL entry

**568 of 816 previously deferred SQL texts now have decisions in both
catalog contexts.** The remaining 248 include 245 open with an explicit
empty table list and 18 in the fresh database, with 15 in common. This
sample measures static checks on already typed statements. It gives no
percentage for all possible PostgreSQL programs.

## How to read the counts

The [input index](inputs.tsv) pins 2,819 distinct candidate strings from
top-level constant collections in the initial-catalog test drivers. We
took SQL-looking literals, removed surrounding whitespace and one final
semicolon, and excluded interpolation markers, comments, escapes and
multi-statement strings outside a single dollar-quoted body. Seventy
drivers contributed at least one input. The 18 grammar rejections include
test fragments and are outside the static denominator. Selection used
the same strings for both builds. Driver and constant names locate the
literals without putting connection strings or credentials in the index.

| Context | Typed inputs | Previously open | Newly valid | Newly invalid | Total valid | Total invalid | Still open |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Fresh PostgreSQL 16.15 | 2,801 | 28 | 8 | 2 | 1,154 | 1,629 | 18 |
| Explicit `{"tables":[]}` | 2,801 | 802 | 194 | 363 | 1,032 | 1,524 | 245 |

The fresh profile assumes the stock cluster, bootstrap superuser and
default session. The explicit profile starts with an empty list of user
tables. A conditional judgment lists the additional catalog and session
facts it needs in `externalConditions`. Previously decided statement
reports, excluding the separate body field, stayed identical for each
spelling. The [comparison](catalog-comparison.json) records full report
digests. Its [index](catalog-comparison.tsv) covers each profile and text
that had a pending statement or body check in the earlier build.

| Separate body judgments | Bodies | Previously open | Newly valid | Newly invalid | Total valid | Total invalid | Still open |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Fresh | 27 | 3 | 0 | 3 | 11 | 16 | 0 |
| Explicit | 27 | 11 | 2 | 9 | 11 | 16 | 0 |

The 27 bodies belong to statements in the first table. A successful
creation can still fail on first use. A body that checks under a separate
domain installation does not make the original creation succeed.

## New decisions in the explicit profile

| Group | Valid | Invalid | What was checked |
| --- | ---: | ---: | --- |
| [Queries](initial-standalone-calls.json) | 139 | 282 | PostgreSQL Parse and Describe on 421 pairs, including result and parameter types or the first error |
| [Materialization](initial-standalone-destinations.json) | 32 | 75 | 22 destination descriptors, 9 symbolic populations, one source descriptor and 75 rejections |
| [Replication](../../../../scripts/check_initial_subscription_options_cli.py) | 19 | 6 | 3 disconnected catalog changes, 16 local admission plans, 4 publication index errors and 2 invalid slot names |
| [Settings](initial-isolation-settings.json) | 4 | 0 | Hexadecimal time and cost inputs and decimal costs with exponents of magnitude 301 |

* [Query evidence](../../../../SQLean/InitialCatalog/StandaloneCalls.lean)
  preserves the original diagnostic and all 108 existing static contracts.
  The [driver](../../../../scripts/check_initial_standalone_calls_cli.py)
  checks 1,684 direct assurance results and 842 richer-context controls.
  It does not execute SELECT expressions. The
  [literal controls](../../../../scripts/check_initial_contextual_literals_cli.py)
  also compare decimal strings on either side of the binary64 overflow
  and underflow midpoints and check that a target error precedes an
  unbound column in `WHERE`.
* The [destination driver](../../../../scripts/check_initial_standalone_destinations_cli.py)
  uses 91 pairs under rollback and 11 through description. Five additional
  pairs rely on an independently checked sibling differing only in the
  destination name. A descriptor or symbolic population is conditional
  evidence and supplies no reusable successor catalog.
* The [replication probes](../../../../scripts/check_initial_stock_actions_cli.py)
  never contact a publisher. Local admission stops at
  `publisher-connection` without a catalog successor. Transport,
  authentication, remote slots and synchronization remain external.
* Both contexts now decide [all 169 utility controls](utility-coverage.json).
  The [settings check](../../../../scripts/check_initial_isolation_settings_cli.py)
  also compares 835 earlier numeric assignments and 93 added boundaries.
  It checks SQLSTATE and displayed values, including hexadecimal exponents,
  exact subnormals and unit rounding. The rules still defer conversions
  outside their supported arithmetic and libc range assumptions.

## PL/pgSQL and SQL bodies

The [entry driver](../../../../scripts/check_initial_standalone_entry_cli.py)
covers the 11 explicit deferrals and one nested lookup outside the literal
sample. The [12 records](initial-standalone-entry.json) distinguish nine
first invocations, a rejected parameter alias, a missing type checked
under a separate domain installation, and a recursive function. For the
last case, PostgreSQL checked registration and self-binding only. The
[Lean proof](../../../../SQLean/PLpgSQL/StandaloneEntry.lean) assumes a
finite call budget, stack exhaustion as the first interruption and a
handler that misses SQLSTATE `54001`. It proves that the modeled call
cannot return normally. No recursive call ran on the server.

The independent source replay retains 434 SQL and 585 PL/pgSQL definitions.
Its population is separate from the 27 body judgments above. The
[verification record](verification.json) identifies the four executables,
source changes, PostgreSQL revision and driver results. The full upstream
replay still decides 37,385 native-accepted statements in both contexts.
The [explicit replay](supplied-statements.json) compares every decision
with the preceding executable.

## Remaining work and reproduction

The largest explicit groups are operator families (37), language routines
(30), object removal (29) and owner changes (18). The fresh profile still
defers six language routines, four operator-family changes, three operator
edits, three role changes and two callable definitions. All syntax and
rendering hashes matched the prior build. Three existing differences
between the original and rendered ASTs remain visible in
`differentRenderedAst`. Two quoted SQL functions retain the spelling of
the inner SQL. A range subtype changes from typed `character varying` to
keyword `varchar`. All three have stable canonical SQL and matching static
decisions. The comparison permits spelling changes in catalog fields that
store literal SQL, and compares the full reports for each spelling across
builds.

Run from the repository root with the previous executable in
`PRIOR_BINARY`. Omit `--prior-binary` for the current inventory. The
[audit](../../../../scripts/audit_initial_catalog_inputs.py) reads Python
syntax trees and invokes the typed CLI only. The three new integration
drivers are configured to run on private PostgreSQL 16.15 clusters in CI.

```sh
python3 scripts/audit_initial_catalog_inputs.py --prior-binary "$PRIOR_BINARY" \
  --report-json .lake/catalog-comparison.json --index .lake/catalog-comparison.tsv
python3 scripts/audit_initial_utility_coverage.py --prior-binary "$PRIOR_BINARY" \
  --report-json .lake/utility-coverage.json --index .lake/utility-coverage.tsv
```
