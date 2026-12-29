# Array transformations and JSON calls in PostgreSQL 16.15

The parser now resolves 2,247 previously unsupported judgments among
2,824 distinct SQL programs. PostgreSQL accepted 1,716 at the relevant
stage and rejected 531. The counts apply independently to the fresh
database profile and to an explicit schema with `{"tables":[]}`.
Source and canonical SQL produce the same decisions.

| Previously deferred check | Valid | Invalid | Total |
| --- | ---: | ---: | ---: |
| Statement, including SQL routines and DO | 1,236 | 397 | 1,633 |
| PL/pgSQL function or procedure body | 480 | 134 | 614 |
| **Per profile** | **1,716** | **531** | **2,247** |

The [paired replay](transitions.json) compares the previous executable
with the new one. It checks both spellings, the typed AST, the prior
deferral reason and every previously decided result. The remaining 577
programs keep their verdicts. Of those reports, 209 change evidence in
the fresh profile and 162 in the explicit profile. The three cohorts
below share 80 programs. The table above counts each source once.

* The [original 424 programs](array-json-bodies.json) now all pass,
  including 154 previously deferred checks. The driver verifies the
  six stock signatures, defaults and strictness against `pg_proc`.
* [Array transformations](array-transform-bodies.json) exercise 137
  expressions in eight contexts. The parser selects a common element
  type for `array_cat` and `array_replace` before coercing unknown
  values. It checks typed NULLs, integer widths, array dimensions and
  incompatible inputs. Three expressions pass static analysis and
  fail at execution. Two have incompatible array shapes (`2202E`).
  One requires equality on JSON elements (`42883`).
* [JSON transformations](json-transform-bodies.json) exercise 173
  expressions in the same contexts. `to_json` and `to_jsonb` require a
  determined argument type. `jsonb_insert` accepts three or four
  arguments and `jsonb_set_lax` accepts three through five. The
  explicit profile retains stock catalog conditions on 18 JSON
  conversions and 29 array queries.

The eight contexts are SELECT, a quoted SQL function, SQL RETURN,
a quoted SQL procedure, a SQL procedure with BEGIN ATOMIC, a PL/pgSQL
function, a PL/pgSQL procedure and DO. PostgreSQL prepares and describes
the SELECTs, registers routines, calls successfully registered routines
and runs DO in a temporary cluster. Registration can succeed before
PL/pgSQL prepares the embedded expression. The replay checks that
registration remains unchanged when a body receives a new verdict.

## Catalog and precision boundaries

[Overload checks](../../../../scripts/array_json_overloads.py) exercise
60 query contexts and 42 body contexts, including hidden definitions,
qualified calls and nested calls. A visible application function can
win over a stock polymorphic signature. The parser defers an unqualified
call when it cannot establish which declaration wins.

The [catalog comparison](catalog-comparison.json) and the
[11,026-statement replay](literal-contexts.json) retain their earlier
verdicts. The [reviewed SQL and report fingerprints](array-json-evidence.json)
and [literal changes](literal-contexts-changes.tsv) identify changes to
the evidence. Two JSON projections over non-null VALUES columns now
conservatively report `nullable=true`. Their output names and PostgreSQL
types still agree. The [additional inventory](additional-comparison.json)
retains all 5,323 reports in each profile.

In the vendored regressions, [18 fresh reports](vendored-evidence.json)
now use the SELECT rules directly. The [explicit replay](supplied-statements.json)
retains all 37,385 accepted-input results. Four [fresh replay receipts](reviewed-receipts.json)
also change proof evidence. These inventories overlap and have different
catalog assumptions.

## Remaining cases

A [separate 552-program screen](json-utilities.json) leaves 38 checks of
`jsonb_delete` open in each profile. PostgreSQL accepts 30 of those cases
and rejects eight with `42883`. An ordinary text array does not select
the variadic overload. Passing the same array with VARIADIC or listing
the keys separately succeeds. The screen records the SQL expression,
context, current reason and native SQLSTATE for every open case.
These numbers describe this sample only.

## Reproduction

The [verification record](verification.json) lists executable, driver
and report hashes, the PostgreSQL source revision and local test counts.
Use a stock PostgreSQL 16.15 installation with `PG_BIN` pointing to its
binary directory. The paired comparison also needs the prior parser
identified in the verification record.

```sh
python3 scripts/check_array_json_bodies_cli.py --local-bin "$PG_BIN"
python3 scripts/check_array_transform_bodies_cli.py --local-bin "$PG_BIN" --prior-binary "$PRIOR"
python3 scripts/check_json_transform_bodies_cli.py --local-bin "$PG_BIN" --prior-binary "$PRIOR"
python3 scripts/audit_array_json_transitions.py --prior-binary "$PRIOR" --report-json /tmp/array-json-transitions.json
python3 scripts/audit_json_utilities.py --local-bin "$PG_BIN"
```
