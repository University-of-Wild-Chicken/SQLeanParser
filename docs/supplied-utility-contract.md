# Utility commands with a table catalog

The profile `sqlean-pg16-utility-options-v0.1` applies to explicit JSON snapshots with the single field `tables`. A snapshot such as `{"tables":[]}` supplies no information about other catalogs. The checker validates the table environment and requires the ordinary PostgreSQL 16.15 permission, namespace and execution assumptions listed in each report.

## What is checked

| Typed command | Evidence |
| --- | --- |
| `SHOW ALL` | Three text columns named `name`, `setting` and `description` |
| `SHOW` of a stock setting | One text column with the PostgreSQL display name, including `DateStyle`, `IntervalStyle` and `TimeZone` |
| `SET NAMES` | An invalid ASCII encoding name after applying the stock alias rules |
| `SET TIME ZONE INTERVAL` | A malformed word with a numeric suffix in supported hour, minute and default ranges. PostgreSQL checks overflow of the trailing numeric field before rejecting the word |
| `CLUSTER` and `REINDEX` | A bad flag or Boolean value before a target lookup |
| `CREATE SEQUENCE` | Duplicate attributes, parameter bounds, bigint overflow for a single option and the invalid type `text` before target creation |
| Text search definitions | A missing dictionary template or an unknown first configuration attribute |
| `CREATE AGGREGATE` | Missing state type when every supplied attribute is ignored, in the legacy or zero-input form |
| `CREATE FOREIGN TABLE` | Unsupported leading `LIKE` without an existence guard |

The SHOW contract reports column types and names. It leaves setting values and the complete registry external. The existing three planner-switch judgments can still report their Boolean values under their own assumptions. A preceding REINDEX tablespace lookup, optional setting names, `RESET ALL` and existence guards which can bypass validation require additional evidence. An absent relation in the snapshot cannot establish absence of a type, a routine or an extension.

## SQL routines

A quoted SQL body can consist of one supported utility, optionally preceded by `SHOW ALL` commands. A scalar SQL function needs a final result query. The validator can therefore reject its definition with `42P13` even when invocation of the final command would encounter a different error. A procedure or void function executes the utility at invocation. For example, a quoted `SET NAMES 'bogus_8'` can pass validation and then fail with `22023` on the call. An unquoted `BEGIN ATOMIC` body rejects the same utility at definition with `0A000`.

The body judgment uses `stage` equal to `sql-body`, a one-based `utilityStatement` and, on failure, `failurePhase` equal to `validation` or `invocation`. A generic quoted language declaration still requires the creation catalog. Its outer diagnostic `language_routine.catalog` remains unsupported and the conditional body judgment appears under `staticContract`. No registry entry or session state is emitted.

## Verification

`scripts/check_supplied_utility_cli.py` compares both SQL spellings and assurance tiers with a disposable PostgreSQL 16.15 instance. It repeats the probes with a table, search objects and a function sharing the target name. Only rejected maintenance options are exercised, and all work runs in rollback-only transactions. `scripts/check_initial_setting_domains_cli.py` also compares descriptors for the build-independent parameter inventory and the two legacy aliases against native Parse/Describe.
