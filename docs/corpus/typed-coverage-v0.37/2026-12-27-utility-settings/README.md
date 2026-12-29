# PostgreSQL 16.15 utility statements and numeric settings

The checker now decides **77 previously unsupported SQL inputs** with
`{"tables":[]}`. Of those same inputs, 28 also gained a decision in the
fresh database. The [comparison](utility-coverage.json) counts each SQL
text once, even if several test drivers use it. The [index](utility-coverage.tsv)
gives both spellings, the typed tree hash, the earlier diagnostic and the
new result for every profile and input.

| Profile | Inputs | Previously open | Newly valid | Newly invalid | Total valid | Total invalid | Still open |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Fresh PostgreSQL 16.15 | 169 | 32 | 26 | 2 | 79 | 86 | 4 |
| Explicit empty table list | 169 | 81 | 52 | 25 | 80 | 85 | 4 |

All 169 already parsed. Their typed trees and canonical renderings are
unchanged, as are the complete static reports of every previously
decided input. The two rows are independent evaluations. The fresh
database starts with stock objects and the bootstrap superuser. The
empty table list can also support conditional transitions whose premises
appear in `externalConditions`. For example, a supplied enum transition
can require an existing type that the fresh cluster lacks. A rejection
can establish an impossible command even when its first error depends
on which catalog facts are supplied.

## What the checks establish

* The [66 utility pairs](initial-utility-environment.json) now have
  decisions in both profiles. In the explicit profile, 23 are valid and
  43 invalid. The driver executes 34 local and 4 extension pairs under
  rollback. It checks 18 library and tablespace cases against inventory
  assumptions and 10 transfer cases using client streams. It never runs
  a server program, writes a COPY file, loads a library or creates a tablespace.
* The [namespace checks](initial-utility-namespace.json) distinguish an
  absent schema from the database default collation, resolve owners
  before a same-tablespace move, and check base types, typmods, array
  links and name collisions for plain domains in `pg_catalog`. A domain
  with a default or a check constraint needs additional evidence.
* The [destination checks](initial-utility-destinations.json) cover
  missing view namespaces, plan-only EXPLAIN on CREATE TABLE AS, and
  zero-column COPY queries. A COPY success describes columns, format
  and channel permission under the stated assumptions. PostgreSQL ran
  only the six reviewed STDOUT equivalents. The Lean proof transfers
  the column and format certificate without claiming that a filesystem
  or program will accept the output.
* The [role and installation checks](initial-utility-state.json) distinguish
  missing stop lists, invalid expiration timestamps, literal values stored
  by ALTER ROLE, and an update to the already installed PL/pgSQL version.
  The latter leaves the catalog unchanged. The [47 text-search pairs](initial-search-methods.json)
  also test numeric ACCEPT normalization and errors in options and
  configuration lookups.
* The [settings checks](initial-isolation-settings.json) include 28
  rounding cases. PostgreSQL accepted 25 and rejected three. One of
  those rejections was already decided. Timeouts round first to the
  next smaller unit and then to milliseconds. Planner costs use a
  binary64 conversion followed by six significant decimal digits.
  The same arithmetic is shared with routine options and has no Lean imports.
  A separate [numeric test grid](../../../../scripts/check_initial_isolation_settings_cli.py)
  runs 835 assignments under rollback. PostgreSQL accepted 630 and returned
  SQLSTATE 22023 for 205. Both profiles matched the observed displays or
  errors. Those generated inputs are outside the 169-case comparison.

The four open controls are `SET deadlock_timeout = '0x10ms'`,
`SET cpu_tuple_cost = '0x1p-5'`, `SET seq_page_cost = '1e-301'` and
`SET random_page_cost = '1e301'`. PostgreSQL accepts all four.
The current decimal reader bounds numerator and denominator at
10 raised to the power 300. It does not implement hexadecimal input.
The 169 selected inputs measure these rules only. SQL and PL/pgSQL
invocation coverage is tracked separately from statement registration.

## Reproduction

The [verification record](verification.json) ties the checks to the exact
executables, sources and PostgreSQL build. Run the integration commands
in [CI](../../../../.github/workflows/ci.yml) for the native checks.
The [comparison driver](../../../../scripts/audit_initial_utility_coverage.py)
only invokes the parser. It accepts an optional earlier binary to produce
the before columns.

```sh
python3 scripts/audit_initial_utility_coverage.py \
  --binary .lake/build/bin/sqlean --prior-binary "$PRIOR_BINARY" \
  --report-json .lake/utility-coverage.json --index .lake/utility-coverage.tsv
```

The [vendored comparison](supplied-statements.json) separately checks
the 37,385 distinct statements accepted by PostgreSQL in the 286-file
upstream replay. It retains the previous decision digest.
