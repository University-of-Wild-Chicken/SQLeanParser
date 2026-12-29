# PostgreSQL 16.15 supplied invocations

The parser now checks calls to dynamic PL/pgSQL routines using the supplied
SQL, resolves polymorphic calls through a single installed candidate and
checks additional domain assignments. The [paired comparison](supplied-invocations.json)
covers 145 supplied contexts across all [78 occurrences](open-statements.json)
that need caller information. It adds 141 decisions and preserves four.

## What changed for a caller

| Input family | Occurrences | Contexts | Newly decided | Valid | Invalid | Separate creation still open |
|---|---:|---:|---:|---:|---:|---:|
| [Dynamic command](command-invocation.json) | 40 | 92 | 92 | 91 | 1 | 0 |
| [Polymorphic routine](concrete-invocation.json) | 29 | 29 | 29 | 28 | 1 | 1 |
| [Domain](nominal-invocation.json) | 6 | 20 | 20 | 17 | 3 | 19 |
| [Row or composite](nominal-invocation.json) | 3 | 4 | 0 | 2 | 2 | 4 |
| **Total** | **78** | **145** | **141** | **138** | **7** | **24** |

The unit is one declaration occurrence and one supplied context. Source and
canonical reruns count once. A declaration can appear in several scripts
or have several useful inputs. Join the paired report to the [open index](open-statements.json)
on `sqlSha256` and `ordinal`. The recorded schema is the complete input for
that case. The comparison uses the body judgment when reported separately
and otherwise uses the statement judgment. Registration of an installed
routine is an independent question. An absent registration field means
the CLI did not report a separate creation judgment.

### Example

From the repository root, after building `sqlean`, run the following.

```sh
cat > .lake/example-command-call.json <<'JSON'
{"tables":[],"routineNamedCall":"CALL public.p('SELECT 3'::text)"}
JSON
.lake/build/bin/sqlean --schema .lake/example-command-call.json --assurance contract <<'SQL'
CREATE PROCEDURE p(q text) LANGUAGE plpgsql AS $$ BEGIN EXECUTE q; END $$;
SQL
```

The `commandInvocation` field shows the typed argument, selected procedure
and installation schema. Changing the argument to `NULL::text` keeps
`creationAssurance` valid and rejects the invocation with SQLSTATE `22004`.
Removing the call leaves the actual argument unknown.

* [Command invocation](../../../../SQLean/PLpgSQL/CommandInvocation.lean)
  checks the qualified name, routine kind, complete argument list and
  statement shape. It binds literal text and boolean values to the compiled
  program. A successful handler can catch a missing relation or duplicate
  view column. Four such calls retain the inner errors in `caughtCommand`.
* [Polymorphic lookup](../../../../SQLean/RoutineContract/ConcreteInvocation.lean)
  checks a matching singleton registry with a single user schema and
  implicit or explicit leading `pg_catalog`. The test calls give 28
  successful judgments and one missing relation, reported by PostgreSQL
  as `42P01`. Additional overloads and other search orders remain outside
  this rule.
* [Local and argument domains](../../../../SQLean/PLpgSQL/NominalInvocation.lean)
  distinguish checks on supplied values from checks on later assignments.
  A positive domain can accept an input and reject the initial row count
  of zero during `GET DIAGNOSTICS` with `23514`. Two smallint cases raise
  `22003` at assignment or return. The earlier row checks preserve an
  ambiguous name and a division by zero.

The three drivers run fixed inputs in private PostgreSQL 16.15 sessions
with rollback. The command driver compares 184 native calls, the
polymorphic driver compares 87, and the local type driver compares 48
routine or inline executions. These observations test concrete examples.
The static results remain subject to the assumptions in each report.

## Caller-free survey

The [fixed inventory](literal-contexts.tsv) contains 11,455 strings.
PostgreSQL accepted 8,891 scripts containing 11,026 statement occurrences.
The parser typed all 11,026. Each statement starts from its own snapshot.

| Starting catalog | Statement valid | Invalid | Open | Body valid | Invalid | Open |
|---|---:|---:|---:|---:|---:|---:|
| Fresh database | 4,604 | 6,422 | 0 | 150 | 35 | 0 |
| Explicit empty table list | 5,179 | 5,847 | 0 | 123 | 28 | 0 |

Body counts cover only separately reported body judgments in that profile.
The [two changes](literal-contexts-changes.tsv) since the [previous replay](../2026-12-28-routine-entry/README.md)
are the same subscription in the two starting catalogs.
[Local subscription admission](../../../../SQLean/InitialCatalog/PublisherEntry.lean)
checks names, authority, default options and the supported unquoted
connection keywords. The [publisher obligation](stock-publisher-entry.json)
remains required. No publisher was contacted, no witness credentials
were sent to PostgreSQL and no catalog successor is certified.

The [146 invocation checks](invocation-contracts.json) remain unchanged.
There are 77 in the fresh profile and 69 in the explicit profile. The
[separate stage index](literal-contexts-stages.tsv) distinguishes a
requirement attached to a body from one on the outer statement. Without a
caller, a conditional body judgment cannot settle an arbitrary invocation.

## Additional inputs

The [separate inventory](additional-literals.tsv) contains the 135 new
strings found by the same extraction rule in the current CLI drivers.
PostgreSQL accepted 104 single statements, all typed by the public parser.
The [fresh results](additional-literals.json) were 42 valid, 57 invalid
and five unsupported. The explicit empty catalog gave 30 valid, 69 invalid
and the same five unsupported. The [five queries](additional-open.json)
inspect session state, including the effective schema path and temporary
namespace. They defer at function signature checking. This sample is
disjoint from the frozen inventory by script digest.

The shortest open query is `SELECT pg_my_temp_schema(), current_schemas(true)`.
The two individual projections each check in both starting catalogs. A
joint projection must preserve the two PostgreSQL result types, `oid` and
`name[]`. Four longer queries also combine the two functions with catalog
conditions.

## Reproduce the comparison

Use the pinned PostgreSQL 16.15 installation, its server headers and the
project Python dependencies. Set `PG_BIN` to its binary directory and
`PRIOR` to the preceding executable if available. The prior binary hash
is recorded in the [verification manifest](verification.json).
Omit `--prior-binary` and `--changes` for a current-only replay.

```bash
dir=docs/corpus/typed-coverage-v0.37/2026-12-28-invocation-bindings
for group in stock_publisher_entry command_invocation concrete_invocation nominal_invocation; do
  python3 "scripts/check_${group}_cli.py" --local-bin "$PG_BIN" \
    --report-json ".lake/${group//_/-}.json"
done
python3 scripts/audit_supplied_invocations.py --prior-binary "$PRIOR" \
  --report-json .lake/supplied-invocations.json
for sample in literal-contexts additional-literals; do
  python3 scripts/audit_cli_literal_contexts.py --local-bin "$PG_BIN" \
    --inventory "$dir/$sample.tsv" --prior-binary "$PRIOR" \
    --index ".lake/$sample.tsv" --deferred ".lake/$sample-deferred.tsv" \
    --stages ".lake/$sample-stages.tsv" --changes ".lake/$sample-changes.tsv" \
    --report-json ".lake/$sample.json"
done
python3 scripts/index_open_literal_contexts.py --replay-dir .lake \
  --report-json .lake/open-statements.json --invocations-json .lake/invocation-contracts.json
```
