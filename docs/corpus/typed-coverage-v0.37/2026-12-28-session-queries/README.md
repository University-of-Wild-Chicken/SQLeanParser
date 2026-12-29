# PostgreSQL 16.15 session queries and routine registration

The parser now types the [five session queries](../2026-12-28-invocation-bindings/additional-open.json)
left open in the previous survey. It also validates 24 previously deferred
PL/pgSQL registrations using the supplied catalog and caller information.
All [145 caller judgments](supplied-invocations.json) stay the same, including
five failed calls whose declarations now pass validation.

## Session queries

The shortest example projects two session functions together. From the
repository root, run this after building `sqlean`.

```sh
.lake/build/bin/sqlean --assurance contract <<'SQL'
SELECT pg_my_temp_schema(), current_schemas(true)
SQL
```

| Output name | PostgreSQL type | Type OID | Collation |
|---|---|---|---|
| `pg_my_temp_schema` | `oid` | 26 | None |
| `current_schemas` | `name[]` | 1003 | `C` |

The other four queries each return a Boolean. They combine the same session
functions with tests on settings, catalog rows or privileges. For example,
one asks whether `pg_has_role('pg_write_server_files','USAGE')` holds
alongside other conditions. The [session query rule](../../../../SQLean/InitialCatalog/SessionQueries.lean)
checks the expression types and the descriptors of independent subqueries.
The outer query has no input relations. The result leaves the actual search
path, privileges, settings and truth of the predicates to the session.

The [focused comparison](session-queries.json) covers 44 source and
canonical pairs. It checks PostgreSQL Parse and Describe without executing
the queries. In each of the fresh and explicit empty catalog profiles,
34 pairs gained a decision, including the five original queries. Of those
34, 27 pass, five fail function lookup with `42883` and two fail with
`42P10` because a sort position lies outside the target list. For example,
`SELECT pg_my_temp_schema(), current_schemas(1)` fails lookup. Adding
`ORDER BY 3` to the two-column example above fails the position check.
The driver performs 272 checks across the two assurance levels. It preserves
128 prior reports, including every case with a supplied raw variable.
PostgreSQL Describe omits collation identities. For three query pairs,
the driver reads temporary view attributes to check the `C` collation
of a scalar subquery with explicit `COLLATE`, a catalog name cast to
text and `current_setting(current_user, true)`.

## Registration and first use

Each row in the [paired comparison](supplied-invocations.json) combines
one [statement occurrence](open-statements.json) with one supplied schema.
Join the two reports on `sqlSha256` and `ordinal`. Source and canonical
spellings count once. The prior executable reported `plpgsql.creation_catalog`
in 24 contexts. Each now has a valid creation judgment and the same
invocation evidence as before.

| Family | Occurrences | Contexts | New registrations | Valid calls or blocks | Invalid calls or blocks |
|---|---|---|---|---|---|
| Dynamic command | 40 | 92 | 0 | 91 | 1 |
| [Polymorphic routine](registry-registration.json) | 29 | 29 | 1 | 28 | 1 |
| [Domain](domain-registration.json) | 6 | 20 | 19 | 17 | 3 |
| [Table or composite](row-registration.json) | 3 | 4 | 4 | 2 | 2 |
| **Total** | **78** | **145** | **24** | **138** | **7** |

The CLI reports a separate registration in 116 contexts. All 116 are
valid. The remaining 29 contexts have no separate creation judgment.
The registration checks assume the stock PostgreSQL 16.15 PL/pgSQL
validator with `check_function_bodies` enabled. The drivers compare both
spellings in isolated databases and roll back the test installations.

* [Registry registration](../../../../SQLean/PLpgSQL/RegistryRegistration.lean)
  checks the submitted definition and the single stored candidate for
  `SELECT emit(3)`. The driver also tests nine other callers. For the
  strict function, `SELECT emit(NULL::int)` skips the body and returns
  null. An untyped null gives `42804` and two arguments give `42883`.
  A type vector alone cannot establish registration.
* [Domain registration](../../../../SQLean/PLpgSQL/DomainRegistration.lean)
  uses one existing public domain and its automatic array. The 19 contexts
  cover five declaration occurrences, including two occurrences of
  `myinteq`. With the integer domain check `VALUE > 0`, `target_count`
  accepts 11 as input but assigning a row count of zero fails with
  `23514`. For the smallint domain, `adjust` overflows at assignment for
  −32765 and at return for −32762. Both give `22003`. The twentieth
  domain context is an inline `DO` block.
* [Row registration](../../../../SQLean/PLpgSQL/RowRegistration.lean)
  uses one visible public table or standalone composite with its ordered
  fields. `SELECT public.rate(ROW(12,3)::measurement)` returns 4. A zero
  divisor gives `22012`. The table scan in `other_conflict` encounters
  an ambiguous `left_key` and gives `42702`. The standalone composite
  returned by `other_pair` contains 9 and `λ`.

The domain and row drivers also check that the declarations fail with
`42704` when the required type is absent. Their reports use symbolic
identities for the supplied types. They assume the types already exist.

## Fixed inventories

The [separate inventory](additional-literals.tsv) contains 135 strings
disjoint from the [main inventory](literal-contexts.tsv) by script digest.
PostgreSQL accepted 104 single statements. The [five changes](additional-literals-changes.tsv)
are valid in both starting catalogs. The main inventory contains 11,455
strings. PostgreSQL accepted 8,891 scripts with 11,026 statements.
The public parser typed every accepted statement in both samples.

| Inventory | Starting catalog | Valid statements | Invalid statements | Open statements |
|---|---|---|---|---|
| [Main](literal-contexts.json) | Fresh database | 4,604 | 6,422 | 0 |
| Main | Explicit empty table list | 5,179 | 5,847 | 0 |
| [Additional](additional-literals.json) | Fresh database | 47 | 57 | 0 |
| Additional | Explicit empty table list | 35 | 69 | 0 |

These are outer statement judgments. The [146 conditional invocation checks](invocation-contracts.json)
remain attached to 78 occurrences when caller information is absent.
There are 77 checks in the fresh profile and 69 in the explicit profile.
The supplied results cover the recorded inputs. Other callers, overloaded
registries and additional catalog objects can require different evidence.

## Newly collected test inputs

The [new driver strings](session-literals.tsv) add 41 distinct texts
outside both frozen inventories. PostgreSQL accepts 37, all with typed
trees. The [comparison](session-literals-changes.tsv) records 20 new
decisions in each starting catalog, 15 valid and five invalid. Some also
appear in the focused comparison above, so the improvements overlap.

| Starting catalog | Valid | Invalid | Open |
|---|---|---|---|
| Fresh database | 22 | 13 | 2 |
| Explicit empty table list | 19 | 17 | 1 |

The [open cases](session-open.json) are `current_schemas($1)` alongside
`pg_my_temp_schema()` in both profiles and a domain metadata query in
the fresh profile. The latter contains a Python `%s` placeholder. The
scan checks the exact literal without binding the template. Its explicit
empty catalog result is a relation lookup error.

## Reproduce the comparison

Use the pinned PostgreSQL 16.15 installation, its server headers and the
project Python dependencies. Set `PG_BIN` to its binary directory and
`PRIOR` to the executable from the [preceding replay](../2026-12-28-invocation-bindings/README.md).
The [verification manifest](verification.json) records the executable
hashes. Omit `--prior-binary` and `--changes` for a current-only replay.

```bash
dir=docs/corpus/typed-coverage-v0.37/2026-12-28-session-queries
for group in session_queries domain_registration registry_registration row_registration; do
  python3 "scripts/check_${group}_cli.py" --local-bin "$PG_BIN" \
    --report-json ".lake/${group//_/-}.json"
done
python3 scripts/audit_supplied_invocations.py --prior-binary "$PRIOR" \
  --report-json .lake/supplied-invocations.json
for sample in literal-contexts additional-literals session-literals; do
  python3 scripts/audit_cli_literal_contexts.py --local-bin "$PG_BIN" \
    --inventory "$dir/$sample.tsv" --prior-binary "$PRIOR" \
    --index ".lake/$sample.tsv" --deferred ".lake/$sample-deferred.tsv" \
    --stages ".lake/$sample-stages.tsv" --changes ".lake/$sample-changes.tsv" \
    --report-json ".lake/$sample.json"
done
python3 scripts/index_open_literal_contexts.py --replay-dir .lake \
  --report-json .lake/open-statements.json --invocations-json .lake/invocation-contracts.json
```
