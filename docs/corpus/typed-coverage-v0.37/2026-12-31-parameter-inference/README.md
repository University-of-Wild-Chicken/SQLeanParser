# Prepared statements and SQL composite arguments on PostgreSQL 16.15

The [non-SELECT replay](nonselect.json) compares the same 572 inputs
with the [previous checkpoint](../2026-12-31-row-and-cursor-bodies/nonselect.json).
Each statement mentions at least one of the
[nine supplied table names](../2026-12-29-installed-targets/pending-tables.json).
Each run starts without prepared statements or cursor state.

| Catalog | Prior decisions | New valid | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: | ---: | ---: |
| Nine tables | 404 | 5 | 322 | 87 | 163 |
| Nine tables and an empty public routine registry | 425 | 7 | 322 | 110 | 140 |

The five new prepared statements account for all remaining PREPARE
deferrals in this population. The two SQL functions already passed
with tables alone. The following indices identify the original statements
in the filtered population, starting at zero.

| Index | Upstream SQL | New evidence |
| ---: | --- | --- |
| 155 | `join.sql`, line 916 | Correlated EXISTS inside a LEFT JOIN condition and a count over the joined rows |
| 188 | `join.sql`, line 1610 | SQL argument `t` of type `onek` supplies field `unique2` |
| 401 | `prepare.sql`, line 69 | Comparisons bind parameters to integer and name |
| 402 | `prepare.sql`, line 75 | UPDATE assigns the second parameter and tests the first |
| 404 | `rangefuncs.sql`, line 764 | SQL argument `t` of type `int8_tbl` supplies field `q2` |
| 453 | `select_parallel.sql`, line 102 | Count of non-null values after a parameterized filter |
| 571 | `write_parallel.sql`, line 38 | The scalar projection and grouping key both use `length(stringu1)` |

## Inferring and checking saved input types

The [elaboration rule](../../../../SQLean/PreparedContract/Report.lean)
collects numbered parameters from simple column equalities joined by AND
and from direct UPDATE assignments. It requires one visible table and
one matching column per use. Identical repeated uses share a slot.
The proof `Signature.binding_iff` relates every collected type to its
one-based position in the inferred signature. A gap or two different
types for the same slot prevents this derivation. PostgreSQL can resolve
some mixed uses according to traversal order, so the checker defers them.

The [native replay](inferred-prepare.json) checks 14 inferred statements
over the nine tables, three more on an auxiliary table, one written
signature and ten controls. For both regression statements, PostgreSQL
reported OIDs 23 and 19. Changing the slot numbers reversed the OIDs.
On a varchar column, an equality binds a text input while assignment
binds a varchar input. The driver checks the server's parameter and result
descriptors, executes the plans, and verifies the duplicate, arity and
missing-plan diagnostics. Loading a saved plan requires re-deriving its
signature and result columns from its SQL and current catalog.

## Prepared aggregates and grouping

The [stored plan rules](../../../../SQLean/PreparedContract/Spec.lean)
cover table aggregates, scalar projections matching their grouping keys,
and direct aggregate targets over a two-table join with EXISTS in ON.
The join predicate sees the two input namespaces before the join adds
NULLs. Aggregate arguments see the resulting joined row. A supplied
user routine can change overload resolution. The additional rules require
stock lookup, including when a saved statement is loaded.

The [aggregate replay](prepared-aggregates.json) covers three upstream
statements, three variants, an ordinary query and four deferred controls.
The LEFT JOIN counts five rows when its Boolean input is true and four
when false or NULL. With the same data the inner join counts four and
zero for true and false. Public overloads of `count(integer)` and
`length(name)` both give a text descriptor on PostgreSQL. SQLean
withholds the stock judgment for those definitions and their saved plans.

## Composite fields in SQL bodies

The [field projection replay](supplied-sql-arguments.json) exercises
11 SQL functions with both unqualified and explicitly public table
descriptors. PostgreSQL accepted eight and rejected three incompatible
result assignments with `42P13`. The driver checks field values and NULL
on invocation. Among 70 repeated catalog contexts, 22 acquire decisions
and the 48 earlier results remain unchanged. A body proof establishes
neither installation nor availability to a subsequent caller.

## Reproduction

The [workflow](../../../../.github/workflows/ci.yml) runs the three
paired checks against PostgreSQL 16.15. Each accepts an optional
`--prior-binary` for a direct comparison. The [Lean tests](../../../../Tests/StatementContract.lean)
exercise the public parser, including the transition from PREPARE to
EXECUTE and DEALLOCATE. `Checked.prepared?` exposes the original command,
the justification for its inferred types and the checked transition.

The [empty table replay](supplied-statements.json) separately tracks
37,385 accepted SQL inputs. The [verification record](verification.json)
identifies the binaries, tests and report hashes for this checkpoint.

The [destination replay](../../../../scripts/check_destination_sources_cli.py)
also pins the current printer separately from the historical baseline.
Five of its 249 upstream statements preserve commas in FROM lists.
All 249 static judgments matched across the two printers. For the five
changed forms, the source, historical print and current print all gave
the same PostgreSQL outcomes. Cases 94, 110 and 130 succeeded. Cases
211 and 215 reported a missing relation (`42P01`).

The rule, statistics, recursive query and table call drivers pin six
other comma-list renderings. The [session tests](../../../../scripts/check_sql_session_projection_cli.py)
check four existing stock registrations that previously expected a
deferral. Two calls fail on an unknown setting at statement one or two.
The other two check the value of `work_mem`. The [language tests](../../../../scripts/check_initial_language_creation_cli.py)
also check the projected shell type descriptor and three C registration
diagnostics against the initial catalog.
