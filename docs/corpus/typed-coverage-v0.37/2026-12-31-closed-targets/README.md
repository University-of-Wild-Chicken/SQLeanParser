# Missing PostgreSQL 16.15 routine, rule and policy targets

Two previously deferred statements now have static rejections when
the nine supplied tables are accompanied by a complete, empty public
routine registry. Each statement sees the same initial snapshot.
Changes from earlier statements in its upstream script are absent.

| Upstream statement | Previously open question | Evidence in this snapshot |
| --- | --- | --- |
| `join.sql` line 1618, position 190 | Can `DROP FUNCTION f_field_select(t onek)` find the function? | `onek` resolves to a public row type. No routine has the requested name. PostgreSQL returns `42883`. |
| `rules.sql` line 1028, position 424 | Can rule `r7` attach to `rules_src`? | The table inventory excludes the event relation. The rule cannot be registered. |

The [non-SELECT replay](nonselect.json) checks every input against the
prior executable. Only the two positions above change. Both positions
are zero-based.

| Catalog, 572 statements each | Valid | Invalid | Deferred | Decisions |
| --- | ---: | ---: | ---: | ---: |
| Nine supplied tables | 349 | 89 | 134 | 438 |
| Tables and empty public registry, previous | 349 | 115 | 108 | 464 |
| Tables and empty public registry, current | 349 | 117 | 106 | 466 |

## What changes the outcome

The [routine lookup](../../../routine-drop-prerequisites.md#composite-input-types-with-an-empty-public-registry)
binds each argument type before using the empty registry. The label
`t` does not contribute to routine identity. In PostgreSQL, removing
the row type changes the error to `42704`. Installing the function
instead lets the DROP succeed. The driver checks that PostgreSQL
removes the intended function OID and that its first input uses
the table's composite type OID.

The [missing-target proof](../../../rule-policy-targets.md#supplied-tables-with-an-empty-public-routine-registry)
checks the relation that owns the rule. With `rules_src` present,
the action can still fail because `rules_log` is missing. The native
driver distinguishes these two `42P01` errors by relation name.
With both tables present it verifies the resulting entry in
`pg_rewrite`. Neither case licenses a missing event relation verdict.

## Verification

The [Lean API](../../../../SQLean/SuppliedTargets.lean) returns evidence
indexed by the supplied JSON and original SQL, including the grammar
derivation, reduction checks and typed statement. The
[40 Lean guards](../../../../Tests/SuppliedTargets.lean) cover the two
DROP representations, guards, input modes, visibility, multi-target
order and cases with insufficient catalog evidence.

The [driver](../../../../scripts/check_closed_targets_cli.py) checks
source and canonical SQL against PostgreSQL 16.15. The
[focused report](closed-targets.json) covers 81 contexts, 162 typed
reports and 324 direct calls across both assurance levels. The
associated native experiments check 64 outcomes, including the
alternative catalogs described above.

| Group | Cases | Current result |
| --- | ---: | --- |
| Missing routine | 12 | Invalid, `42883` |
| Missing rule or policy target | 5 | Invalid, same proof as tables alone |
| Missing routine with IF EXISTS | 3 | Valid, unchanged registry |
| Prior controls | 61 | All reports unchanged |

The driver separately checks 18 argument-limit cases in both SQL
spellings. These 36 native and typed comparisons cover 100 and 101
inputs for functions, procedures and routines. They include signatures
that PostgreSQL reaches only after skipping an earlier miss. Six
succeed, 12 report `42883` and 18 report `54023`.

The [empty catalog comparison](supplied-statements.json) checks
all 37,385 native-accepted inputs. The [verification record](verification.json)
identifies the binaries, integration drivers and replays.
