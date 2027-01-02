# Temporary sequence references

The [driver](../../../../scripts/check_supplied_sequence_plan_cli.py)
checks two ordered SELECTs and their non-executing EXPLAINs from
`limit.sql`, plus a SELECT from `subselect.sql` whose predicate
calls `nextval` after DISTINCT. The two temporary sequences belong
to the current session. The supplied public routine registry is
explicitly empty.

The [binding certificate](../../../../SQLean/SuppliedSequencePlan.lean)
resolves the simple name in the active physical temporary namespace
and verifies the stock signature `nextval(regclass)` (OID 1574,
argument 2205, result 20). It checks the output descriptor with the
call in its original position. The `sequenceRelation` field identifies
the object and `sequenceSite` distinguishes target from predicate.
Reading a descriptor cannot establish whether a value is available.

Each of the five statements is checked twice, with fresh counters
and with legal exhausted counters. The [prior replay](sequence-before.json)
deferred all ten contexts. The [paired replay](supplied-sequence-plan.json)
checks both snapshots with the same descriptors and preserves
33 controls, six invalid and 27 unsupported.

PostgreSQL 16.15 left both counters unchanged during description
and non-executing EXPLAIN. Running the SELECTs on the fresh fixture
consumed sequence values. The same executions with exhausted
counters raised `2200H`. A public `nextval(text)` overload changed
the projected type to int4 in a separate control. The rule requires
the supplied empty routine registry to exclude that ambiguity.

## Verification

All 108 integration checks passed, including the 16,940 installed-routine
cases and the 21,247-case static replay. After cleanup, all 26 repeat
checks passed. All 19 repeated JSON reports matched byte for byte.
The [verification record](verification.json) identifies both parser builds,
Lean trust inventory and check sources. The final scan found no Lean
intermediates.
