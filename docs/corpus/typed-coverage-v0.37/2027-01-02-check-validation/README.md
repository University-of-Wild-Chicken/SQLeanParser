# Validating stored integer CHECK constraints

The [upstream example](../../../../fixtures/statement_families/sources/postgres/src/test/regress/sql/alter_table.sql#L388)
adds a constraint requiring `b > 10` to a table with values 10 and 20.
Immediate ADD fails. ADD NOT VALID succeeds. The first VALIDATE fails
with `23514`. After deleting the row with 10, the same VALIDATE
succeeds. Repeating it leaves the catalog unchanged.

The [driver](../../../../scripts/check_validate_int4_cli.py) uses
the table and two inserts from lines 341, 354 and 355. It isolates
the CHECK sequence on lines 388–393 from the intervening foreign
key and other changes. It reads the expression, attribute number,
physical type and operator from PostgreSQL. Where the checker emits
a successor, the next step consumes it. The intervening DELETE
refreshes the supplied column values.

## Evidence required

The optional [expression inventory](../../../relation-alter-prerequisites.md#validating-a-stored-check)
identifies each constraint on its own table. The provider supplies
the complete bound expression and the complete projected column.
The [Lean rule](../../../../SQLean/RelationAlterContract/Spec.lean)
uses the same scan for ADD and VALIDATE. The success and failure
proofs characterize the absence or presence of a false comparison.
A NULL comparison cannot witness a violation. The
[rename proof](../../../../SQLean/RelationAlterContract/ConstraintRename.lean)
keeps the operator, operands and physical column binding. DROP removes
the link before any reuse of the constraint name.

## Results

The [comparison](validate-int4.json) covers 80 statement and metadata
pairs. It includes 28 native transitions in both spellings and four
additional column probes. Fourteen transitions validate a populated
table with a previously unvalidated local CHECK. With the expression
and complete column, nine succeed and five raise `23514`. The same
14 validations still defer when only the old projection is supplied.

The prior executable rejected the new input field. Its responses
to that metadata were environment errors. The 49 changed reports
also include state transport and controls for incomplete inputs.
Only the 14 populated scans above measure the new validation cases.
The [572-statement replay](nonselect.json) supplies neither stored
CHECK definitions nor complete values. Its counts stay unchanged.

All 44 [integration checks](verification.json) passed before cleanup.
The relation-alteration driver imports a Lean test module. After
rebuilding that module, its 280 PostgreSQL outcomes and 160 Lean
refutations matched the original run. After the second cleanup, all
nine executable-only repeats passed and their seven JSON reports
matched byte for byte. The final scan found no Lean intermediates.
