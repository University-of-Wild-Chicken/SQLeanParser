# Unmarked arguments in PostgreSQL routine references

The input OIDs in `pg_proc.proargtypes` occur in the same order in
`proallargtypes`. Output columns can intervene. They cannot reorder an
input, remove a repeated input or turn a scalar into an array. Aggregate
parameters are all inputs. Assume an inventory that faithfully records
the PostgreSQL catalog, including all overloads of each closed name.

For example, a procedure with inputs `(integer, integer[])` cannot
match an unmarked full list `(integer[], integer)`. An omitted output
between the two inputs could make `(integer, integer, integer[])`
match. Both possibilities are tested against PostgreSQL. A reference
to the input list itself is settled if the additional full lookup can
only return the same OID. A single wrong-kind full candidate also leaves
the input decision unchanged. Several candidates can conflict before
the kind test.

The [Lean proof](../SQLean/RenameContract/Spec.lean)
`combineFull_independent` shows that the possible rows include every
actual full match, in order, and that the second lookup cannot change
the selected row or its absence when the independence test holds.
The input-only registration keeps ambiguous references open.

The [PostgreSQL 16.15 comparison](../scripts/check_signature_order_cli.py)
replays comments, schema changes and extension membership edits under
ten catalogs. All 288 command and context pairs were deferred on
`1da6a2eb`. PostgreSQL accepted 76 and rejected 212. Successful
cases compare the relevant catalog change. The comparison also checks
the two possible outcomes of an unresolved interleaved output.
[Lean tests](../Tests/SignatureOrder.lean) cover argument order,
multiplicity and competition within one schema.
