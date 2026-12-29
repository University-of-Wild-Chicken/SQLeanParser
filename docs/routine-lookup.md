# Procedure and routine references with partial signatures

An `objectOwners` snapshot records input argument OIDs in `pg_proc` rows.
A `renameState` can also supply the full lists, including output arguments.
For example, a procedure with one `OUT integer` argument has an empty
input signature. PostgreSQL 16.15 accepts its unmarked reference `p(integer)`
and rejects `p(IN integer)` with `42883` when no other overload matches.
Adding an input-only overload can make the unmarked reference ambiguous.

The [signature proof](../SQLean/RenameContract/Spec.lean) shows that
erasing the full lists can leave the lookup undecided. Every retained
decision has the same OID or SQLSTATE in every completion. Explicit modes
can settle the lookup using just inputs. An absent input type or an empty
set of visible candidates can settle it before full signatures matter.
A closed name is still necessary to infer absence.

The [address checker](../SQLean/CatalogObjectContract/Lookup.lean) uses
that proof for comments and extension members. A change of membership
also needs [dependency facts](object-dependencies.md). The
[schema checker](../SQLean/SchemaMoveContract/Partial.lean) applies it
to ordinary and explicitly written routine identities, including SETOF
and array bounds. The existing [namespace update](schema-relocation.md)
and [comment](address-lookup.md) proofs cover the resulting changes.

The [native comparison](../scripts/check_routine_lookup_cli.py) exercises
432 previously deferred commands over nine catalogs. PostgreSQL accepted
93 and rejected 339. Each case checks the SQLSTATE or resulting catalog
on the original and canonical SQL. Separate controls keep the type or
procedure name open and vary hidden signatures. In the earlier
[partial move comparison](partial-moves.md), four additional missing
routine lookups now return `42883`.

The [input order test](signature-order.md) also detects when the
possible full matches cannot alter a known lookup result.

## Extension destinations

The [extension placement checker](../SQLean/ExtensionContract/Placement.lean)
uses a single `extensionState` next to an empty table list. It resolves
the installed extension and the destination before checking CREATE,
ownership and membership. A destination schema belonging to the extension
prevents relocation with `55000`. A same-schema request can succeed before
the control file's relocatability flag matters.

The proof quantifies over all CREATE rights and membership bits compatible
with the registration. It also allows every result from a later physical
move. The checker gives a decision only when the result is independent of
those choices. The database CREATE bit and schema USAGE do not establish
CREATE on the schema. The `pg_temp` alias requires session-specific facts.

The [PostgreSQL 16.15 comparison](../scripts/check_extension_placement_cli.py)
uses three actors, three extension names and six destinations, both before
and after installing a private extension. Across 108 contexts the checker
confirms three unchanged catalogs and 102 rejections. The
[schema ACL test](extension-acl.md) settles five of the previous eight
open cases. Three remain open.
Four additional guards cover the temporary schema, a conflicting registration,
an unreported membership and duplicate installed rows.
