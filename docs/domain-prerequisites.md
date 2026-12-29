# Domain and composite declaration prerequisites

[Domain creation and alteration](domain-transitions.md) describes the additional judgments available with an explicit empty table list and the catalog assumptions they require.

The PostgreSQL 16.15 checks separate two questions. Can any catalog admit the declaration? Which error will this session see first? A supplied name inventory can answer the second question even if it lacks the metadata for a successful transition.

## What the evidence covers

The [domain specification](../SQLean/WrittenDomainContract/Spec.lean) records required checks in the order used by PostgreSQL. Collation precedes the default, and CHECK expressions come last. During an alteration, the target, owner and explicit CHECK name are checked before the stored expression. Within an expression, a cast target may need resolution before its argument. For example, an existing CHECK named `chk` gives `42710` for `ADD CONSTRAINT chk CHECK (DEFAULT::absent)`. With a free name, lookup of the missing cast type can give `42704`. Resolving the cast to an ordinary built-in type exposes the misplaced DEFAULT and gives `42601`.

`Transition.clear` proves that every successful domain edit passed the declaration checks. Its contrapositive rules out a successor in every domain inventory for disallowed keys, foreign keys, generated clauses, certain constraint attributes, misplaced DEFAULT, prohibited subqueries and column references. A stored expression can additionally carry the [independent expression-typing exclusion](../SQLean/DomainPrerequisites.lean) for a misplaced DEFAULT. PostgreSQL 16.15 reports `XX000` for the reviewed domain identity and generated-column forms when the target is free. These observations apply to this utility check on the pinned release.

A second proof recovers the ordered field names from every successful composite-field construction. Duplicate attribute names therefore exclude a successful composite creation even when name lookup or permissions would fail first.

The declarative and checked interfaces return `invalid` and `rejected` for the corresponding intrinsic defects. The `staticContract` records its target, action, required typed inventory, conditions and check order. A domain `clauseSqlstate` identifies the error *if evaluation reaches that clause*. When the inventory determines the first SQLSTATE, the diagnostic uses the `postgresql.` prefix. Declarations with unresolved registration requirements stay `unsupported` and retain their previous diagnostic.

## Which inventory to supply

* `domainState` provides the detailed type and array descriptors, ownership, casts, collations and stored domain cells. It also handles ordinary CREATE DOMAIN and ALTER DOMAIN syntax, including array dimensions.
* `typeDefinitionState` supplies effective schema privileges, owners, visible names and dependency facts for ordinary domains and isolated composites. Its closed names can establish earlier failures for stored domain clauses. Occupancy alone in `otherTypes` leaves the distinction between a shell and a defined type open.
* The compact composite projection supports single-dimension arrays of [supported unmodified scalars](type-definitions.md) when `builtinUsage` includes the scalar and its implicit array. For integer, those names are `int4` and `_int4`. Missing either fact leaves the check open. The projection records the array type, modifier, collation and dropped attribute slots. An integer-array domain needs the detailed `domainState` to preserve its dimensions.
* `tableNamespace` can resolve absence along a complete visible search path. It cannot by itself establish the ownership or expression semantics of an existing domain.

## Paired checks

Run `scripts/check_domain_production_pairs_cli.py` and `scripts/check_supplied_domain_prerequisites_cli.py` with Python and `--local-bin /path/to/postgresql/16/bin`. Each gate verifies the source and canonical SQL against a pinned digest before submitting the reviewed commands to a disposable PostgreSQL 16.15 instance. Every observation rolls back.

Of 383 written-domain and 54 ordinary type production pairs, 351 admit catalog-independent refutations, three yield [conditional composite creation effects](composite-creation.md) and 83 retain pending registrations in the explicit empty schema. The 350 domain refutations include 192 independent expression-typing exclusions. Seven compact inventory variants give 3,059 paired observations. The tests preserve the full domain snapshots and check real composite attribute slots, array grants, name conflicts, shadowing, ownership, unknown targets and malformed metadata.

The gate also checks 46 neighboring declarations and six duplicate-name probes. A two-dimensional integer array can be legal in PostgreSQL while remaining outside the compact field descriptor. A collated text array stays open in a snapshot missing the `_text` usage fact. A cross-database reference gives `0A000` when `currentDatabase` establishes that the database differs. If that field is missing, a misplaced DEFAULT still rules out success but the first SQLSTATE remains unknown.
