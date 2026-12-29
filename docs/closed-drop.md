# Missing DROP targets

PostgreSQL resolves the targets of a relation DROP before deleting anything.
A single missing required name rules out success, even if an earlier target
would cause another error. With `IF EXISTS`, a missing entry only skips that
entry. A live target later in the same statement can still be deleted.

Assume the supplied snapshot describes a standalone table named `t`, with no
other user relations in the relevant schemas.

| Command | Compact contract |
| --- | --- |
| `DROP TABLE t, missing` | Invalid. PostgreSQL cannot delete both required tables. |
| `DROP TABLE IF EXISTS missing, t` | Deferred. Deleting `t` can require permissions and dependency checks. |
| `DROP TABLE IF EXISTS a, a, b` | Valid. All three lookups skip and the catalog stays unchanged. |
| `DROP TRIGGER IF EXISTS t ON missing` | Valid. The parent is absent. |
| `DROP TABLE IF EXISTS private.missing` | Conditional. An absent schema or one granting USAGE permits the skip. |
| `DROP INDEX IF EXISTS t` | Deferred. A relation with that name exists and its kind matters. |

## Scope and assumptions

The compact path accepts the supplied standalone `tables` descriptor, optionally
with an empty `rawModeVariables` list. The caller must cover every `pg_class`
name on the effective search path and in each requested schema through the
listed tables, named key indexes and stock names. This includes temporary
objects, views, sequences, foreign tables and other relation kinds. The check
conservatively protects a represented name even in another schema. A richer
catalog, an unknown inventory field, a possible unnamed key index or an
unestablished name can prevent this proof. Existing graph and name ledgers
retain precedence.

The command runs at top level in writable autocommit mode, with stable names
and no event triggers. A transaction can prohibit `DROP INDEX CONCURRENTLY`
before lookup. Concurrent multi-index and cascade conflicts retain their
earlier rejection. An unqualified guarded list of absent names skips
without a schema privilege check. Mandatory drops can use an absent unqualified or
schema-qualified name. The generic diagnostic `object_drop.missing_relation`
makes no prediction about which SQLSTATE arrives first.

The rule applies to the object-removal AST for tables, indexes, sequences,
views, materialized views, foreign tables and parent relations of rules,
triggers and policies. Separate simple table and view paths keep their
existing semantics. For unconditional decisions the CLI reports `resolution`
as `closed-relations`.
It shows the lookup order in `relationPaths` and one sufficient missing path
or every skipped path in `absentPaths`. A skipped list carries one null
address per target and no removals. No dependency graph is synthesized.

## Guarded schema-qualified names

Consider a mixed list with a duplicate target.

```sql
DROP TABLE IF EXISTS missing, private.item, missing, private.item CASCADE
```

Suppose the compact inventory rules out both relation names. The role
still needs USAGE on `private` if the schema exists. PostgreSQL raises
`42501` when the schema exists and the role lacks that grant. Otherwise
every lookup skips, the four resolved addresses are null and the catalog
stays unchanged. The same check applies to the parent relation of a rule,
trigger or policy. If any target could exist, the conditional skip rule
does not apply.

For ordinary guarded commands containing a qualified path,
`Qualified.step` in the [Lean specification](../SQLean/ClosedDrop/Spec.lean)
proves the two outcomes for every complete name ledger covering the
compact inventory. `Qualified.exact` proves that, for a legal ledger, a
full certificate exists exactly when each named schema is absent or
accessible. A permission error at any position prevents the skip.
Concurrent index drops keep their separate transaction checks.

The [checker](../SQLean/ClosedDrop/Checker.lean) retains
`objectDropState` as a prerequisite for a concrete decision. The
`staticContract` reports `qualified-relations` and lists every path in
source order. The top-level `valid` or `checked` status certifies the
`conditional-relation-skip` effect. Until the schema facts are supplied,
the report omits `skipped`, addresses and successor state.

The [qualified comparison](../scripts/check_qualified_drop_cli.py)
checks nine upstream statements, one generated policy command and six
controls. It compares both spellings against a private PostgreSQL 16.15
cluster under an ordinary role and against the corresponding concrete
catalogs. An absent schema and an accessible schema each yield 32
unchanged results. With access denied, 28 executions fail with `42501`.
Four controls use only other, accessible schemas and still skip.

## Proof and comparison

[The deletion specification](../SQLean/ObjectDropContract/Spec.lean) proves
that every successful unguarded certificate resolves all required relations.
It also reduces the all-absent guarded transition to the original state.
[The compact judgment](../SQLean/ClosedDrop/Spec.lean) transfers those
properties to every richer snapshot covering the supplied names. For the
guarded theorem the richer ledger must close each lookup and establish
top-level execution for concurrent index commands. The [checker](../SQLean/ClosedDrop/Checker.lean)
constructs that judgment from the validated input and typed command.
[Lean tests](../Tests/ClosedDrop.lean) exercise both results and the boundaries.

The [PostgreSQL 16.15 comparison](../scripts/check_closed_drop_cli.py) pins
1,432 vendored DROP candidates. Five fail the upstream raw grammar.
Of 1,427 parsed statements, 958 retain their original compact reports.
With `{"tables":[]}`, 460 have unconditional absence judgments and the nine
above gain a conditional skip. PostgreSQL rejects 449 of the 460 and skips
11. The original generated set adds 28 comparisons, with 16 rejections
and 12 skips. The gate executes both original and canonical SQL for every change.
It checks both CLI assurance tiers and probes permission ordering, the
transaction boundary, relation kinds and a mixed list that actually deletes a
table. Pass `--binary` and `--local-bin` to select the parser and local
PostgreSQL binaries. Use `--baseline` with the previous parser to verify the
prior deferrals.
