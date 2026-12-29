# ALTER COLUMN with sequence ownership facts

A [relation settings snapshot](relation-lookup.md) can decide some
identity checks without a full `relationAlterState`. Supply it alongside
`"tables":[]` and optionally `"rawModeVariables":[]`. The rule reuses
the ordinary relation lookup, including the effective search path,
qualified names, closed names, owner check and relation kind.

Consider `ALTER TABLE public.t ALTER COLUMN n DROP IDENTITY IF EXISTS`.
Suppose that `n` is the first visible column but has physical number 2
because the first column was dropped. If the table owns only an
automatically linked serial sequence, the declaration succeeds with
`catalogUnchanged` and this `relationIdentityCheck`.

```json
{
  "schema": "public",
  "name": "t",
  "column": "n",
  "ordinal": 2,
  "identity": false,
  "loggedPrefix": false,
  "evidence": "sequenceLinks"
}
```

The relation was found, so the relation-level `skipped` flag is false.
Removing the inner `IF EXISTS` gives SQLSTATE `55000`. Dropping an
identity from a missing user column gives `42703` even with the inner
guard, as covered by the earlier column lookup rule.

## Evidence and limits

* A false `hasOwnedSequences` closes the negative case without individual
  edges. Otherwise `sequenceLinks` must be supplied and complete.
* Only a `pg_depend` edge with dependency `i` for the same schema, table
  and physical column number establishes identity. An automatic edge
  (`a`) or an edge for another column cannot establish it.
* A nonidentity column rejects identity option changes including
  `RESTART`, `SET CYCLE` and `SET GENERATED`. A known identity column
  cannot have a stored generation expression. In that case `DROP
  EXPRESSION` gives `55000` without the inner guard and leaves the
  catalog unchanged with it.
* The rules assume stable stock PostgreSQL 16.15 dependencies and
  an owned ordinary leaf heap. A leading `SET LOGGED` requires a
  permanent standalone table without transition triggers. Duplicate
  generation mode edits have a separate syntax check. An actual
  sequence alteration or removal needs more catalog facts.

The [lookup proofs](../SQLean/RelationIdentityLookup.lean) recover the
input action list and relate the identity bit to complete internal
dependencies. For every matching completion the [transition
proof](../SQLean/RelationAlterContract/Spec.lean) establishes either
the exact `55000` rejection or equality of the full pre-state and
post-state. The CLI reports the selected column and evidence. It leaves
the unobserved catalog fields unspecified.

## PostgreSQL 16.15 comparison

The [paired replay](../scripts/check_relation_identity_lookup_cli.py)
checks 163 cases previously deferred by `896b2d99`. Original and
canonical SQL count together. Both assurance levels are checked. The
native comparison observes attribute flags, generation expressions,
sequence ownership, sequence settings and relation settings in rolled
back transactions.

| Input population | Valid and unchanged | Rejected | Deferred |
| --- | ---: | ---: | ---: |
| Existing heap with 18 generated identity edits | 3 | 15 | 0 |
| Six additional catalog setups with generated edits | 17 | 64 | 0 |
| Existing guard on a differently named column | 0 | 1 | 0 |
| Physical positions, automatic links and qualified names | 4 | 44 | 0 |
| Incomplete facts, conflicting input and actions requiring other facts | 0 | 0 | 15 |
| Total | 24 | 124 | 15 |

All 124 rejections have SQLSTATE `55000`. The first row overlaps the
[846-registration comparison](relation-lookup.md#differential-replay).
The held controls include an identity column and a nonidentity column
whose results differ when sequence links are hidden.
