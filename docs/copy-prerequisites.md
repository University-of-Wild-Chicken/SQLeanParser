# COPY with an explicit table list

The [COPY contract](copy-contract.md) checks the first modeled error when a caller supplies privileges and lookup facts. With only a table list, the checker can rule out some transfers without naming the first error. Missing objects and insufficient privileges can precede a bad option, for example.

For a successful derivation the options must be consistent, a destination file must have an absolute path and the subject must admit the requested direction and filter. The [Lean specification](../SQLean/CopyContract/Spec.lean) proves that a successful table transfer has distinct requested names and no standalone DEFAULT predicate. A data-changing statement needs a RETURNING list. The proof of distinct names uses the same left-to-right lookup as the ordered checker. Unsupported option features remain open.

For query output over the client protocol the checker can instead construct a derivation using no tables and no server privileges. If the subject has no named lookup in the preparation step, the same derivation transports to every well-formed COPY inventory over that empty list. This preserves the format and output descriptor. It makes no claim about the data returned at execution.

## Missing targets and query sources

For `{"tables":[]}`, the following command requires a table named `items`
even though the requested columns, privileges and data are unknown.

```sql
COPY (SELECT id FROM items UNION SELECT 0) TO STDOUT;
```

The [lookup proof](../SQLean/CopyContract/TargetLookup.lean) starts with
the relation descriptor that each successful transfer would have to
provide. For an INSERT, UPDATE or DELETE query it needs the mutation
target. For SELECT it follows ordinary relations, inheritance markers,
derived tables, joins and set operands. For example, in
`COPY (SELECT u.i FROM t CROSS JOIN (SELECT i FROM src) u) TO STDOUT`
both `t` and `src` must exist. The [shared traversal tests](../scripts/check_destination_sources_cli.py)
check the command with and without `src`. The read search stops at WITH
because a common table expression can supply the same name.

For a [written mutation](copy-contract.md#written-mutations), the outer
INSERT, UPDATE or DELETE still needs a physical target under WITH. The
`Required.written` and `TargetLookup.noField` theorems rule out a successful
transfer on a missing target, including when the caller can supply row
descriptors later. An outer SELECT over a data-changing CTE has no such
physical target of its own. Its source may be the CTE itself.

The caller must account for every relation name on the effective search
path or in the requested schema, including temporary objects and views.
Stock names, key indexes, cross-database references and incomplete
inventories can prevent this conclusion. A missing relation gives
`copy.missing_relation`. An earlier failure, such as lack of privilege
on an endpoint, can determine the actual SQLSTATE.

The [upstream replay](../scripts/check_copy_targets_cli.py) covers
225 accepted COPY commands from the 267 pinned COPY slices. It preserves
37 structural rejections and 11 protocol successes. The 177 newly rejected
commands include 160 relation transfers, nine SELECT queries and eight
data-changing queries. PostgreSQL reports `42P01` on both spellings of
the client-stream comparisons. Of the 177, 152 already use the client
protocol. The native replay replaces the other 25 file endpoints with
client streams, while the typed parser checks the original endpoints.

## Generated commands

The [paired PostgreSQL 16.15 replay](../scripts/check_copy_production_pairs_cli.py) checks 66 generated commands under both spellings of the compact snapshot.

| Result | Count | Evidence |
| --- | ---: | --- |
| Valid | 3 | Query output with zero columns over the protocol |
| Invalid | 48 | 40 option failures, seven subject failures and one relative output path |
| Invalid | 15 | A required relation is absent from the empty table list |

The replay checks both SQL spellings and compares formatted bytes, table contents and SQLSTATEs for 64 protocol commands and 49 controls. Each of the 14 protocol commands with a missing relation has both a successful and a failing comparison under the fuller catalogs. Two need columns called `abort` or `between`. The two file commands receive static checks with grants denied and granted. Neither file is opened.
