# Registering a table in an empty namespace

With `{"tables":[]}`, the following declaration returns a
`tableRegistration` under `sqlean-pg16-isolated-registration-v0.1`.

```sql
CREATE TABLE t (
    a serial PRIMARY KEY,
    b int DEFAULT 4
);
```

The physical relation names are `t_a_seq`, `t` and `t_pkey`. The row
type is `t` and its array type is `_t`. Field `a` becomes a nonnullable
integer with an automatically owned sequence. The report describes its
`nextval` default by the sequence's column and dependency `a`. It omits
the internal representative schema from the public default expression.
A column declared with `GENERATED ALWAYS` or `BY DEFAULT AS IDENTITY`
has dependency `i` and a corresponding identity attribute. Field `b`
retains the written default expression. PostgreSQL can store the same
default with a cast or with a converted constant.

A partitioned table can require a different physical result.

```sql
CREATE TABLE t (
    i int,
    j text,
    PRIMARY KEY (i, j)
) PARTITION BY RANGE (i, j);
```

Here the registration records an ordered range key on attributes 1 and
2, their default operator classes and collations, and a partitioned
primary index. Every primary or unique key must include the partition
attributes. A partition expression rules out such an index even if
every referenced column appears in it.

## Input and result

* Supply an explicit empty table inventory. The only optional field is
  an empty `rawModeVariables` list. An omitted catalog, a nonempty table
  list or a partial storage inventory cannot select this profile.
* The caller assumes a single empty writable destination, the session
  temporary namespace for TEMP, or an ordinary creation schema otherwise.
  Required privileges are available. No additional type, sequence,
  relation, operator, function, collation or search-path entry can change
  the result. PostgreSQL 16.15 built-ins, the default heap and default
  tablespaces apply. These assumptions appear in `externalConditions`.
* The rule is for fresh, unqualified ordinary declarations. It requires
  the [storage transition](../SQLean/DDLContract/TableStorageSpec.lean)
  to check every selected type, default, generated expression, constraint,
  partition key, storage option and sequence. Combinations outside its
  domain can remain unsupported even when PostgreSQL accepts them.
  Qualified targets, guarded skips, inheritance, LIKE, foreign keys and
  typed tables are outside this profile.
* `catalogUnchanged` is false. The result describes registration before
  commit actions. It records persistence, the action due at commit, the
  logical table, generated and identity attributes, constraints, sequence
  ownership, partitioning, options and allocated names. It does not
  export a reusable compact `outputCatalog`. Such a catalog could lose
  physical constraints on later writes. Use the
  [full inventory](table-creation-prerequisites.md) for schema-specific
  placement and successor states. The earlier
  [isolated heap profile](isolated-table-create.md) still handles eligible
  compact outputs first.
* Rows, sequence values, locks, concurrent DDL, event hooks and execution
  effects are external. A stored default can raise an error when evaluated
  on a later insert. Registration does not certify that insert.

## Evidence

The [specification](../SQLean/DDLContract/IsolatedRegistrationSpec.lean)
ties the table and storage row to a single certified transition and checks
exact relation and type allocation, placement, key coverage and sequence
ownership. The proofs establish uniqueness of the logical and physical
result, ownership of each sequence, and coverage of each partition key.
The [checker](../SQLean/DDLContract/IsolatedRegistration.lean) also proves
that an existing declaration refutation excludes its result.

The [comparison gate](../scripts/check_isolated_registrations_cli.py)
pins 574 upstream pairs that previously returned `unsupported` with
`ddl_shape` under this compact inventory. Checked mode previously accepted
16 through the expanded checker and deferred 558. Both direct modes now
report the registration. The gate checks the original and canonical SQL,
typed tree, exact direct responses and PostgreSQL 16.15 catalog entries.
After each upstream observation the gate rolls back and checks that
both namespaces are empty. Three temporary-table controls also commit,
check row retention and confirm that dropping a table removes its sequence
and index. The counts are specific to the reviewed pairs.

| Declaration property | Count |
| --- | ---: |
| Ordinary heaps | 235 |
| Partitioned roots | 339 |
| Range / list / hash roots | 180 / 140 / 19 |
| Permanent / temporary / unlogged | 521 / 51 / 2 |
| Tables with literal defaults | 42 |
| Tables with generated columns | 41 |
| Serial / identity sequences | 44 / 25 |

The last three rows can overlap the earlier categories. This profile
does not change the 310 generated CREATE TABLE inputs. The gate pins
all 246 typed table declarations in that set, including the separate
[placement rule for WITHOUT OIDS](standalone-placement.md). A further 72 generated
combinations of key, type and partition strategy exercise 21 admitted
and 51 deferred combinations, alongside 16 positive and 23 boundary
controls. These controls are separate from the upstream and grammar counts.
