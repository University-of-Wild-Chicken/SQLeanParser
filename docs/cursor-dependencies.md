# Missing relations in cursor declarations and sequence DDL

An explicit standalone table list can rule out a cursor declaration before
the client supplies a portal inventory. It can also establish that a
sequence or its owning table is missing. These examples assume
`{"tables":[]}` and a stable PostgreSQL 16.15 session.

| SQL | Result |
| --- | --- |
| `DECLARE c CURSOR FOR SELECT x FROM t` | Invalid. The query needs `t` in every session. |
| `DECLARE c CURSOR FOR WITH t AS (SELECT 1) SELECT * FROM t` | Open. The CTE supplies the name locally. |
| `FETCH NEXT FROM t` | Open. A portal named `t` can exist independently of the table list. |
| `ALTER SEQUENCE t RESTART WITH 8` | Invalid. A sequence with this name must exist. |
| `ALTER SEQUENCE IF EXISTS t CACHE 3` | Valid unchanged skip. The absent target bypasses option checks. |
| `ALTER SEQUENCE IF EXISTS private.t CACHE 3` | Open. A qualified reference can require schema access. |
| `CREATE SEQUENCE s OWNED BY t.x` | Invalid. Attaching the sequence requires a physical table column. |
| `CREATE SEQUENCE IF NOT EXISTS s OWNED BY t.x` | Open. A collision at the creation site can skip the ownership check. |

## Required catalog facts

The [standalone table inventory](closed-alter.md#what-the-table-list-must-cover)
must cover every relation name in the requested schema or on the effective
search path. This includes temporary objects, views, indexes, sequences,
partitions and foreign tables. The compact rule checks table names, named
key indexes and stock relation names. Omitting a competing relation can
invalidate the conclusion. The only additional input allowed is an empty
`rawModeVariables` list. Omitting `--schema` selects the separate initial
catalog rules.

The checks require stable name resolution without intervening hooks or
concurrent DDL. For sequences the session must permit writes. A failed
prerequisite rules out a successful transition. Another check may determine
the first SQLSTATE. A represented name leaves lookup to the existing
[portal](cursor-contract.md) or [sequence](sequence-lookup.md) rules.

## Lean evidence

The [cursor proof](../SQLean/CursorContract/Dependencies.lean) follows
every admissible child derivation of a declaration through ordinary SELECT,
aggregate, specialized descriptor and set operand rules. Both branches of
a set operation must resolve. The [checker](../SQLean/CursorContract/DependencyLookup.lean)
then checks required sources, including joins, qualified names, inheritance,
sampling and FETCH WITH TIES. It stops at a WITH boundary and at unsupported
source shapes. It proves the absence of a cursor transition for all portal
states, both on the supplied tables and in richer catalogs satisfying the
coverage premise. It does not infer row counts or open a portal.

The [sequence proof](../SQLean/SequenceContract/TargetSpec.lean) uses the
actual search path and relation identities in each richer catalog.
An unguarded ALTER needs a matching sequence. An unconditional write
with an attached owner must resolve the owner table independently.
A guarded unqualified miss constructs a transition to the same state in
every completion with the name registered for lookup. The
[checker](../SQLean/SequenceContract/TargetLookup.lean) retains the written
options and guard information in `sequence-prerequisites`.

Both reports expose `resolution = closed-relations` and the path in
`missingRelation`. No synthetic state is returned.

## PostgreSQL 16.15 comparison

The [paired replay](../scripts/check_cursor_dependencies_cli.py) pins
the supplied empty-table baseline, current judgments and native outcomes.
Each case counts once across original and canonical SQL and both assurance
modes. The columns count changes from previously unsupported cases.

| Population | Checked | Invalid | Unchanged skip | Other reports preserved |
| --- | ---: | ---: | ---: | ---: |
| Upstream cursor commands | 283 | 84 | 0 | 199 |
| Upstream sequence commands | 107 | 26 | 2 | 79 |
| Generated sequence pairs | 83 | 22 | 2 | 59 |
| Additional sequence controls | 108 | 27 | 4 | 77 |

PostgreSQL returns `42P01` for the 110 newly rejected upstream commands.
The 26 sequence refusals comprise 25 absent sequence targets and one
missing owner table. Of 97 previously open upstream declarations, 13
still depend on function, query or session facts. The test also repeats
selected commands with a real table and a temporary sequence, and checks
that incomplete inputs and represented names keep lookup open.
