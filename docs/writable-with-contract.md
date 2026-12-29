# PostgreSQL top-level writable WITH

The `sqlean-pg16-with-v0.1` profile checks top-level WITH statements whose common table expressions or final command use INSERT, UPDATE or DELETE. Both `--assurance contract` and `--assurance checked` expose the final command's result descriptor. Ordinary SELECT-only WITH statements keep their existing query AST and SELECT judgment. [Typed syntax](../SQLean/AdvancedSyntax.lean) · [Scoped validity rules](../SQLean/WithContract/Spec.lean)

Each binding records its name, column aliases, optional MATERIALIZED or NOT MATERIALIZED modifier, and typed body. The checker analyzes each body against the base catalog, supplied parameter declarations and completed earlier CTEs. SELECT contributes its row descriptor. INSERT, UPDATE and DELETE contribute their RETURNING descriptor. Positional column aliases rename a prefix. Parameters are checked in order across the complete statement. [Checker](../SQLean/WithContract/Checker.lean)

A modifying CTE without RETURNING still executes in PostgreSQL. Its name is reserved and cannot be used as a table expression, even in `SELECT 1 FROM cte_name` or a nested expression subquery. The checker traverses read references and respects nested query shadowing. A mutation's destination names a physical table. This makes a later INSERT into a base table of the same name possible. For WITH RECURSIVE, PostgreSQL also considers unqualified mutation destinations when discovering self or forward dependencies. The profile accepts ordered, non-self-referencing data-modifying definitions with or without the RECURSIVE keyword. Dependency reordering and recursive writes require additional rules.

```sql
WITH moved(key) AS (
    DELETE FROM incoming WHERE id = $1 RETURNING id
)
INSERT INTO archive(id) SELECT key FROM moved RETURNING id;
```

The static judgment checks scopes, scalar types, collations, parameter occurrences and the final descriptor. It assumes the supplied mutation relations are writable base tables without rewrite rules, hidden identity or generated columns. PostgreSQL uses a common snapshot for the substatements. Runtime row counts, ordering of effects, simultaneous changes to the same row, permissions and constraints remain external. Nested data-modifying WITH clauses, MERGE in WITH, and additional target and expression forms need separate support.

The source gate parses seven unchanged River statements and their canonical renderings, including JobCancel, JobDelete, JobDeleteMany, JobGetAvailable, JobRetry, JobUpdate and LeaderResign. Those assertions exercise typed source construction. Eight authored native pairs separately exercise the independent checker, final rows and actual table contents. Eight negative cases cover missing RETURNING, missing or conflicting aliases, and recursive dependencies. A native prepared statement checks parameters shared across a deleting CTE and the outer SELECT. [Lean tests](../Tests/WithContract.lean) · [Native and source gate](../scripts/check_writable_with_cli.py)

A supplied `typeCatalog` can register enum types appearing in the complete
base-table and parameter declarations. The ordinary body derivation still
resolves every table against that catalog. A second derivation carries
registered enum identities through nonrecursive CTE projections and
`DELETE RETURNING`. It supports direct base-table columns and wildcards,
enum predicates, row locking on the selected base table, ordering, pagination
and single-column integer `IN (SELECT column FROM cte)` predicates over
earlier bindings. A later CTE or the final SELECT can project those fields
and wildcards directly. UPDATE can join a scalar CTE and assign checked
expressions to ordinary target columns, including JSONB concatenation and
CASE. Its RETURNING targets can include named fields. Column alias lists
rename fields in order and preserve type, nullability and collation. The report identifies each named type by schema
and type name. The native regression checks the returned enum, the affected
rows and CTE shadowing against PostgreSQL 16.


The application replay installs the eight pinned River migrations and uses
PostgreSQL's extended Parse and Describe protocol on the unchanged application
statements. Supplied parameter types come from Describe, with every parameter
declared nullable. The original 18-column `jobDeleteMany` and `jobUpdate`
cases retain their descriptors, including `app_river.river_job_state`,
`varchar(255)[]` and `bit(8)`.

The registered-type write judgment also covers multirow VALUES, exact enum
parameter and column assignments, contextual enum literals, and explicit
text-to-enum casts. A searched CASE with only unknown alternatives requires
its own common type before assignment. A text result does not implicitly
convert to an enum. The checker preserves qualifier visibility and rejects
ambiguous columns when an UPDATE or DELETE joins a CTE. Integer narrowing
in an assignment is valid at analysis time and can overflow at execution.
A direct INSERT VALUES has no target-row visibility inside its expressions.

The database-backed checks in `check_writable_with_cli.py` compare returned
rows and native failure codes for enum label input, assignment type mismatch,
ambiguous references and incompatible subquery operators. The application
replay additionally checks `jobInsertFull`, `jobUpdateFull`, `jobDelete`,
`jobDeleteBefore`, `jobRetry`, `jobInsertFullMany` and `jobGetAvailable`.
These exercise enum RETURNING fields, UNION of matching row descriptors,
earlier CTEs, locked derived rows, typed array parameters and ordinary
and registered-type assignments within the same statement. The additional
`jobRescueMany`, `jobSetStateIfRunningMany` and `jobCancel` cases cover a
derived row of typed set-returning expressions, enum-valued multi-arm CASE,
a correlated integer-key anti-join, and nullable `void` in a CTE. The void
value retains PostgreSQL OID 2278, including when the CASE branch is skipped.
Native delivery of notifications and the results of JSON input conversions
remain execution conditions.
[Pinned application schemas](../fixtures/external_postgresql/contract_schemas.json)


## Written targets and MERGE

The parser retains ONLY and descendant markers, aliases, field targets, scalar subscripts, array slices, multi-column assignments, positioned writes, INSERT overriding clauses and inferred conflict keys. MERGE retains its matched and unmatched branches and their conditions in order. Its raw AST includes branches that PostgreSQL rejects later during analysis.

The mutation checker resolves destinations and sources, checks assignment paths and RETURNING descriptors, and can produce a proof that no valid successor exists for a specific SQLSTATE. External cursor state, composite metadata, type coercions and conflict arbiter evidence determine which cases the checker can decide. The native test compares all 400 pinned INSERT, UPDATE, DELETE and MERGE inputs and their accepted renderings to PostgreSQL. [Rules](../SQLean/MutationTreeContract/Spec.lean) · [Native mutation tests](../scripts/check_mutation_targets_cli.py)

## Composite targets in INSERT and MERGE

A nonmatched MERGE insertion can assign to a named attribute of an array element.

```sql
MERGE INTO demo USING src ON false
WHEN NOT MATCHED THEN INSERT (a[1].x) VALUES (src.n);
```

The `insertFields` action stores the same ordered column paths as a direct INSERT. A field, a run of subscripts and a star are distinct steps. The renderer quotes each field separately. Whole-column and array-only lists keep the existing `insert` and `insertTargets` shapes. An overriding clause and the original value order survive each round trip.

The `sqlean-pg16-composite-insert-v0.1` contract accepts a table row type or a named row in the shared `plpgsqlCompositeTypes` inventory. For example, this schema supplies the declarations for the statement above.

```json
{
  "tables": [
    {"name":"demo","columns":[{"name":"a","type":"public.cell[]","nullable":true}]},
    {"name":"src","columns":[{"name":"n","type":"int","nullable":true}]}
  ],
  "plpgsqlCompositeTypes": [
    {"name":"cell","schema":"public","exposeUnqualified":true,
     "columns":[{"name":"x","type":"int","nullable":true}]}
  ]
}
```

The [path rules](../SQLean/MergeFieldContract/Spec.lean) start from the declared target column. Several consecutive indices select an element. A slice keeps the array type. Named fields require their exact descriptor. Whole-column assignments conflict with any second write to that column, while multiple partial writes are allowed. Partial writes cannot use DEFAULT. A certificate records the ordered scalar destinations, checked subscript expressions, value conversions and parameter order. The result has zero columns. `assignmentColumns` describes the destination types in target-list order.

The [checker](../SQLean/MergeFieldContract/Checker.lean) covers one nonmatched field insertion using a scalar table or named VALUES source, and direct single-row VALUES insertions without conflict handling or RETURNING. The ON expression sees both relations. The nonmatched condition, indices and values see only the source. Direct INSERT expressions see neither relation. References to composite values in ON, nested query scopes, other MERGE arm combinations and unknown row descriptors can still require further context or rules. The judgment assumes ordinary writable tables, no generated or identity columns, and complete row metadata. It excludes data-dependent effects and privileges.

The [PostgreSQL 16.15 gate](../scripts/check_merge_field_targets_cli.py) replays [12 recorded inputs](corpus/typed-coverage-v0.37/2026-12-22-anchored-declarations/merge-fields/results.json) against a private cluster and reads each inserted value. All 12 are typed. Four field assignments have successful derivations under the supplied row metadata. The eight whole-column and array-only cases retain their earlier `environment_type` result with this mixed catalog. A further 48 comparisons include 21 accepted and 27 rejected assignments. Both spellings have the same native outcomes and the same static reports. The gate also checks preservation of 169 production-generated MERGE inputs and 143 source inputs, including 12 raw rejections. [Lean examples](../Tests/MergeFieldTargets.lean)
