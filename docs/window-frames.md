# Window frames and SQL routine arguments

The window projection contract checks rank, dense_rank, percent_rank, cume_dist, row_number and the registered COUNT, SUM, AVG, MIN and MAX aggregates. It resolves partition and order columns against the input, checks the aggregate operand and optional FILTER, and derives the output type, nullability and collation. Named declarations and a bounded set of computed keys use additional rules below.

The AST retains ROWS, RANGE and GROUPS, both BETWEEN bounds, the distinction between an offset expression and UNBOUNDED, and the four EXCLUDE alternatives. The parser rejects a start or end that crosses the grammar's allowed boundary categories. Bounds within a category can describe an empty frame. Negative or NULL values can fail when PostgreSQL evaluates them during execution.

ROWS and GROUPS offsets use assignment conversion to bigint. GROUPS requires an ORDER BY clause. RANGE with an offset resolves the stock btree support function for one ordering key. The rules cover registered integer, numeric, floating, date, time, timestamp and interval key types. An unresolved support function or coercion can receive Unsupported. The checker also returns Unsupported for multiple RANGE ordering expressions because SQL analysis can collapse repeated keys.

A frame offset may use a prepared parameter or a SQL routine argument. An input column shadows a same-named SQL argument and cannot provide the offset. The renderer groups offset expressions so a column or argument named unbounded retains its meaning. Parameter positions follow the aggregate operand, FILTER, start offset and end offset in order.

The native checks compare source and rendered queries, stored types, ordered values and SQLSTATEs. They include a 214-case offset matrix and both original PostgreSQL functions unbounded_syntax_test1a and unbounded_syntax_test2a. The gate creates each function, checks its installed result descriptor, invokes it on the same rows and compares every returned value. [PostgreSQL 16 gate](../scripts/check_window_frames_cli.py) · [Independent frame rules](../SQLean/WindowContract/Spec.lean) · [Lean examples](../Tests/WindowContract.lean)


## Named windows

The typed query stores each WINDOW declaration in written order. Its partition
keys, sort keys and frame bounds retain their expressions. OVER w and OVER (w)
have separate constructors because only the former can reference a window that
already has a frame. The checker rejects duplicate declarations, forward or
undefined references, and attempts to replace an inherited partition or
ordering clause. It checks unused declarations in the original input scope.

The independent window rules cover direct projections of the registered ranking
and aggregate functions over named column keys with supported frame offsets.
A function supplied by an extension retains its typed call and requires a
separate callable contract. Queries with unused empty window definitions can
also use the ordinary SELECT and materialization rules. The native gate checks
the stored output types, result rows and PostgreSQL errors in both renderings.


## Ordering, grouping and diagnostic precedence

Ranking-only projections can apply DISTINCT and sort by output ordinals.
Simple GROUP BY columns must bind in the source. A ranking key can name
the same input with a different qualifier when both references resolve to
one unrenamed table column. An invalid output ordinal raises 42P10 before
the grouping dependency check.

When a ranking key falls outside the grouped columns, a single ordinary
table supplied via `--schema` may determine its value. Use a top-level
`tables` array with that single relation. An explicit `"primaryKey": []`
declares that the table has no primary key. A nonempty list must identify
non-null columns and include a Boolean `primaryKeyDeferrable` field on the
same table. For example, with columns id and score, grouping by id allows
ranking by score under `"primaryKey": ["id"], "primaryKeyDeferrable": false`.
A deferrable key, a partial composite key or a unique constraint alone cannot
establish the dependency, yielding 42803. Missing timing on a nonempty key,
missing key metadata or conflicting column-level declarations leave the
decision unsupported. This rule assumes the supplied table and primary key
describe the actual ordinary base relation.

For ordered SQL/JSON aggregates grouped on an integer remainder, the checker
binds the group expression, aggregate projections and ranking projection
separately. Substituting a different divisor in the window key leaves the
underlying column ungrouped. A different spelling of a qualifier alone cannot
establish that error.

A temporal generate_series with two checked endpoints of the same timestamp
family resolves an implicit step to interval. Invalid step input fails in FROM.
A later offset error requires a checked projection retaining the aggregate,
FILTER, keys and earlier targets. Frame bounds are processed in order.
Malformed implicit integer and interval inputs use their selected type's input
contract. ROWS and GROUPS reject date, time, timestamp, interval and UUID
inputs without a stock assignment cast to bigint.

For the two-stage WITH and windowed join, the fresh-catalog checker binds both
CTE descriptors and the join before looking up the comparison's left operand,
the function argument and then the function. A missing qualifier, ambiguous
column and absent column produce different SQLSTATEs. Possible whole-row
references and function-on-row interpretations remain open. Supplying a
schema disables the fresh lookup premise.

[Expression and precedence checks](../scripts/check_expression_windows_cli.py) · [Ranking and ordering checks](../scripts/check_window_cli.py)

## Expressions over windows

A searched CASE can use a numeric window result in a comparison, a result arm
or the fallback. The common type search starts with the fallback, which also
accounts for the implicit NULL when ELSE is absent. COALESCE searches its
arguments in written order. The checker validates unknown strings against
the selected input type. It reports 22P02 for malformed integer input and
42804 when a numeric and Boolean result cannot share a type.

Numeric arithmetic and comparisons can combine terms from different windows.
A numeric cast retains the target modifiers and a text cast supplies its
default collation. Derived queries expose the completed labels, types and
collations to a new SELECT scope. Selected ORDER BY, LIMIT and OFFSET forms
use that query level's own source and projection. The derived and ordering
rules require an empty parameter list.

NTILE and the position in NTH_VALUE take integer inputs. An unknown first
argument to NTH_VALUE cannot determine its polymorphic result. Three-argument
LAG and LEAD select a common numeric type for value and default, or text
with matching resolved collation. A zero bucket count or position can pass
static checking and fail on execution with 22014 or 22016 respectively.
A json[] sorting or partitioning key lacks comparison support for its
elements, which produces 42883. A missing bare WHERE column precedes this
window error.

SQL functions can use the expression rules in SELECT projections with
arguments, including frame offsets. The checker keeps the base table and
readable argument scope separate. Both string bodies and BEGIN ATOMIC bodies
are tested. A window projection directly in INSERT, UPDATE or DELETE
RETURNING raises 42P20 once the target, writes, predicate and projected
expressions have been checked. The tests validate those definitions during
creation without executing their bodies.

The [window composition checks](../scripts/check_window_compositions_cli.py)
use a private PostgreSQL 16.15 cluster. The gate pins the source and rendering
pairs, including twelve unchanged SELECT statements from PostgreSQL's
window.sql. It compares stored view descriptors, function result types, rows
on small fixtures and analysis or execution errors. Equal fixture outputs
do not guarantee tie order for other inputs.
