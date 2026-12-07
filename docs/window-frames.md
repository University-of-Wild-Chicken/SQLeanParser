# Window frames and SQL routine arguments

The window projection contract checks rank, dense_rank, percent_rank, cume_dist, row_number and the registered COUNT, SUM, AVG, MIN and MAX aggregates. It resolves partition and order columns against the input, checks the aggregate operand and optional FILTER, and derives the output type, nullability and collation. Named windows and computed partition or ordering keys are outside this profile.

The AST retains ROWS, RANGE and GROUPS, both BETWEEN bounds, the distinction between an offset expression and UNBOUNDED, and the four EXCLUDE alternatives. The parser rejects a start or end that crosses the grammar's allowed boundary categories. Bounds within a category can describe an empty frame. Negative or NULL values can fail when PostgreSQL evaluates them during execution.

ROWS and GROUPS offsets use assignment conversion to bigint. GROUPS requires an ORDER BY clause. RANGE with an offset resolves the stock btree support function for one ordering key. The rules cover registered integer, numeric, floating, date, time, timestamp and interval key types. An unresolved support function or coercion can receive Unsupported. The checker also returns Unsupported for multiple RANGE ordering expressions because SQL analysis can collapse repeated keys.

A frame offset may use a prepared parameter or a SQL routine argument. An input column shadows a same-named SQL argument and cannot provide the offset. The renderer groups offset expressions so a column or argument named unbounded retains its meaning. Parameter positions follow the aggregate operand, FILTER, start offset and end offset in order.

The native checks compare source and rendered queries, stored types, ordered values and SQLSTATEs. They include a 204-case offset matrix and both original PostgreSQL functions unbounded_syntax_test1a and unbounded_syntax_test2a. The gate creates each function, checks its installed result descriptor, invokes it on the same rows and compares every returned value. [PostgreSQL 16 gate](../scripts/check_window_frames_cli.py) · [Independent frame rules](../SQLean/WindowContract/Spec.lean) · [Lean examples](../Tests/WindowContract.lean)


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
