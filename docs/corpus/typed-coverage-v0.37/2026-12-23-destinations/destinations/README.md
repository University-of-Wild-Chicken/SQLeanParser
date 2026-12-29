# Destination replay on PostgreSQL 16.15

The [probe](probe.py) repeats all 40 functions in the [nested block
comparison](../../2026-12-23-qualified-loops/frontier/README.md) in
their original order, then exercises 28 adjacent cases. The database
created and ran all 68 source functions. The [report](results.json)
compares the previous binary (`prior`) with this checkpoint (`first`).

| Population | Previous typed | Previous native match | Current typed | Current native match |
| --- | ---: | ---: | ---: | ---: |
| Original 40 | 35 | 33 | 40 | 40 |
| Adjacent 28 | 13 | 2 | 28 | 28 |
| All 68 | 48 | 35 | 68 | 68 |

A typed result must have the same AST and spelling after rendering
and reparsing. A native match also requires the rendered definition to
compile, its invocation to return the expected row, and the table to
contain the expected rows afterward. The previous parser missed 20
typed trees. It emitted 13 other renderings that round-tripped exactly
but failed in PostgreSQL. One failed at definition and twelve at invocation.

## Inputs

Each function returns four integers to distinguish writes to local
variables from writes to the outer block. The four original destinations
are `v`, `src.v`, `r.x` and `src.r.x`, starting at `(20, 10, 21, 11)`.
For example, switching the order of the targets in cases 61 and 62
changes the returned row from `(20, 10, 1, 219)` to `(20, 10, 219, 1)`.
In both cases the UPDATE stores 219 in the table.

| Cases | Exercise |
| --- | --- |
| 1–40 | Ten statements in nested scopes, each with four destinations |
| 41–44 | SELECT INTO before the target list, before FROM, after FROM and after WHERE |
| 45–47 | Mixed local and outer destinations, reversed lists, comments between components |
| 48–51 | Quoted names with dots, including two-part controls |
| 52–55 | EXECUTE with both USING placements and FETCH with qualified and unqualified cursors |
| 56–57 | Multiple current and stacked diagnostics |
| 58–64 | INSERT, ON CONFLICT, DELETE, reordered UPDATE targets, WHERE CURRENT OF and writable WITH |
| 65–68 | A keyword after a dot and SQL field or array access following the destination |

## Checks

The probe pins the original report, fixtures and ordered parser
results before sending any emitted SQL to the server. It checks the
raw grammar and exact typed replay separately. The 33 previously
correct original parses retain their AST digests and canonical SQL.

For the seven repaired cases and 28 adjacent controls, the probe
checks every destination component and its position in the list.
In 28 of those 35 cases it also compares a complete operand against
a separately supplied expression or command. SELECT and INSERT use
standalone SQL. Mutation trees use RETURN QUERY without a procedural
destination, and EXECUTE uses a command without INTO. The other seven
check the cursor name and motion or the ordered diagnostic items.

All creation and invocation trials run as an ordinary role on a private
server. Each trial rolls back. The probe checks that the function
disappears and the table returns to its initial state after every trial.
The cases measure the behavior of these specific inputs. They do not
establish static validity for arbitrary PL/pgSQL bodies.

## Reproduction

Run from a project checkout with Python and psycopg 3. Set `PROBE`
to this directory, `PG_BIN` to the PostgreSQL 16.15 binary directory,
and `PRIOR` and `FIRST` to the corresponding sqlean executables.

```sh
python3 -B "$PROBE/probe.py" --prior "$PRIOR" --first "$FIRST" --local-bin "$PG_BIN" --output replay.json
cmp "$PROBE/results.json" replay.json
```

Exact file comparison requires both recorded binaries. The
[CI gate](../../../../../scripts/check_plpgsql_qualified_destinations_cli.py)
can check one binary at a time.

```sh
python3 scripts/check_plpgsql_qualified_destinations_cli.py --local-bin "$PG_BIN" --binary "$PRIOR" --baseline
python3 scripts/check_plpgsql_qualified_destinations_cli.py --local-bin "$PG_BIN" --binary "$FIRST"
```
