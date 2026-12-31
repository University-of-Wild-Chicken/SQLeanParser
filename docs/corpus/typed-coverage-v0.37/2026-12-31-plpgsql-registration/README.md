# PL/pgSQL creation over supplied PostgreSQL 16.15 tables

The [non-SELECT replay](nonselect.json) follows 572 upstream statements
that mention one of nine supplied tables. Each statement starts from the
same snapshot. With a complete, empty public routine registry, 15 more
function definitions now have a creation decision. Every other result
is unchanged.

| Snapshot | Valid | Invalid | Deferred | Decisions |
| --- | ---: | ---: | ---: | ---: |
| Nine tables alone | 349 | 89 | 134 | 438 |
| Tables and empty registry, previous | 349 | 117 | 106 | 466 |
| Tables and empty registry, current | 362 | 119 | 91 | 481 |

## When PostgreSQL checks the function

The [registration replay](regression-plpgsql.json) compares the original
and canonical SQL with the stock PostgreSQL validator. Positions are
zero-based in the non-SELECT replay. Positions 334–347 come from
`plpgsql.sql`, and 469 comes from `select_parallel.sql`.

| Position | Creation | First call in the replay |
| --- | --- | --- |
| 334, 335 | Duplicate or missing cursor argument, `42601` | No function installed |
| 336 | Installed | Division by zero while opening the cursor, `22012` |
| 337–340 | Installed | Successful |
| 341 | Installed | Backward scan on a NO SCROLL cursor, `55000` |
| 342–344 | Installed | Successful |
| 345 | Installed | Ambiguous reference to `q1`, `42702` |
| 346, 347 | Installed | Successful with explicit variable conflict policies |
| 469 | Installed | Successful, returns rows of plan text |

The independent static body checks still give 12 valid and three invalid
results on those 15 definitions. At 345 the signature resolves to
`SETOF public.int8_tbl` and the validator accepts the stored body. The
reference to `q1` becomes ambiguous when the query is analyzed. The
creation report stays valid even when the body report rejects the query.

## Evidence required for the compact catalog

The [Lean checker](../../../../SQLean/PLpgSQL/SuppliedRegistration.lean)
requires nonempty visible public tables, a complete empty registry with
search path `public`, and an unoccupied application routine name. It
assumes stock PostgreSQL system objects ahead of public, an ordinary
role with creation privileges, trusted PL/pgSQL, its stock validator and
`check_function_bodies` enabled. Replaying CREATE OR REPLACE in this
snapshot exercises the fresh insertion path.

The checker resolves columns in physical order against stock types and
checks each table's row and array identities. Application OIDs are local
to the model. The public signature identifies each supplied composite by
schema and name. The driver verifies the live result OID against the
relation descriptor and compares the stored definition with `pg_proc`
under a full language snapshot. Successful registration certifies the
extracted AS string. A refusal excludes installation under the same
inputs. Neither judgment predicts execution.

The [guards](../../../../Tests/SuppliedRegistration.lean) cover source
mismatches, declaration anchors, namespace conflicts and invalid cursor
operations. A missing table does not establish the absence of every
other possible type. Unresolved nominal results, anchored declarations,
additional catalog state and nonempty registries stay outside this rule.

## Replay checks

The [driver](../../../../scripts/check_regression_plpgsql_cli.py) checks
15 upstream definitions and 18 controls. The controls add 16 successful
registrations and two errors, assignment to a constant (`22005`) and a
multirow FETCH (`0A000`). Four control bodies remain deferred. The two
spellings and two catalogs give 132 typed reports and 264 direct checks.
Another 50 reports exercise cases where the catalog evidence is inadequate.
For each of the bootstrap owner and an ordinary role granted CREATE in
public, the replay makes 72 native registration attempts and 64 first
calls. These include three seeded scenarios in both spellings. The test
checks the stored owner and compares registration signatures and call
results across roles.

Run the comparison with a PostgreSQL 16.15 installation after building
`sqlean`. The optional `--registration-prior-binary` flag replays the
immediately preceding executable. The older `--prior-binary` flag checks
the separate baseline before scalar FETCH support.

```sh
python3 scripts/check_regression_plpgsql_cli.py --local-bin /usr/lib/postgresql/16/bin
```

The [empty catalog comparison](supplied-statements.json) checks 37,385
native-accepted inputs. The [verification record](verification.json)
identifies the tested sources, executables, regression drivers and reports.
