# PostgreSQL 16 catalog checks before object lookup

The `sqlean-pg16-catalog-checks-v0.1` profile refines selected utility commands with an explicit table snapshot. It requires an ordinary `tables` object with no additional state keys. Richer snapshots continue through their existing contracts.

| Command | Earliest determined check |
| --- | --- |
| `ALTER DATABASE` | Duplicate flags or a connection limit token too large for the parser produce `42601`. A decoded limit below −1 produces `22023`. Both checks precede database lookup. |
| `CREATE CAST ... WITHOUT FUNCTION` | Incompatible physical layouts of recognized stock PostgreSQL 16.15 scalar types produce `42P17` before duplicate-cast detection. The type lengths, pass-by-value flags and alignments use the pinned 64-bit server. |
| `CREATE FOREIGN TABLE` | Repeated fields produce `42701`. When the supplied catalog explicitly contains a table of the same name in public, the collision produces `42P07` before a bad integer default is analyzed. |
| `TRUNCATE` | A first target qualified as a known stock view or index produces `42809`. Its kind is conditional on the documented stock catalog inventory. |

A missing table in an application snapshot cannot establish absence of an index, sequence or conflicting row type. In that case a bad foreign-table default supplies a conditional `42804` under `staticContract` and the outer status stays unsupported. A three-part TRUNCATE target similarly requires confirmation of the current database. For a quoted void SQL function or procedure, the outer creation judgment continues to require the language and registration catalog. Its nested contract records the utility failure at invocation.

`scripts/check_supplied_catalog_checks_cli.py` tests both source and rendered commands, including conflicting casts, shadowing tables and SQL routine calls, in a private PostgreSQL 16.15 server with forced rollback. The database-transition and cast-input gates retain their independent native comparisons, including the system-object tests.
