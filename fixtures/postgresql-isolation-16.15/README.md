# PostgreSQL 16.15 isolation test inputs

The 124 files under [specs](specs/) and the [schedule](isolation_schedule)
are unmodified copies of PostgreSQL's
[isolation suite at f0595c3](https://github.com/postgres/postgres/tree/f0595c3d839debdb140903621c1b44a4f4d86256/src/test/isolation).
The upstream [COPYRIGHT](COPYRIGHT) applies to these files.

The GitHub codeload archive for commit
`f0595c3d839debdb140903621c1b44a4f4d86256` had SHA-256
`dd1652d7ddd62263eb58f46b56232082a0962452dcc6b9d86dd063f761697f59`.
To reproduce the inputs, copy `COPYRIGHT` from its root, and
`isolation_schedule` and every `specs/*.spec` from `src/test/isolation`.
The directory includes two prepared-transaction specifications absent
from the 122 scheduled tests.

The [audit](../../scripts/audit_postgresql_isolation_statements.py)
extracts SQL from setup, teardown and step blocks. It preserves file
offsets and statement ordinals. It passes each command independently to
the parser and compares raw syntax against PostgreSQL 16.15. It never
runs a schedule or sends the full scripts to a server. Separate native
checks exercise reviewed examples in disposable local clusters.
