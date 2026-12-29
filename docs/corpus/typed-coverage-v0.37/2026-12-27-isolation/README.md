# PostgreSQL 16.15 isolation statements

The [occurrence index](isolation.tsv) covers 2,339 statements from
[124 PostgreSQL isolation specifications](../../../../fixtures/postgresql-isolation-16.15/README.md).
There are 1,401 distinct SQL texts. All 2,339 have a typed AST, a static
decision and a canonical rendering that parses back to the same AST.
The [audit summary](isolation.json) separates occurrences from distinct
texts, so repeated setup commands do not inflate the number of forms.

| Independent input | Valid | Invalid | Previously unsupported | Previously untyped | Still open |
| --- | ---: | ---: | ---: | ---: | ---: |
| Fresh database, 2,339 occurrences | 1,074 | 1,265 | 60 | 2 | 0 |
| Explicit empty tables, 2,339 occurrences | 1,183 | 1,156 | 56 | 2 | 0 |
| Fresh database, 1,401 distinct texts | 381 | 1,020 | 33 | 2 | 0 |
| Explicit empty tables, 1,401 distinct texts | 466 | 935 | 30 | 2 | 0 |

Each command starts independently. An earlier setup block cannot satisfy
a later reference. The default profile assumes the documented bootstrap
database. With `{"tables":[]}` the checker can reject a reference at
table binding or use a conditional contract with explicit external
premises. A supplied catalog, session or trigger environment takes
precedence. The totals describe these judgments and do not predict
which permutations of a concurrent test will pass.

## Changes and checks

The [changes](changes.tsv) link each of the 76 affected occurrences
to a focused PostgreSQL comparison. These represent 49 different SQL
texts. They include 38 with a previously missing statement decision in at
least one profile and 11 more with an unresolved body after registration.
Every other occurrence retained its complete static report under both
profiles, for both source and canonical SQL.

* [Catalog and body checks](initial-isolation-catalog.json) cover
  missing relations in catalog queries, a stored numeric product with
  an implicit int4 cast, and series destinations including `name` with
  collation `C`. Two newly typed inline statements use [object privilege
  and tablespace AST nodes](../../../../SQLean/AdvancedSyntax.lean).
  Their [path checks](../../../../SQLean/PLpgSQL/IsolationBlock.lean)
  distinguish a caught missing relation, a skipped rename and a caught
  missing tablespace in a literal dynamic command.
* [Calls](initial-isolation-calls.json) cover notification functions,
  advisory locks, publication descriptors, series inputs and SQL-language
  function registration. [Utilities](initial-isolation-utility.json)
  cover catalog maintenance, missing TOAST targets and guarded drops.
* [Session settings](initial-isolation-settings.json) check 11 distinct
  settings commands at 36 positions and 18 controls. Four separate
  controls for unit rounding and floating-point display remain outside
  these rules. They do not occur in the pinned isolation inputs.

## Body entry

Both profiles now decide all 22 separate body judgments (20 distinct
texts), with 17 valid and five invalid occurrences. Creation or inline
compilation is reported separately. The [PL/pgSQL entry rules](../../../../SQLean/PLpgSQL/IsolationDynamic.lean)
for command arguments have checked instances for parameterized
comparisons, a one-row JSON EXPLAIN result and a discarded SELECT.
Each new runtime argument needs a matching command derivation. In
particular the void wrapper's SELECT judgment does not cover arbitrary
dynamic DDL.

The [session comparisons](initial-isolation-session.json) include a
missing custom setting before a lock request and a caught undefined
function. [Trigger comparisons](initial-isolation-trigger.json) fire
seven sites with explicit row descriptors, including a logged OLD row.
The [TOAST test](initial-isolation-toast.json) checks the same inline
block in three environments. The fresh database lacks the local type
(`42704`). In an atomic invocation the internal commit fails (`2D000`).
With the fixture types installed and a top-level invocation, a second
backend vacuumed the table while the first waited on an advisory lock.
Both spellings then reported `length(r) = 6004`. The
[Lean model](../../../../SQLean/PLpgSQL/IsolationToast.lean) assumes
that PostgreSQL preserves the copied datum across the commit.

## Rendering and scope

The [rendering comparison](rendering.tsv) records all 91 occurrences
where PostgreSQL's raw node equality test differs (77 distinct texts).
Forty involve explicit ascending order, eight involve comma joins rendered
as cross joins, three involve option literals, and 40 involve function
or inline body spelling. All statement tags, Lean ASTs, decisions,
diagnostic codes and separate body statuses agree. The full static JSON
differs at 35 default and 14 explicit positions, confined to source text
retained for the routine or inline block. These checks cannot establish
that every native execution has identical behavior.

The [verification record](verification.json) binds the input inventory,
parser, native probes and regression tests to this build. Reproduce the
isolated statement audit with a matching PostgreSQL 16.15 installation
and server headers.

```sh
python3 scripts/audit_postgresql_isolation_statements.py \
  --local-bin /usr/lib/postgresql/16/bin --require-decisions \
  --report-json .lake/postgresql-isolation-statements.json \
  --index .lake/postgresql-isolation-statements.tsv
```

The audit never executes a full specification. Focused checks use
reviewed SQL in private disposable clusters. The pinned inputs provide
bounded evidence for parser and checker coverage. Full PostgreSQL 16
syntax, arbitrary catalogs, dynamic commands and concurrent histories
remain separate obligations.
