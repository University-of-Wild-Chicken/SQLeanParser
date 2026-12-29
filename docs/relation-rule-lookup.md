# ALTER from rewrite and table inventories

`ALTER TABLE t DISABLE RULE audit` can use the same `tables` and
`ruleState` that describe a [CREATE RULE](../SQLean/RuleContract/Spec.lean)
target. The actor must own the visible ordinary table, either directly or
through effective privileges. When the rule exists, the result carries
the [settings update](relation-lookup.md) and the replacement
`outputRules` list. For a table in `public`, the update looks like this.

```json
{"schema":"public","name":"t","ruleName":"audit","ruleMode":"D"}
```

Replace `ruleState.rules` with `outputRules` to reuse that inventory.
The list retains rule order, definitions, events and the other targets.
Changing a mode to its current value can leave every observed field
unchanged. An absent rule gives `42704` when the target's rule inventory
is complete. A missing inventory leaves that question open.

## Required observations

* Each table has a schema. An unqualified lookup without `tableNamespace`
  needs one explicit `exposeUnqualified: true` for the requested name,
  on the first registered match in the effective search path. A qualified
  lookup uses the specified usable schema. Database qualification needs
  the database from `ruleState`. Protected objects, temporary namespaces
  and contradictory registrations fall outside this projection.
* `tableNamespace` closes all relation names on the search path,
  including implicit `pg_catalog`. It can establish a missing target
  even with unrelated registered tables. A miss produces `42P01` or a
  successful `IF EXISTS` skip. A hit alone cannot establish ownership.
* A coherent `tableStorage` with `tableNamespace` can identify an owned
  permanent ordinary heap through a `simpleParents` entry and matching
  permanent `stored` row without a partition key or bound. This supports
  an inert leading `SET LOGGED`, including a following rule change when
  `ruleState` is present. No children, physical column positions or
  trigger privileges are inferred from this entry.
* Nonrecursive heap settings include row security, `SET WITHOUT OIDS`
  and replica identities `DEFAULT`, `FULL` and `NOTHING`. A two-action
  ALTER beginning with `SET LOGGED` on an owned view or materialized view
  fails with `42809` before the second action. This check also works with
  the existing isolated `relationSettings` or
  [ownership inventories](relation-owner-lookup.md).
* The original full ALTER contracts retain priority. The projection
  assumes stable PostgreSQL 16.15 names, effective privileges and one
  consistent catalog snapshot with no concurrent DDL or event triggers.
  Column operations, trigger recursion, nontrivial persistence rewrites
  and tablespace-wide moves require separate facts.

## Lean guarantees

In [RelationRuleLookup.lean](../SQLean/RelationRuleLookup.lean),
`absent_in_completion` rules out a visible row in every completion covered
by a decoded namespace miss. `Changes.admin_decision` proves that either
superuser bit yields the same decision with the supplied effective
ownership. `Changes.Checked.agrees` relates that decision to the full
settings transition for every matching inventory. `rule_patch` proves that
projecting the updated rewrite rows gives the same rule switches as
patching the full relation. `Commands.Choice.agrees` proves the first
error for mixed actions against the relation alteration evaluator.
The two checked judgments also prove failure exclusion and unchanged
success under their stated premises. These claims assume the registered
observations are accurate.

## PostgreSQL 16.15 replay

[The replay](../scripts/check_relation_rule_lookup_cli.py) takes `--binary`
and `--local-bin`. Add `--baseline` for the preceding executable. The same
pinned source and canonical text run under rollback in both modes. Both
forms must have matching typed ASTs, declarative reports, checked reports
and native observations. The digest includes ordered command identities,
SQLSTATEs, the pre-state, and successful settings and rewrite post-states.

| Registration | Cases |
| --- | ---: |
| Unprivileged target in the rewrite catalog | 190 |
| Nonempty table catalog with a closed namespace miss | 190 |
| View settings | 82 |
| 27 mixed alterations on views and materialized views across five inventories | 270 |
| Missing rule, present rule and inherited owner | 75 |
| Stored simple parent | 34 |
| Stored simple parent with rewrite rows | 42 |
| Additional schema-qualified, database-qualified and same-name rule cases | 5 |
| **Total** | **888** |

The first 883 registrations reuse 190 distinct generated pairs, comprising
108 relation alterations and 82 settings. The 15 tablespace cases in the
reviewed cohort are excluded. All 888 registrations were unsupported in
the baseline. The new checker agrees with 104 successes, including 42
observed changes, and 784 failures. The failures comprise 190 `42501`,
5 `42704`, 417 `42809` and 172 `42P01` results. An additional 28 controls
stay unsupported. The counts describe the specified inventories. An
empty `tables` array alone still leaves the generated targets open.
