# Missing rewrite rule and row policy targets

With `{"tables":[]}`, the following statements require a table or other
relation named `items`. The supplied inventory must cover the effective
search path, including temporary relations, views and partitions.

```sql
CREATE RULE suppress AS ON INSERT TO items DO INSTEAD NOTHING;
CREATE POLICY visible ON items USING (true);
ALTER POLICY visible ON items TO absent_role;
```

Under these conditions, the first command receives
`rule.missing_relation` and the other two receive
`policy.missing_relation`. Each report identifies the missing relation
and includes its catalog assumptions. A missing prerequisite rules out
registration. It does not predict PostgreSQL's first error. For example,
PostgreSQL 16.15 can report `42704` for an unknown policy role before
looking up the table. Schema access can also fail first.

## Proof and boundaries

The [Lean specification](../SQLean/RulePolicyTarget/Spec.lean) derives a
required visible relation from each successful certificate. Rule lookup
selects a target in the searched namespaces. Consistency of the rule
inventory binds that target to a table descriptor. A policy certificate
requires exactly one table matching its name and visibility, with the
same identity as the ownership lookup. The exclusion proofs allow richer
inventories so long as the supplied names cover the relevant visible
relations.

The [checker](../SQLean/RulePolicyTarget/Checker.lean) uses the
[compact lookup](../SQLean/ClosedAlter/Checker.lean). It protects
PostgreSQL catalog names and named key indexes. A matching name in
another schema can still leave a lookup open. So can an overlength
identifier, a special schema or an additional catalog field. When the
relation is present, ownership, rules, roles and policies can determine
whether registration succeeds. A full snapshot uses the ordinary
[rule](../SQLean/RuleContract/Spec.lean) or
[policy](../SQLean/RowPolicyContract/Spec.lean) contract.

## PostgreSQL comparison

The [regression check](../scripts/check_rule_policy_targets_cli.py)
replays 142 accepted rule statements and 124 accepted CREATE or ALTER
POLICY statements from the PostgreSQL 16.15 sources. A fresh cluster
raises the following errors on the 263 new rejections.

| Statement | Missing relation | Unknown role | Missing schema |
| --- | ---: | ---: | ---: |
| CREATE RULE | 140 | 0 | 0 |
| CREATE or ALTER POLICY | 102 | 18 | 3 |

Two rules and one policy reference `pg_description`. PostgreSQL rejects
those commands with `42501` on the stock catalog. A temporary table can
shadow that name, so the supplied table list leaves them undecided.

A separate replay covers 22 generated rule inputs and 143 generated
policy inputs. Three rules and 13 policies gain target rejections. The
other 149 structural rejections keep their previous outcomes. The
[rule inventory checks](../scripts/check_rule_production_pairs_cli.py)
and [policy inventory checks](../scripts/check_policy_production_pairs_cli.py)
also compare catalog changes and errors when the target is present.

## Supplied tables with an empty public routine registry

An explicit empty `routineRegistry` with search path `["public"]`
can accompany the same ordinary public tables. The
[supplied target checker](../SQLean/SuppliedTargets.lean) verifies
the registry and checks that removing it from the input preserves
the decoded table descriptors. It then uses the same missing-target
proof and catalog conditions as the tables-only lookup. This
specialization requires an admissible rule or policy and a nonempty
inventory of visible public tables.

The [regression replay](corpus/typed-coverage-v0.37/2026-12-31-closed-targets/README.md)
uses rule `r7` from PostgreSQL's `rules.sql`. With no `rules_src`,
the event relation is missing. With `rules_src` present, a missing
`rules_log` in the action can still produce SQLSTATE `42P01`.
Only the first case establishes the missing-target proof.
