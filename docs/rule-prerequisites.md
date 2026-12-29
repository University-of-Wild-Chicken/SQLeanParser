# Rule definitions with a partial catalog

PostgreSQL reserves `_RETURN` for a view's read rule. That rule must be unconditional, use `INSTEAD` and contain a single query. The [Lean proof](../SQLean/RuleContract/Prerequisites.lean) extracts these requirements from successful rule installation. It also excludes that name for other events.

When the caller supplies only a table list, `rule.return_rule` excludes 19 of the 22 generated commands. The three remaining definitions require `ruleState`. The [paired replay](../scripts/check_rule_production_pairs_cli.py) checks the original and rendered commands with a table, a view, an existing rule and a reader role. For successful commands it compares the installed rules before rollback.

The first server error can depend on privileges, target kind or action analysis. With a view target, six data modification actions fall outside ordinary mutation analysis. The rule shape still excludes successful installation in these cases. The checker reports that reason without predicting the first SQLSTATE.
