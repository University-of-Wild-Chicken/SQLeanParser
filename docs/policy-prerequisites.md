# Row policy predicates

The [predicate proof](../SQLean/RowPolicyContract/Prerequisites.lean) rules out a decimal literal on its own in either `USING` or `WITH CHECK`. Every successful policy certificate derives a Boolean predicate for each present clause. The proof covers the ordinary and composite predicate rules.

The [paired replay](../scripts/check_policy_production_pairs_cli.py) keeps the 128 earlier `DEFAULT` rejections among 143 generated pairs. The table list alone excludes two more with `policy.decimal`. The 13 remaining pairs identify their `privilegeState` and `policyState` dependencies. The replay compares native errors and policy rows in four catalogs and checks a Boolean column named `between` separately. Two expressions spelled `NOT BETWEEN` succeed with that column.
