# Procedure calls and registry-backed removal

Of nine direct CALL and single-routine DROP pairs, eight require a complete `routineRegistry`. Their contracts retain named and positional arguments or the exact requested input types. Lean proves that a removed identity requires both drop permissions and that aggregate invocation syntax, including CALL (*), excludes a procedure certificate. Lookup can still fail before the syntax is rejected. In a scalar-only registry, stock implicit casts can also rule out every overload before the procedure-kind check.

`scripts/check_call_production_pairs_cli.py` compares both spellings against empty, procedure-only, function-only and mixed inventories. It checks the chosen procedure input descriptor and the surviving installed definitions after DROP. The existing explicit dependency inventory remains available through `routineDropState`.
