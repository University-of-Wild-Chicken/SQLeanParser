# PL/pgSQL record descriptor alternatives

A scalar function can return an anonymous record with a different descriptor for each input. For example, the upstream `make_record(n int)` in `select_parallel.sql` returns one to four integers for selectors 1 through 4 and five integers otherwise. A target-list expression can consume any of those records. A one-column FROM consumer accepts only the first case.

```sql
SELECT make_record(NULL);
SELECT * FROM make_record(1) AS t(a int);
SELECT * FROM make_record(2) AS t(a int);
```

The first query returns `(1,2,3,4,5)`. The second returns 1 and the third raises `42804`.

## Scope and decision

The [checker](../SQLean/PLpgSQL/RecordAlternatives.lean) reuses the [concrete invocation plans](../SQLean/PLpgSQL/ConcreteEntry.lean) for functions of a single int4 argument. It recognizes a simple CASE returning literal rows and a greater-than IF with a fresh RECORD variable assigned by literal SELECT INTO in both branches. Each assignment must lead directly to a whole-row RETURN or a sequence of RETURN NEXT statements. Labels, including duplicates, are immaterial in that position. A field read, query filter or table reference prevents this rule from applying.

The checker partitions all possible inputs, including NULL. For CASE it tests the listed keys and the unmatched case, preserving first-match order. For IF it tests both sides of the threshold when reachable. The int4 maximum removes the THEN branch of `n > 2147483647`. Lean proves that each represented tuple is reachable and every allowed input selects a represented tuple. The `recordAlternatives.reachableOids` list gives the distinct ordered field types in that image.

* With a supplied `tables` array and no further call information, an anonymous scalar record follows the [ordinary record rule](plpgsql-records.md). Any later caller requesting concrete fields must match the returned descriptor. A set of anonymous records still needs a materialization context.
* With `routineResultContext` set to `target-list`, the scalar case is valid. A set of anonymous records fails with `0A000`.
* With `plpgsqlExpectedRecord`, the caller supplies a concrete descriptor. The checker compares the count, positions, types and required modifiers for every reachable row. All matches imply validity. All mismatches imply `42804`. Mixed outcomes remain unsupported.
* A single `routineInvocationNulls` flag restricts the domain to NULL or non-NULL selectors. A supplied `routineInvocationArguments` vector requires an explicit consumer and must agree with any null flag. Existing concrete call certificates take precedence.

`Certificate.valid_iff` states the universal compatibility criterion. `Certificate.refuted` excludes compatibility for each allowed selector on a uniform refusal. The `disagreement` theorem supplies two allowed inputs with different outcomes when no common verdict exists. These results concern the recognized plan after successful installation. The separate creation report and the initial database profile retain their own assumptions.

## Regression evidence

The [PostgreSQL 16.15 gate](../scripts/check_plpgsql_record_alternatives_cli.py) pins three original routines and two variants, their canonical forms and 38 contexts. It checks both assurance tiers and the typed script, then makes 210 native calls in rollback transactions. It decodes `record_send` to compare field OIDs and checks SQLSTATEs for failed calls.

Of 32 previously unsupported contexts, 11 now pass, nine fail with `42804`, two fail with `0A000` and ten controls remain unsupported. The other six contexts exercise a previous branch-insensitive rejection. For both `test_ret_rec_dyn` and `test_ret_set_rec_dyn`, three int4 fields fit selector 11 but fail on NULL. The descriptor alone leaves both outcomes possible.

In the 585 direct PL/pgSQL definitions and DO blocks under `{"tables":[]}`, exactly two former deferrals become valid at this checkpoint. They are `plpgsql.sql` line 1545 and `select_parallel.sql` line 353. The set-returning routine at `plpgsql.sql` line 1526 remains deferred in that context. The [Lean tests](../Tests/PLRecordAlternatives.lean) also check duplicate keys, unreachable arms, selector endpoints, mixed compatibility and exclusions.
