# PostgreSQL 16.15 adjacent grammar rules

The [pair audit](../scripts/check_postgresql_pair_boundary.py) accounts for every
position where a PostgreSQL production can have a particular child production.
It uses the six raw parser entry modes. For example, a rule with two expression
operands has two different positions. The grammar accepts a concrete token
sequence when its LR parser can finish a derivation. PostgreSQL can still
reject the sequence in a semantic action, before name lookup or type checking.

| Positional pairs in the pinned grammar | Count |
| --- | ---: |
| Candidates from the grammar right-hand sides | 24,266 |
| Excluded by resolved LR actions | 3,258 |
| Excluded by the source token filter for WITH | 15 |
| Excluded by the source token filter for NOT | 8 |
| Remaining pairs with a checked source derivation | 20,985 |

## How the audit bounds the set

For each production, the audit starts at every LR state with a reduction
for that production. A default reduction applies only on lookaheads left
after explicit errors, shifts and reductions. Walking the right-hand side
backwards through the shift and goto tables gives possible starting
states. This includes the empty path for nullable productions.

A nonterminal whose derivations cannot start with an empty reduction
must begin by shifting a token from its FIRST set. The audit requires
such a shift to be available. To stay conservative, it skips this check
if any leftmost chain can reach an empty production.

A parent can use a child only if traversing the parent prefix reaches a
possible starting state for the child. The lookahead used to reduce the
child must be possible at the start of the remaining parent suffix.
An empty suffix yield also permits the parent reduction lookahead.
These are necessary conditions. The audit then checks source examples
for every surviving pair.

The source scanner creates WITH_LA only before TIME or ORDINALITY.
Neither can follow the opt_with production at issue. Prefix NOT_LA
requires BETWEEN, IN, LIKE, ILIKE or SIMILAR next. Eight child alternatives
cannot begin with any of these. Both checks inspect the pinned token filter.
They apply to source SQL. A caller supplying tokens directly can bypass
the filter.

## What the examples establish

The original [18,429 probes](../scripts/check_postgresql_production_pairs_cli.py)
exercise 20,892 positional pairs. A further 93 fragments exercise the rest.
Three protect a join on the right with parentheses. Ninety vary the operator
before ANY to control precedence. Every new fragment was accepted by the
native raw parser. All 93 receive typed ASTs. They are syntax probes and
all receive a negative static judgment under the explicit empty environment.

In this combined generated population, 19,624 pairs occur on at least one
native success and 1,361 occur only on native rejections. The latter count
can shrink with different examples. The result covers individual adjacent
reductions, including error paths. It leaves open longer combinations,
token values, arbitrary nesting, renderer equivalence and static contracts.

## Quantified operators

PostgreSQL groups the following expressions differently.

```sql
SELECT 1 + 2 * ANY (SELECT 3);
SELECT 1 * 2 + ANY (SELECT 3);
```

In the first expression the left operand of * ANY is 2. In the second
the left operand of + ANY is the product of 1 and 2. The typed parser
uses the bare arithmetic operator's precedence. A qualified operator
written with OPERATOR(...) keeps PostgreSQL's general operator precedence.

The [grouping check](../scripts/quantified_precedence.py) compares 258
expressions with both explicit parenthesizations. PostgreSQL raw-tree
equality selects 168 left and 90 right groupings. The typed AST must agree
with the selected grouping and differ from its opposite. PostgreSQL must
also reproduce the original raw tree on the canonical SQL for all 774
statements. These comparisons do not execute the expressions.

The [checkpoint](corpus/typed-coverage-v0.37/2026-12-22-pair-boundary/README.md)
records the before and after populations separately. Neither the native
examples nor the LR filtering algorithm prove general equality of the two
parsers.
