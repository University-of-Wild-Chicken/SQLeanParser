# PL/pgSQL domain checks before arguments are known

For a supported installed function, supply the same domain descriptor
used by the [concrete invocation rules](plpgsql-domain-inputs.md) and
omit `routineInvocationArguments`. An optional `routineInvocationNulls`
list gives one Boolean per input. The `domainPlanning` judgment reports a
SQLSTATE shared by every admitted call. It leaves the returned value and
the independent registration judgment open.

## A failure at different stages

Consider the upstream
[doubledecrement](../fixtures/statement_families/sources/postgres/src/test/regress/sql/domain.sql#L580).
The local starts at 1. The first subtraction assigns to the local, and
the second computes the return value. Both writes must satisfy the
domain.

```json
{
  "tables": [],
  "plpgsqlLocalBinding": {
    "schema": "public",
    "layers": ["pos_int"],
    "baseOid": 23,
    "typmod": -1,
    "notNull": true,
    "checks": ["VALUE BETWEEN 1 AND 2"],
    "default": null
  }
}
```

The only arguments that can enter are 1 and 2. At 1 the first assignment
fails. At 2 the return conversion fails. Both report `23514`, so the
checker rejects the body under these facts. Widening the upper bound to
3 leaves the decision open because the call on 3 succeeds.

An input rejected during its conversion to `pos_int` never reaches this
body. For an impossible input description, such as a required NULL
argument of a NOT NULL domain, the checker leaves the body unresolved.
The two [dom_check](../fixtures/statement_families/sources/postgres/src/test/regress/sql/domain.sql#L728)
functions instead take plain integers. Their implicit NULL initialization
can fail before either function evaluates the assignment.

## Why a finite check covers every integer

The [region construction](../SQLean/PLpgSQL/DomainRegions.lean) tracks
integer literals, VALUE and NULL through COALESCE, LEAST, GREATEST and
NULLIF. Two inputs with the same ordering against each literal give
the same truth value to each supported comparison. This property passes
through Boolean operations, truth tests, strict helpers and CASE.

For a literal k, both k and its successor start regions. The lower
int4 boundary starts the first region. The [body checker](../SQLean/PLpgSQL/DomainPlanning.lean)
also shifts the boundaries of the domain and the integer range by each
cumulative subtraction. This accounts for overflow before a write. It
checks one representative per region, plus SQL NULL when allowed.
`represented` proves coverage of the entire int4 range.
`Operation.same` proves the same outcome throughout each region.
`decideInt_iff` shows that a decision for this fragment is equivalent
to at least one admitted input and one common SQLSTATE over all admitted
inputs. Array operations inside integer CHECKs are outside this fragment.

## Text and array inputs

The remaining rules use fewer facts. A failed implicit NULL assignment
ends an array routine regardless of the elements. A fully NULL argument
list determines the text or array write sequence, including the distinction
between a NULL array and a constructed array of NULL cells. A domain
without CHECKs can also permit every such write. For array equality the
arguments have already passed their domain checks at entry. The checker
requires evidence that an input can enter, using NULL, the empty array
or a singleton containing zero as witnesses. The validity proof covers all
admitted pairs. Values use the same one-dimensional array conventions as
the concrete invocation rules.

## PostgreSQL 16.15 comparison

The [paired replay](../scripts/check_plpgsql_domain_planning_cli.py)
uses nine upstream declarations with supplied domain descriptions and
optional NULL flags. Both spellings run against PostgreSQL. The driver
also compares both assurance levels and the typed endpoint. Each
declaration and context counts once. The earlier checker deferred all
447 contexts.

| Input group | Success | NOT NULL error | CHECK error | Mixed |
| --- | ---: | ---: | ---: | ---: |
| Three doubledecrement definitions | 104 | 10 | 67 | 38 |
| Two dom_check definitions | 56 | 30 | 14 | 62 |
| Text cast | 6 | 1 | 0 | 5 |
| Array construction and overwrite | 8 | 12 | 12 | 4 |
| Array equality | 18 | 0 | 0 | 0 |
| Total | 192 | 53 | 93 | 109 |

For each of the 109 mixed cases PostgreSQL produced both a success and
a failure on admitted inputs. Sixteen included an integer overflow.
The checker leaves all 109 open. Fourteen additional controls exercise
unreachable inputs and malformed or unsupported facts. The [Lean examples](../Tests/PLpgSQLDomainPlanning.lean)
check the arithmetic, NULL and admission boundaries.
