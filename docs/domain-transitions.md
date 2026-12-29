# Domain definitions and changes

```sql
CREATE DOMAIN price AS numeric(8,2) DEFAULT '12.12';
ALTER DOMAIN quantity ADD CONSTRAINT positive CHECK (VALUE > 0);
```

With an explicit empty table list, the first check resolves a stock
numeric type and registers both `public.price` and `public._price`.
The second check starts from an independent catalog in which
`public.quantity` has been created over integer. The constraint passes
because there are no stored values to violate it. In a fresh database
without that domain, PostgreSQL returns `42704`. With a dependent
column containing −1, it returns `23514`.

## Numeric defaults

PostgreSQL stores the transformed expression before applying the domain
precision and scale to any value. The checker preserves the source type,
explicit unary plus and the scale of a fixed decimal. Examples for
`numeric(8,2)` are shown below.

| Written default | Stored expression |
| --- | --- |
| `0` | `0` |
| `+0` | `(+ 0)` |
| `'0'` | `'0'::numeric` |
| `-1` | `'-1'::integer` |
| `2147483648` | `'2147483648'::bigint` |
| `'001.2300'` | `1.2300` |
| `'-0.00'` | `0.00` |

The [numeric replay](../scripts/check_numeric_domain_defaults_cli.py)
compares 104 signed or numeric defaults through both CLI assurance
levels, including integer boundaries, quoted input and exponents.
Creating a `numeric(4,2)` domain with `DEFAULT 1234.56` succeeds.
Inserting a row that evaluates that default raises `22003`. Arbitrary
expressions and unrecognized text inputs can still defer.

## What the result assumes

The [Lean checker](../SQLean/WrittenDomainContract/Transitions.lean)
runs only for a pending domain judgment with `{"tables":[]}` and
optionally an empty `rawModeVariables` array. The caller can still
supply an explicit domain inventory. The compact result keeps the
original prerequisites in `staticContract` and reports the conditional
state change in `domainTransition`.

The bootstrap superuser has CREATE and USAGE on the target schema.
The search path starts with implicit `pg_catalog`, followed by `public`.
Stock PostgreSQL 16.15 scalar types, functions and collations are
available. A qualified creation target can use a separate schema
without adding it to the search path. The logical schema `pg_temp`
denotes this backend's private temporary namespace.

- CREATE assumes an unoccupied target and no user types, functions
  or sequences. A missing base type, collation or function can prevent
  registration. A sequence name cast to regclass must resolve when
  PostgreSQL analyzes the default.
- ALTER assumes a domain over `pg_catalog.int4` with no constraints,
  default, dependents or stored values. The checker first certifies
  the CREATE transition for this domain, including its implicit array.
  A different base type or an existing constraint can change the result.
- The caller sees the relevant type and domain rows before and after,
  along with closed routine names and the SQLSTATE on failure. A
  successful transition determines a unique successor and checks the
  domain's link to its implicit array. Refusals leave the input intact.

For example, in the projected integer domain, a subscript on VALUE
fails with `42804`. Field notation `(VALUE).r` fails with `42809`
when the function lookup is closed and no applicable `r` exists.
The [expression checker](../SQLean/WrittenDomainContract/Spec.lean)
keeps an unresolved field lookup open when the routine inventory is
insufficient. A composite domain with an integer field named `r` can
accept the same expression.

## PostgreSQL 16.15 replay

The [differential check](../scripts/check_domain_transitions_cli.py)
verifies source and canonical SQL in isolated transactions. For
each success it compares the type, schema, owner, modifier, dimensions,
collation, default, nullability, array identity, constraint names,
expressions and validation flags. For a refusal it compares the
SQLSTATE and checks that the catalog is unchanged after rollback.

| Upstream statements | Valid | Invalid |
| --- | ---: | ---: |
| CREATE DOMAIN | 73 | 36 |
| ALTER DOMAIN | 20 | 13 |

The same check covers 57 generated probes separately. Additional trials
vary dependent values, validation timing and the base type. For instance,
NOT VALID permits installation before a scan and VALIDATE CONSTRAINT
then detects the failing row.

```sh
python3 scripts/check_domain_transitions_cli.py --binary .lake/build/bin/sqlean \
  --local-bin "$PG_BIN" --report-json .lake/domain-transitions.json
```
