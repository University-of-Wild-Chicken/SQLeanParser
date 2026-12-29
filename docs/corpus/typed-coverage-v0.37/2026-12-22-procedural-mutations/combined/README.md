# Returning rows from a mutation

The [replay](probe.py) repeats the [previous comparison](../../2026-12-22-copy-and-signatures/combined/README.md)
with the same 16 mutations, two read controls, six contexts and
private database setup. Each original and rendered statement must
produce the expected rows and leave the expected table contents before
rollback. A function is invoked after creation. Each DO block records
its local values in a table.

| Result out of 108 | Previous | Current |
| --- | ---: | ---: |
| Accepted by PostgreSQL 16.15 | 108 | 108 |
| Parsed to a typed AST | 70 | 108 |
| Canonical SQL reproduced the observed result | 70 | 108 |
| Canonical SQL reparsed to the identical AST | 58 | 96 |

The [case records](results.json) preserve the two parser hashes and
the previous report hash. All 38 new typed trees replay exactly.
All 70 previous trees and canonical spellings are unchanged. For
twelve SQL functions, the retained quoted source changes when rendered.
Their typed bodies match.

The [body comparison](../../../../plpgsql-mutation-rows.md) tests
static judgments separately. The [checkpoint](../README.md#reproduction)
lists the commands to regenerate both comparisons.
