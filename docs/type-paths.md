# Type lookup from names and partial ownership records

A caller can supply `tables: []`, `tableNamespace` and one ownership inventory in the same schema file. The inventory can be `objectOwners`, `renameState.owners` or `catalogObjects.inventory.owners`. Include a `closedNames` list in the owner state, even when empty. The effective search paths must agree, include `pg_catalog` and have no temporary schemas. Each enclosing registration must pass its own checks. The result assumes a single, stable PostgreSQL 16.15 session.

The namespace inventory supplies complete relation and type names on the path. The ownership inventory can omit the identities of shadowed types. For example, suppose the path is `app, public, pg_catalog`, `app.d` is a domain and `public.d` is an enum.

* A lookup of `d` can use the row for `app.d` alone. If only the row for `public.d` is present, the lookup stays open.
* A lookup of `public.d` can use the enum row without the domain row. A three-part reference must also name the registered database.
* A lookup of `d[]` needs the array row reached by the domain's `typarray` link. PostgreSQL can choose a different name when `_d` is taken.
* With no matching name anywhere on the path, the checker can report `42704`. An unlisted schema, conflicting paths or an ambiguous row cannot support this conclusion.

[TypePath](../SQLean/ObjectOwnerContract/TypePath.lean) records which schemas were skipped and where the lookup stopped. `Bound.lookup_agrees` proves that every completed inventory preserving the path, accessible schemas, known rows and name absences gives the same closed lookup. The result concerns a single spelling. No additional global closure is exported.

## Statement effects

`ALTER TYPE` and `ALTER DOMAIN` use the existing ownership transition. A transfer of a domain or enum needs its implicit array row. Success returns updated ownership and ACL grants for both rows. Transferring a composite or range can also affect an unregistered relation or multirange, so the checker can defer that transfer even when the type is known.

`COMMENT ON TYPE` and `COMMENT ON DOMAIN` use the checked object address and authorization rules. With an owner or rename inventory the result specifies the affected `pg_description` address and replacement value. The existing description is unknown. A complete `catalogObjects` input uses the full catalog checker.

## PostgreSQL comparison

The [native replay](../scripts/check_type_paths_cli.py) runs original and canonical SQL in a local PostgreSQL 16.15 cluster. For the type-name parser it compares the OID, type modifier and SETOF flag through the PostgreSQL type lookup entry point. For ownership changes it compares the entire observed successor, including array owners and grant lists. For comments it reads the description back at its actual OID.

| Supplied inputs | Accepted | Rejected | Deferred |
| --- | ---: | ---: | ---: |
| 349 names before creating a user type | 3 | 346 | 0 |
| Same names after creation | 349 | 0 | 0 |
| 40 ownership statements, two actors, three inventory formats | 54 | 180 | 6 |
| 24 comments, two actors, two inventory formats | 26 | 70 | 0 |

All 1,034 cases were deferred under the preceding parser with these inputs. The 698 type observations use the same 349 fragments that remain open with only an empty table list. The first three successes refer to visible built-in types. Extra shadowing, mismatch and missing-array controls are outside these counts.
