# ALTER TEXT SEARCH

A caller that supplies only a table list has given no dictionary, configuration or parser inventory. The [conditional contract](../SQLean/TextSearchContract/Prerequisites.lean) describes the target path, distinct requested token names, ordered dictionary paths, option names and any mapping guard. For a supplied inventory, the ownership, lookup, edit and successor requirements together with a well-formed input are equivalent to a transition certificate.

A repeated token in an assignment requests one change. A repeated dictionary still occupies each position written. DROP MAPPING IF EXISTS can skip a missing mapping for a known token. The guard does not make an unknown token valid.

The [native replay](../scripts/check_text_search_pairs_cli.py) checks both spellings of 29 generated commands, comparing SQLSTATEs and successful dictionary and configuration rows. A [fixture](../fixtures/postgresql_grammar/oracle/token_names.c) supplies two token names through the parser's LEXTYPES callback. No document processing is involved.

| Independent starting catalog | Valid | Invalid |
| --- | ---: | ---: |
| Targets absent | 0 | 29 |
| Stock parser | 7 | 22 |
| Test parser, unmapped tokens | 26 | 3 |
| Test parser, existing mappings | 24 | 5 |
| Same mappings, role without ownership | 0 | 29 |

Every pair succeeds in at least one catalog and fails in another. The 29 compact judgments therefore remain conditional.
