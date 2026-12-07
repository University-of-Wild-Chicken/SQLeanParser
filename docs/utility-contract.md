# PostgreSQL utility command contract

The `sqlean-pg16-utility-v0.1` profile certifies the operands and empty result descriptor of five PostgreSQL 16.15 utility families. Each command has its own typed constructor. No constructor takes a parameter. The source grammar alternatives are in the pinned [gram.y](../fixtures/postgresql_grammar/source/src/backend/parser/gram.y).

- `LISTEN channel` and `UNLISTEN channel` carry the parsed channel name. `UNLISTEN *` has a separate representation from `UNLISTEN "*"`, which names a channel consisting of a single asterisk.
- `NOTIFY channel` and `NOTIFY channel, payload` distinguish omission from an empty string. The profile checks the decoded UTF-8 payload length against PostgreSQL's 8 KiB block configuration, which admits up to 7,999 bytes. A hand-built channel must contain 1 to 63 UTF-8 bytes. The operands exclude NUL. [PostgreSQL notification limits](https://github.com/postgres/postgres/blob/f0595c3d839debdb140903621c1b44a4f4d86256/src/backend/commands/async.c#L153-L161)
- `CHECKPOINT` has no operands. `DISCARD` takes `ALL`, `TEMP`, `TEMPORARY`, `PLANS` or `SEQUENCES`. PostgreSQL and SQLean normalize `TEMPORARY` to the same target as `TEMP`.

The typed parser consumes the PostgreSQL lexer's decoded identifier and string tokens. The profile assumes UTF-8, standard-conforming strings and the default 64-byte identifier buffer. Unquoted identifiers fold ASCII uppercase. Quoted and Unicode identifiers retain case. Clipping stops before a UTF-8 code point that would cross the 63-byte name limit. Keyword channel names follow the grammar's `ColId` categories. Payloads support ordinary, escape, dollar-quoted and Unicode strings, including PostgreSQL's continuation and `UESCAPE` rules. The source grammar report still retains original spellings and byte offsets. [Lexer](../SQLean/PostgresGrammar/Lexer.lean) · [Typed parser](../SQLean/UtilityParser.lean)

The independent judgment proves that every admitted command has zero result columns and zero parameter occurrences. The checker constructs a derivation, and `check_complete` proves that it accepts every command satisfying the judgment. The identity and PostgreSQL renderers print quoted channels and ordinary string literals. A rendering certificate ties the canonical SQL to the original typed command through the public parser. The SQLite parser rejects these PostgreSQL utility commands. [Validity rules and completeness](../SQLean/UtilityContract.lean) · [Rendering certificates](../SQLean/UtilityRendering.lean)

Execution depends on privileges, transaction and recovery state, queue resources and session state. For example, PostgreSQL checks permission to perform a checkpoint and rejects `DISCARD ALL` inside a transaction block. The contract leaves these effects external. `DISCARD TEMP` and `DISCARD ALL` can remove temporary relations. The independent contract reports only the output descriptor. The older checked API that must return a concrete next catalog requires a fresh snapshot for those commands when its supplied catalog contains tables. [PostgreSQL utility dispatch](https://github.com/postgres/postgres/blob/f0595c3d839debdb140903621c1b44a4f4d86256/src/backend/tcop/utility.c) · [PostgreSQL DISCARD implementation](https://github.com/postgres/postgres/blob/f0595c3d839debdb140903621c1b44a4f4d86256/src/backend/commands/discard.c)

The native gate checks twelve unchanged statements already in the source registry. These comprise three LISTEN, two UNLISTEN, three NOTIFY, one CHECKPOINT and three DISCARD examples. Separately authored native checks exercise each grammar alternative, observed channel names and delivered payload strings, the byte-length boundary, and privilege and transaction failures. This leaves the release target of fifty unchanged sources per family open. [Regression tests](../Tests/UtilityContract.lean) · [Native and source gate](../scripts/check_utility_cli.py)

```sh
lake build --wfail
lake exe sqlean --assurance contract "NOTIFY jobs, 'queued';"
lake exe sqlean --render-assurance postgres 'UNLISTEN "*";'
python3 scripts/check_utility_cli.py --local-bin /path/to/postgresql-16/bin
```
