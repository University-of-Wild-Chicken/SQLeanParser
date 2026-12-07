/* Test-only probes appended to PostgreSQL's generated procedural grammar.
 * Each fresh SQL statement owns its compiler memory and SPI context. The
 * static byte array survives a rejected compile so its SQLSTATE and last
 * attempted reduction can be read by the following statement. */
#include "executor/spi.h"

PG_FUNCTION_INFO_V1(sqlean_pl_compile);
Datum
sqlean_pl_compile(PG_FUNCTION_ARGS)
{
    char *source = text_to_cstring(PG_GETARG_TEXT_PP(0));
    PLpgSQL_function *function;

    memset(sqlean_marks, 0, sizeof(sqlean_marks));
    if (SPI_connect() != SPI_OK_CONNECT)
        elog(ERROR, "could not connect to SPI");

    function = plpgsql_compile_inline(source);
    plpgsql_free_function_memory(function);
    SPI_finish();
    PG_RETURN_VOID();
}

PG_FUNCTION_INFO_V1(sqlean_pl_marks);
Datum
sqlean_pl_marks(PG_FUNCTION_ARGS)
{
    StringInfoData buffer;
    int i;

    initStringInfo(&buffer);
    for (i = 1; i <= YYNRULES; ++i)
        if (sqlean_marks[i])
            appendStringInfo(&buffer, "%d=%d ", i - 1, sqlean_marks[i]);
    PG_RETURN_TEXT_P(cstring_to_text(buffer.data));
}

/* Return the decoded AS literal of one PL/pgSQL DO statement. This probe
 * never dispatches a utility command or calls the inline execution handler. */
PG_FUNCTION_INFO_V1(sqlean_pl_do_source);
Datum
sqlean_pl_do_source(PG_FUNCTION_ARGS)
{
    char *sql = text_to_cstring(PG_GETARG_TEXT_PP(0));
    List *parsed = raw_parser(sql, RAW_PARSE_DEFAULT);
    Node *stmt;
    ListCell *cell;
    char *body = NULL;
    char *language = NULL;

    if (list_length(parsed) != 1)
        elog(ERROR, "expected exactly one DO statement");
    stmt = linitial_node(RawStmt, parsed)->stmt;
    if (!IsA(stmt, DoStmt))
        elog(ERROR, "expected a DO statement");
    foreach(cell, castNode(DoStmt, stmt)->args)
    {
        DefElem *option = lfirst_node(DefElem, cell);

        if (strcmp(option->defname, "as") == 0 && body == NULL)
            body = strVal(option->arg);
        else if (strcmp(option->defname, "language") == 0 && language == NULL)
            language = strVal(option->arg);
        else
            ereport(ERROR, (errcode(ERRCODE_SYNTAX_ERROR), errmsg("unexpected or repeated DO option")));
    }
    if (body == NULL || (language != NULL && strcmp(language, "plpgsql") != 0))
        elog(ERROR, "expected a PL/pgSQL body");
    PG_RETURN_TEXT_P(cstring_to_text(body));
}
