/* PostgreSQL 16.15 only. Parse and analyze a reviewed PL/pgSQL expression
 * with no PL hooks or parameters. No query rewriting, planning or execution. */
#include "postgres.h"
#include "fmgr.h"
#include "nodes/nodeFuncs.h"
#include "parser/parser.h"
#include "parser/analyze.h"
#include "utils/builtins.h"
#include "utils/json.h"

PG_MODULE_MAGIC;
PG_FUNCTION_INFO_V1(sqlean_analyze_expression);

Datum
sqlean_analyze_expression(PG_FUNCTION_ARGS)
{
    char *src = text_to_cstring(PG_GETARG_TEXT_PP(0));
    List *parsed = raw_parser(src, RAW_PARSE_PLPGSQL_EXPR);
    RawStmt *raw;
    SelectStmt *select;
    Query *q;
    ListCell *cell;
    StringInfoData out;

    if (list_length(parsed) != 1 || !IsA(linitial(parsed), RawStmt))
        elog(ERROR, "expected one raw expression");
    raw = castNode(RawStmt, linitial(parsed));
    if (!IsA(raw->stmt, SelectStmt))
        elog(ERROR, "expected a SELECT fragment");
    select = castNode(SelectStmt, raw->stmt);
    if (select->intoClause || select->withClause || select->op != SETOP_NONE)
        elog(ERROR, "unexpected expression query form");

    q = parse_analyze_fixedparams(raw, src, NULL, 0, NULL);
    if (q->commandType != CMD_SELECT || q->hasModifyingCTE || q->utilityStmt)
        elog(ERROR, "expected SELECT analysis");
    initStringInfo(&out);
    appendStringInfoChar(&out, '[');
    foreach(cell, q->targetList)
    {
        TargetEntry *entry = lfirst_node(TargetEntry, cell);
        if (entry->resjunk)
            continue;
        if (out.len != 1)
            appendStringInfoChar(&out, ',');
        appendStringInfoChar(&out, '[');
        escape_json(&out, entry->resname);
        appendStringInfo(&out, ",%u,%d,%u]", exprType((Node *) entry->expr),
                         exprTypmod((Node *) entry->expr), exprCollation((Node *) entry->expr));
    }
    appendStringInfoChar(&out, ']');
    PG_RETURN_TEXT_P(cstring_to_text(out.data));
}
