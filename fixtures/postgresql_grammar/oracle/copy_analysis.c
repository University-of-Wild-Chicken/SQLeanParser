/* PostgreSQL 16.15. COPY Parse/Describe defers its options and source.
 * Recover those native analysis results without initializing a transfer,
 * opening an endpoint, planning the child or running a candidate. */
#include "postgres.h"
#include "fmgr.h"
#include "commands/copy.h"
#include "parser/parser.h"
#include "parser/analyze.h"
#include "parser/parse_node.h"
#include "utils/builtins.h"

PG_MODULE_MAGIC;
PG_FUNCTION_INFO_V1(sqlean_analyze_copy);

Datum
sqlean_analyze_copy(PG_FUNCTION_ARGS)
{
    char *src = text_to_cstring(PG_GETARG_TEXT_PP(0));
    List *parsed = raw_parser(src, RAW_PARSE_DEFAULT);
    RawStmt *raw;
    CopyStmt *copy;
    CopyFormatOptions opts = {0};
    ParseState *state;
    Query *q;
    ListCell *cell;
    int width = 0;

    if (list_length(parsed) != 1 || !IsA(linitial(parsed), RawStmt))
        elog(ERROR, "expected one statement");
    raw = linitial_node(RawStmt, parsed);
    if (!IsA(raw->stmt, CopyStmt))
        elog(ERROR, "expected COPY");
    copy = castNode(CopyStmt, raw->stmt);
    if (copy->is_from || copy->is_program || copy->filename || copy->relation ||
        copy->whereClause || copy->attlist || !copy->query || !IsA(copy->query, SelectStmt))
        elog(ERROR, "expected a client-stream COPY of a SELECT");

    state = make_parsestate(NULL);
    state->p_sourcetext = src;
    ProcessCopyOptions(state, &opts, false, copy->options);
    free_parsestate(state);
    raw->stmt = copy->query;
    q = parse_analyze_fixedparams(raw, src, NULL, 0, NULL);
    if (q->utilityStmt && IsA(q->utilityStmt, CreateTableAsStmt))
        PG_RETURN_TEXT_P(cstring_to_text("select_into"));
    if (q->utilityStmt || q->commandType != CMD_SELECT || q->hasModifyingCTE)
        elog(ERROR, "unexpected COPY query shape");
    foreach(cell, q->targetList)
    {
        TargetEntry *entry = lfirst_node(TargetEntry, cell);
        if (!entry->resjunk)
            ++width;
    }
    PG_RETURN_TEXT_P(cstring_to_text(psprintf("%s:%d",
                     opts.binary ? "binary" : opts.csv_mode ? "csv" : "text", width)));
}
