/* A test-only LEXTYPES callback. The mapping replay never parses documents. */
#include "postgres.h"
#include "fmgr.h"
#include "tsearch/ts_public.h"

PG_MODULE_MAGIC;
PG_FUNCTION_INFO_V1(sqlean_token_names);

Datum
sqlean_token_names(PG_FUNCTION_ARGS)
{
    LexDescr *tokens = palloc0(sizeof(LexDescr) * 3);

    tokens[0].lexid = 1;
    tokens[0].alias = pstrdup("witness_1");
    tokens[0].descr = pstrdup("mapping test token");
    tokens[1].lexid = 2;
    tokens[1].alias = pstrdup("other");
    tokens[1].descr = pstrdup("independent token");
    PG_RETURN_POINTER(tokens);
}
