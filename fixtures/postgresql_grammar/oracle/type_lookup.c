#include "postgres.h"
#include "fmgr.h"
#include "nodes/parsenodes.h"
#include "parser/parser.h"
#include "parser/parse_type.h"
#include "utils/builtins.h"
PG_MODULE_MAGIC;
PG_FUNCTION_INFO_V1(sqlean_type_lookup);
Datum
sqlean_type_lookup(PG_FUNCTION_ARGS)
{
    List *parsed = raw_parser(text_to_cstring(PG_GETARG_TEXT_PP(0)), RAW_PARSE_TYPE_NAME);
    TypeName *node;
    Oid id;
    int32 modifier;
    if (list_length(parsed) != 1 || !IsA(linitial(parsed),TypeName))
        elog(ERROR,"expected one type name");
    node = castNode(TypeName,linitial(parsed));
    typenameTypeIdAndMod(NULL, node, &id, &modifier);
    PG_RETURN_TEXT_P(cstring_to_text(psprintf("%u/%d/%d",id,modifier,node->setof)));
}
