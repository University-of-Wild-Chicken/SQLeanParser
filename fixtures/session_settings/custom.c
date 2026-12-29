/* Three local test settings with one accepting lists. Its value is the raw
 * flattened GUC input, with no check, assign or display hooks. */
#include "postgres.h"
#include "fmgr.h"
#include "utils/guc.h"

PG_MODULE_MAGIC;

static char *setting;
static char *first_word;
static char *second_word;

void
_PG_init(void)
{
    DefineCustomStringVariable("witness_1", "Fixture setting.", NULL,
                               &setting, "initial", PGC_USERSET, GUC_LIST_INPUT,
                               NULL, NULL, NULL);
    DefineCustomStringVariable("abort", "Fixture word.", NULL,
                               &first_word, "alpha", PGC_USERSET, 0,
                               NULL, NULL, NULL);
    DefineCustomStringVariable("between", "Fixture word.", NULL,
                               &second_word, "beta", PGC_USERSET, 0,
                               NULL, NULL, NULL);
}
