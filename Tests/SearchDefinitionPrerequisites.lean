import SQLean.SearchDefinitionContract.Prerequisites
import SQLean.AdvancedParser

namespace SQLean.Tests.SearchDefinitionPrerequisites
open Advanced SearchDefinitionContract.Prerequisites

private def rejects (text : String) : Option Bool := do
  let .ok (.searchDefinition cmd) := Advanced.parse text | none
  return (exclude? cmd).isSome

#guard rejects "CREATE TEXT SEARCH PARSER a (bogus)" == some true
#guard rejects "CREATE TEXT SEARCH TEMPLATE a (bogus)" == some true
#guard rejects "CREATE TEXT SEARCH DICTIONARY ns.a (stopwords=english)" == some true
#guard rejects "CREATE TEXT SEARCH CONFIGURATION ns.a (arbitrary)" == some true
#guard rejects "CREATE TEXT SEARCH DICTIONARY a (template=simple)" == some false
#guard rejects "CREATE TEXT SEARCH DICTIONARY ns.a (stopwords=english,template=simple)" == some false
#guard rejects "CREATE TEXT SEARCH CONFIGURATION a (copy=english)" == some false
#guard rejects "CREATE TEXT SEARCH CONFIGURATION a (parser=foo)" == some false
#guard rejects "CREATE TEXT SEARCH TEMPLATE a (lexize=dsimple_lexize)" == some false
#guard rejects "CREATE TEXT SEARCH PARSER a (start=prsd_start)" == some false
#guard rejects "CREATE TEXT SEARCH TEMPLATE a (\"LEXIZE\"=dsimple_lexize)" == some false
#guard compact "{\"tables\":[],\"rawModeVariables\":[]}"
#guard !compact "{\"tables\":[],\"searchDefinitionState\":{}}"

end SQLean.Tests.SearchDefinitionPrerequisites
