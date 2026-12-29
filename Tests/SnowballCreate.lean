import SQLean.InitialCatalog.SnowballCreate
import SQLean.AdvancedParser

namespace SQLean.Tests.SnowballCreate
open Advanced InitialCatalog.SnowballCreate SearchDefinitionContract

private def result (src : String) : Option (Except String Row) := do
  let .ok (.searchDefinition cmd) := Advanced.parse src | none
  match ← check? cmd with
  | .success _ r _ => return .ok r
  | .failure _ code _ => return .error code

private def status (sql : String) := do
  let answer ← result sql
  match answer with
  | .ok _ => return "00000"
  | .error code => return code

private def dictionary (opts : String) :=
  "CREATE TEXT SEARCH DICTIONARY public.probe (template=snowball," ++ opts ++ ")"

private def template (opts : String) :=
  "CREATE TEXT SEARCH TEMPLATE probe (" ++ opts ++ ")"

private def row (sql : String) : Option Row := do
  let .ok r ← result sql | none
  return r

#guard InitialCatalog.Objects.stockLanguages.length == 28
#guard InitialCatalog.Objects.stockLanguages.all fun n =>
  status (dictionary ("language = " ++ n)) == some "00000"
#guard InitialCatalog.Objects.stockStopLists.length == 15
#guard InitialCatalog.Objects.stockStopLists.all fun n =>
  status (dictionary ("language = porter, stopwords = " ++ n)) == some "00000"
#guard row (template "INIT=pg_catalog.dsnowball_init,LEXIZE=dsnowball_lexize") ==
  some {oid := 16384, schema := "public", name := "probe", kind := .template,
        methods := [("init",13251),("lexize",13252)]}
#guard (row (template "lexize=dsnowball_lexize,init=dsnowball_init,init=dsimple_init")).map (·.methods) ==
  some [("init",3725),("lexize",13252)]
#guard (row (template "lexize=dsnowball_lexize")).map (·.methods) == some [("lexize",13252)]
#guard status (template "init=dsnowball_init") == some "42P17"
#guard status (template "lexize=dsnowball_init") == some "42883"
#guard status (template "lexize=dsnowball_lexize,badopt=dsnowball_init") == some "42601"
#guard status (template "init=dsnowball_init,lexize=missing") == some "42883"
#guard status (template "init=dsnowball_init,lexize=public.dsnowball_lexize") == some "42883"
#guard status (template "lexize=missing.dsnowball_lexize") == some "3F000"
#guard row (dictionary "stopwords = french, language = 'ENgliSH'") ==
  some {oid := 16384, schema := "public", name := "probe", kind := .dictionary,
        parent := some 13253, owner := some "sqlean_test",
        options := [⟨"stopwords","french",false⟩,⟨"language","ENgliSH",false⟩]}
#guard status (dictionary "language=english,stopwords=''") == some "00000"
#guard status (dictionary "language=english,stopwords='ENGLISH'") == some "22023"
#guard status (dictionary "template=pg_catalog.snowball, language=porter") == some "00000"
#guard status (dictionary "template=public.snowball,language=english") == some "42704"
#guard status (dictionary "language=missing, stopwords=missing") == some "42704"
#guard status (dictionary "stopwords=missing, language=missing") == some "F0000"
#guard status (dictionary "stopwords=missing, language") == some "F0000"
#guard status (dictionary "language=english,language=missing") == some "22023"
#guard status (dictionary "language=english,stopwords=english,stopwords=missing") == some "22023"
#guard status (dictionary "language=english, stopwords") == some "42601"
#guard status (dictionary "stopwords=english") == some "22023"
#guard status (dictionary "badopt=hello") == some "22023"
#guard status (dictionary "language=simple") == some "42704"
#guard (result "CREATE TEXT SEARCH DICTIONARY app.probe (template=snowball,language=english)").isNone
#guard (result "CREATE TEXT SEARCH DICTIONARY probe (template=simple)").isNone
#guard (result (template "lexize=dsimple_lexize")).isNone
#guard (result (dictionary "language=english,stopwords=+01")).isNone

end SQLean.Tests.SnowballCreate
