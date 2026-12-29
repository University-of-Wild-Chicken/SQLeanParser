import SQLean.PLpgSQL.DomainLayers

namespace SQLean.Tests.PLpgSQLDomainLayers
open PLpgSQL PLpgSQL.DomainLayers
open Lean (Json toJson)

private def item (name : String) (nn : Bool) (checks : List String) : Json :=
  Json.mkObj [("name",toJson name),("notNull",toJson nn),("checks",toJson checks),("default",.null)]

private def decode (layers : List Json) :=
  DomainLayers.compile? "di" .integer (Json.mkObj [("schema","public"),("layers",toJson layers),
    ("baseOid",toJson 23),("typmod",toJson (-1 : Int))])

private def accepts (layers : List Json) (x : Option Int) : Option (Option String) := do
  let l ← decode layers
  return DomainChecks.check l.notNull l.tests x

private def child := item "di" false ["VALUE < 3"]
private def parent := item "di_base" false ["VALUE > 0"]
private def ancestor := item "di_root" true []
#guard accepts [child,parent] (some 2) == some none
#guard accepts [child,parent] (some 0) == some (some "23514")
#guard accepts [child,parent] (some 3) == some (some "23514")
#guard accepts [child,parent] none == some none
#guard accepts [child,parent,ancestor] none == some (some "23502")
#guard accepts [item "di" false ["VALUE IS NOT NULL"],ancestor] none == some (some "23502")
#guard accepts [item "di" true [],item "di_base" false ["VALUE IS NOT NULL"]] none == some (some "23502")
#guard accepts [item "di" false ["((VALUE)::integer < 3)"],parent] (some 2) == some none
#guard (decode [item "di" false ["((VALUE)::text < 3)"],parent]).isNone
#guard (decode [parent,child]).isNone
#guard (decode [child,parent,child]).isNone
#guard (decode [child,item "di_base" false ["CURRENT_USER IS NULL"]]).isNone
#guard (decode [child,item "int4" false []]).isNone

end SQLean.Tests.PLpgSQLDomainLayers
