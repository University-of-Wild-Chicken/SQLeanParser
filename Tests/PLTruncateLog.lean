import SQLean.PLpgSQL.TruncateLog

namespace SQLean.Tests.PLTruncateLog
open PLpgSQL.TruncateLog

private def site : Site := ⟨"public","select","truncate","before",false,none,none⟩
private def afterSite := {site with timing := "after"}
private def plan : Plan := ⟨"select count(*) from ","audit",0⟩
private def input : Input := ⟨⟨10,20,30,"tg",["some", "other"]⟩,[[],[]],none⟩
private def dest : Destination :=
  ⟨15,"public","audit",[⟨"op","text",true⟩,⟨"level","text",true⟩,⟨"timing","text",true⟩,
    ⟨"arg","text",true⟩,⟨"rel","name",true⟩,⟨"count","bigint",true⟩],[]⟩
#guard attributes dest
#guard !attributes {dest with columns := dest.columns.reverse}
#guard typeBits site == 34
#guard typeBits afterSite == 32
#guard command plan site == "select count(*) from \"select\""
#guard reparsed plan site
#guard !reparsed {plan with lead := "select count(*)+1 from "} site
#guard count site input == 2
#guard count afterSite input == 0
#guard inserted plan site input ==
  [some "TRUNCATE",some "STATEMENT",some "BEFORE",some "some",some "select",some "2"]
#guard inserted {plan with index := 3} afterSite input ==
  [some "TRUNCATE",some "STATEMENT",some "AFTER",none,some "select",some "0"]
#guard accepted dest (inserted plan site input)
#guard !accepted dest [none]
#guard !accepted dest [none,none,none,none,none,some "9223372036854775808"]

end SQLean.Tests.PLTruncateLog
