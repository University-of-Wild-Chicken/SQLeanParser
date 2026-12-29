import SQLean.PostgresGrammar.TypedModes.BoundTypes

namespace SQLean.Tests
open PostgresGrammar.TypedModes BoundTypes

private def pair : TypeBinding := ⟨"app","item","d",32768,"__item",19832⟩
private def catalog : NominalContract.Snapshot :=
  {searchPath := ["first","app","pg_catalog"], enums := [], relations := [],
   closedNamespaces := ["first","app","pg_catalog"], otherTypes := identities pair}

#guard coherent catalog [pair]
#guard !coherent catalog [pair,pair]
#guard !coherent catalog [{pair with arrayOid := pair.oid}]
#guard !coherent catalog [{pair with kind := "c"}]
#guard !coherent catalog [{pair with arrayName := "_item"}]
#guard (locate catalog [pair] "item" catalog.searchPath).isSome
#guard (locate catalog [pair] "__item" catalog.searchPath).isSome
#guard (locate catalog [pair] "_item" catalog.searchPath).isNone
#guard (locate catalog [pair] "item" ["open","app"]).isNone
#guard (locate {catalog with otherTypes := ⟨"first","item"⟩ :: catalog.otherTypes}
  [pair] "item" catalog.searchPath).isNone

#guard stockVisible (some catalog) .text
#guard !stockVisible (some {catalog with closedNamespaces := ["app","pg_catalog"]}) .text
#guard !stockVisible (some {catalog with otherTypes := [⟨"first","text"⟩]}) .text
#guard stockVisible (some {catalog with otherTypes := [⟨"first","int4"⟩]}) .int
#guard !stockVisible (some {catalog with otherTypes := [⟨"first","int4"⟩]}) (.named none "int4")

end SQLean.Tests
