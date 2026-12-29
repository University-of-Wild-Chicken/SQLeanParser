import SQLean.PostgresGrammar.TypedModes.SystemTypes

namespace SQLean.Tests.SystemTypeNames
open Advanced PostgresGrammar.TypedModes SystemTypes

private def s : NominalContract.Snapshot :=
  {searchPath := ["app","pg_catalog"], enums := [], relations := [],
   closedNamespaces := ["app","pg_catalog","information_schema"]}
private def raw (schema : Option String) (name : String) (array := false) : RoutineTargetType :=
  .named ⟨⟨.named schema name,[]⟩,true,array,[]⟩
private def resolve (ctx : Context) (t : RoutineTargetType) :=
  (SystemTypes.decide? ctx none t).map (·.result)
private def usingCatalog (c : NominalContract.Snapshot) : Context :=
  {catalog := some [], typeCatalog := some c}

#guard oid? ⟨"pg_catalog","_xml"⟩ == some 143
#guard (oid? ⟨"pg_catalog","_pg_authid"⟩).isNone
#guard (oid? ⟨"information_schema","views"⟩).isNone
#guard resolve (usingCatalog s) (raw none "xml" true) == some (.found ⟨"pg_catalog","_xml"⟩ true (-1))
#guard resolve (usingCatalog s) (raw none "_xml" true) == some (.rejected "42704")
#guard resolve (usingCatalog s) (raw (some "information_schema") "_pg_foreign_tables" true) ==
    some (.found ⟨"information_schema","__pg_foreign_tables"⟩ true (-1))
#guard (resolve (usingCatalog {s with closedNamespaces := ["pg_catalog"]}) (raw none "xml")).isNone
#guard (resolve (usingCatalog {s with otherTypes := [⟨"app","xml"⟩]}) (raw none "xml")).isNone
#guard (resolve (usingCatalog {s with relations := [⟨"app","xml"⟩]}) (raw none "xml")).isNone
#guard (resolve (usingCatalog {s with otherTypes := [⟨"pg_catalog","_xml"⟩]}) (raw none "xml" true)).isNone
#guard (resolve {catalog := some []} (raw none "xml")).isNone
#guard resolve {catalog := some []} (raw (some "pg_catalog") "trigger" true) == some (.rejected "42704")

#guard (packed "numeric" [.literal (.int 10),.unary .neg (.literal (.int 2))]).toOption == some 657410
#guard (packed "varchar" [.literal (.int 12)]).toOption == some 16
#guard (interval [2]).toOption == some 196607
#guard (interval [32767,10]).toOption == some 2147418118
example : interval [5] = .error (.sql "22023") := by rfl

private def errorCode : ConversionContract.Lookup Int → Option String
  | .error (.sql error) => some error
  | _ => none

#guard errorCode (packed "numeric" [.literal (.int 2147483648),.literal (.text "x")]) == some "22003"
example : packed "numeric" [.literal (.text "x"),.literal (.bool true)] =
    .error (.sql "42601") := by rfl
#guard (packed "numeric" [.literal (.text "+0x4"),.literal (.text "-0b10")]).toOption == some 264194

example (h : First s n path ns) (h' : First s n path ns') : ns = ns' := h.unique h'
example (a b : Resolution ctx names t) : a.result = b.result := a.unique b

end SQLean.Tests.SystemTypeNames
