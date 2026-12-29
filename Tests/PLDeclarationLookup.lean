import SQLean.PLpgSQL.DeclarationLookup

namespace Tests.PLDeclarationLookup
open SQLean SQLean.Advanced SQLean.PLpgSQL.DeclarationLookup

private def reader : TableNamespace.State :=
  ⟨"public",["pg_catalog","public"],["pg_catalog","public"],[],[],[]⟩

private def routine : Routine :=
  {name := "assign", schema := none, arguments := [], result := .voidFunction, body := .plpgsql .done}

#guard (denied? reader routine).isSome
#guard (denied? reader {routine with replace := true}).isSome
#guard (denied? {reader with createSchemas := ["public"]} routine).isNone
#guard (denied? reader {routine with schema := some "unlisted"}).isNone
#guard (denied? {reader with searchPath := ["pg_catalog"]} {routine with schema := some "public"}).isSome
#guard (denied? reader {routine with schema := some "pg_temp"}).isNone

private def named : PLDeclaration := .scalar {name := "x", type := ⟨.named none "units",[]⟩}
private def anchor : PLDeclaration := .typeRef "item" ["items","i"] false false none
private def lookup (s : TableNamespace.State) (decls : List PLDeclaration) (bound : List Name := []) :=
  (decide? s bound (.declared decls .done .done)).map fun d => (d.site.position, d.site.lookup.code)

#guard lookup reader [named] == some (1,"42704")
#guard lookup reader [.recordVar "r",named] == some (2,"42704")
#guard lookup reader [.rowType "r" none "items",named] == some (1,"42P01")
#guard lookup reader [.rowType "r" (some "public") "items"] == some (1,"42P01")
#guard lookup reader [.rowType "r" (some "unlisted") "items"] == none
#guard lookup reader [anchor] == some (1,"42601")
#guard lookup reader [anchor] ["items"] == none
#guard lookup reader [.recordVar "items",anchor] == none
#guard lookup reader [.recordVar "x",named] == none
#guard lookup reader [.rowType "r" none "pg_class"] == none
#guard lookup {reader with searchPath := ["public","pg_catalog"]} [named] == none
#guard lookup {reader with types := [("public","units")]} [named,anchor] == none
#guard lookup {reader with relations := [("public","units")]} [named] == none
#guard lookup {reader with relations := [("public","items")]} [anchor] == none

#guard lookup reader [.typeRef "x" ["units"] false false none] == some (1,"42601")
#guard lookup reader [.typeRef "x" ["found"] false false none] == none
#guard lookup reader [.typeRef "x" ["tg_op"] false false none] == none
#guard lookup reader [.typeRef "x" ["$1"] false false none] == none
#guard lookup reader [.typeRef "x" ["units"] false false none] ["units"] == none

end Tests.PLDeclarationLookup
