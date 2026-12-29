import SQLean.DDLContract.TableSources

namespace SQLean.Tests.TableSources
open Advanced TableNamespace DDLContract.TableSources

private def names : State :=
  ⟨"public",["public","pg_catalog","data"],["pg_catalog","public","data"],["public"],
    [("data","pair")],[("data","pair")]⟩

private def sources : Registry :=
  ⟨[⟨("data","pair"),[("quantity","int4"),("unit","text")],true⟩],[],[("data","pair")]⟩

private def ref : TableDefinitionRef := ⟨none,"pair"⟩

private def typed (ds : List CreateTableElement) : CreateTable :=
  {name := "dest", columns := [], options := {origin := .typed ref, declarations := ds}}

private def like (ds : List CreateTableElement) : CreateTable :=
  {name := "dest", columns := [], options := {declarations := ds}}

private def view (r : Registry) (c : CreateTable) :
    Sum Error (Option ObjectName × List (Name × Option Bool)) :=
  match project names [] r c with
  | .error e => Sum.inl e
  | .ok f => Sum.inr (f.ofType, f.columns.map (fun (x : Column) => (x.name,x.nullable)))

#guard legal names [] sources
#guard !legal names [] {sources with tables := [(("data","pair"),true)]}
#guard !legal names [] {sources with plainCopies := [("public","pair")]}
#guard decode? (Lean.Json.mkObj [("tables",.arr #[]),("tableNamespace",Lean.toJson names),
    ("tableSources",Lean.toJson sources)]).compress |>.isSome

private def longField := String.ofList (List.replicate 63 'a')
private def longType : Registry :=
  ⟨[⟨("data","pair"),[(longField,"int4")],true⟩],[],[]⟩
#guard view longType (typed [.overrideColumn (longField ++ "z") false []]) ==
  .inr (some ("data","pair"),[(longField,some true)])
#guard view longType (typed [.overrideColumn longField false [],.overrideColumn (longField ++ "z") false []]) ==
  .inl .duplicate

private def unitOverride : CreateTableElement :=
  .overrideColumn "unit" true [⟨none,.nullable false,[]⟩]

#guard view sources (typed [unitOverride]) ==
  .inr (some ("data","pair"),[("quantity",some true),("unit",some false)])
#guard view sources (typed [unitOverride,unitOverride]) == .inl .duplicate
#guard view sources (typed [.overrideColumn "absent" true []]) == .inl .unknown
#guard view {sources with compositeTypes := sources.compositeTypes.map ({· with usable := false})}
  (typed [.overrideColumn "absent" false []]) == .inl .denied

#guard !optionalCopy [(true,"all"),(false,"all")]
#guard optionalCopy [(true,"all"),(false,"defaults")]
#guard !optionalCopy [(true,"defaults"),(false,"defaults")]
#guard optionalCopy [(true,"all"),(false,"all"),(true,"identity")]
#guard view sources (like [.like ref [(true,"all")]]) ==
  .inr (none,[("quantity",some true),("unit",some true)])
#guard view sources (like [.like ref [],.like ref []]) == .inl .duplicate
#guard view {sources with plainCopies := []} (like [.like ref [(true,"defaults")]]) == .inl .outside
#guard view {sources with plainCopies := []} (like [.like ref [(false,"all")]]) ==
  .inr (none,[("quantity",some true),("unit",some true)])

/-- A present, unregistered relation masks a later entry. -/
private def shadow := {names with relations := ("public","pair") :: names.relations}

#guard (copy shadow [] sources ref []).toOption.isNone
#guard (copy shadow [] sources ⟨some "data","pair"⟩ []).toOption.isSome

end SQLean.Tests.TableSources
