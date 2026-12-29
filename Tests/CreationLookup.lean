import SQLean.DDLContract.CreationLookup

namespace SQLean.Tests.CreationLookup
open Advanced DDLContract DDLContract.CreationLookup DDLContract.TableStorage

private def tmp := "pg_temp_4"
private def ns : TableNamespace.State :=
  ⟨"public",[tmp,"pg_catalog","public"],[tmp,"pg_catalog","public"],[tmp,"public"],
    [(tmp,"t")],[(tmp,"t")]⟩
private def views : ViewDefinitionContract.State := ⟨tmp,true,[],none⟩
private def typed : CreateTable :=
  {name := "t",ifNotExists := true,columns := [],
    options := {persistence := .temporary,origin := .typed ⟨none,"missing"⟩}}
private def check (s : TableNamespace.State) (v : Option ViewDefinitionContract.State) (c : CreateTable) :
    Option (Except TableStorage.Error (Option Name)) := do
  return opening [] s c (← placement? s [] c v)

#guard (check ns none typed).isNone
#guard (check ns (some {views with temporarySchema := "pg_temp"}) typed).isNone
#guard (check ns (some {views with canCreateTemporary := false}) typed).isNone
#guard check ns (some views) typed matches some (.ok none)
#guard check ns (some views) {typed with ifNotExists := false} matches some (.error .missingType)
#guard check {ns with createSchemas := []} (some {views with canCreateTemporary := false}) typed
  matches some (.error .permission)
#guard check {ns with createSchemas := []} none
    {typed with options := {origin := .typed ⟨none,"missing"⟩}} matches some (.error .permission)
#guard (heap? typed tmp).isNone
#guard (heap? {name := "t", columns := [], options := {accessMethod := some "heap"}} tmp).isNone
#guard (heap? {name := "t", columns := [], options := {persistence := .unlogged}} "public").isSome

private def part : CreateTable :=
  {name := "child",columns := [],
   options := {persistence := .temporary, origin := .partition ⟨none,"parent"⟩ .fallback}}
#guard check ns (some views) part matches some (.error .missingParent)
#guard (heap? {part with options := {persistence := .temporary, tablespace := some "external"}} tmp).isNone

example {st : TableStorage.State} (stock : st.builtinNamespace = true)
    (location : st.tempSchema = some tmp) (permission : st.tempPrivilege = true)
    (skipped : opening [] ns typed (site ns typed true true (some tmp) true) = .ok none) :
    apply [] ns st typed = .ok ⟨[],ns,st⟩ :=
  skip_on_every_completion (active_site views st ns typed stock rfl location permission) skipped

end SQLean.Tests.CreationLookup
