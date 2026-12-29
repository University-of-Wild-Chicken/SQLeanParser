import SQLean.RelationRuleLookup

namespace SQLean.Tests.RelationRuleLookup
open Advanced RelationLookup SQLean.RelationRuleLookup

private def saved : RuleContract.Entry := ⟨"public","t","notify","DELETE",false,false,"O"⟩
private def another : RuleContract.Entry := {saved with relation := "other"}
private def watched : Hit := ⟨"public","t","r",true,false,some [saved,another]⟩

#guard setMode watched "notify" .replica [saved,another] == [{saved with enabled := "R"},another]
#guard switches watched [saved,another] == [⟨"notify","O",false⟩]
#guard setMode watched "absent" .always [saved,another] == [saved,another]

private def decideSetting (t : Hit) (actions : List RelationSetting) :=
  (Settings.decide? ⟨.table,false,{name := "t"},actions⟩ (some (t.settings false))).map Subtype.val

#guard (decideSetting watched [.rule "notify" .disabled] matches some (.edited (.rule "notify" .disabled)))
#guard (decideSetting watched [.rule "missing" .origin] matches some (.failed .unknown))
#guard (decideSetting {watched with rules := none} [.rule "notify" .disabled]).isNone
#guard (decideSetting watched [.logged true,.rule "notify" .origin]).isNone
#guard (decideSetting {watched with permanent := true} [.logged true,.rule "notify" .origin]
  matches some (.edited (.rule "notify" .origin)))
#guard (decideSetting {watched with owned := false} [.rule "missing" .origin] matches some (.failed .privilege))
#guard (decideSetting watched [.trigger .all .disabled]).isNone
#guard (decideSetting watched [.statistics (.named "unknown") 10]).isNone

private def mixed : RelationAlteration :=
  ⟨.table,.relation false .descendants ⟨["t"],[]⟩ [.logged true,.dropIdentity "id" false]⟩

#guard (Commands.choice? mixed (some {watched with kind := "v"})).map Subtype.val == some (.rejected "42809")
#guard (Commands.choice? mixed (some {watched with kind := "m"})).map Subtype.val == some (.rejected "42809")
#guard (Commands.choice? mixed (some {watched with kind := "v",owned := false})).map Subtype.val == some (.rejected "42501")
#guard (Commands.choice? mixed (some watched)).isNone
#guard (Commands.choice? mixed none).map Subtype.val == some (.rejected "42P01")

private def state : RuleContract.State :=
  ⟨"db",["pg_catalog","early","public"],["early","pg_catalog","public"],[],[]⟩
private def row (schema : String) (visible : Bool) : CatalogTable :=
  {name := "t",schema := some schema,exposeUnqualified := visible,columns := []}

#guard positive? [row "public" true] state none "t" == some "public"
#guard positive? [row "public" true,row "early" false] state none "t" == none
#guard positive? [row "public" true,row "early" true] state none "t" == none
#guard positive? [row "public" false,row "early" true] state none "t" == some "early"
#guard positive? [row "public" false,row "early" true] state (some "public") "t" == some "public"
#guard positive? [] state none "t" == none

example (h : Settings.Decision c (Changes.project hit false) result) (su : Bool) :
    Settings.Decision c (Changes.project hit su) result := Changes.admin_decision su h

example {α : Type} (miss : lookup? src db schema n = some none)
    (decoded : DDLContract.SchemaCreate.decode src = .ok (some ns)) (row : Name → Option α)
    (covers : ∀ k ∈ ns.searchPath, ∀ x, row k = some x → (k,n) ∈ ns.relations) :
    ((schema.map List.singleton).getD ns.searchPath).findSome? row = none :=
  absent_in_completion miss decoded row covers

end SQLean.Tests.RelationRuleLookup
