import SQLean.RelationAlterContract.RequirementJson

namespace SQLean.Tests.RelationAlterPrerequisites
open Advanced RelationAlterContract RelationAlterContract.Prerequisites

private def target : ForeignRelationName := ⟨["item"],[]⟩
private def cmd (steps : List RelationAlterStep) (guarded := false) : RelationAlteration :=
  ⟨.table,.relation guarded .descendants target steps⟩
private def intType : RoutineTargetType := .named ⟨⟨.int,[]⟩,false,false,[]⟩
private def conversion (e : Advanced.Expr) := cmd [.changeType "n" intType none (some e)]

example : ¬ Nonempty (Certificate s (cmd [.detach target false true])) :=
  excludesCertificate (issue := .selfReference) rfl
example : ¬ (∃ after, Transition s (cmd [.logged true,.foreignOptions none [.drop "opt"]]) after) :=
  excludes (issue := .incompatibleKinds) rfl
example : ¬ Nonempty (Certificate s (conversion (.unary .not .setToDefault))) :=
  excludesCertificate (issue := .expression) rfl
example : defect (conversion (.unary .not (.column none "flag" none))) = some .expression := rfl
example : defect (cmd [.changeType "n" intType (some ["C"]) none]) = some .collation := rfl
example : defect (cmd [.changeIdentity "n" [.restart none,.restart none]]) = some .identity := rfl
example : defect (cmd [.changeIdentity "n" [.numericRestart "1.25"]]) = some .identity := rfl
example : defect (cmd [.cluster (some "item")]) = some .selfReference := rfl
example : defect (cmd [.ofType (some ["item"])]) = some .selfReference := rfl

-- A missing IF EXISTS target can skip a self-reference. Another schema can
-- supply a different parent or a distinct freestanding composite.
example : Admissible (cmd [.attach target none] true) := admitted_of_clear rfl
example : defect (cmd [.inherit true ⟨["other","item"],[]⟩]) = none := rfl
example : defect (cmd [.ofType (some ["other","item"])]) = none := rfl
example : defect (cmd [.changeIdentity "n" [.restart none,.cycle true]]) = none := rfl
example : defect (conversion (.decimal "1.25")) = none := rfl
example (r : Report source candidate) (bad : r.result = some issue) :
    ¬ Nonempty (Certificate s candidate) := r.excludes bad

private def stock : IdentitySequence := ⟨1,1,1,2147483647,1,false,17,true⟩
private def item : TypeId := ⟨"public","item"⟩
private def slot : IdentitySlot := ⟨item,"n","item_n_seq",some stock⟩
private def state : State :=
  let column : Attribute := ⟨"n","int4",1,true,"a","",none,[],[]⟩
  let heap : Relation := {(default : Relation) with
    id := item, kind := "r", owned := true, empty := true,
    physicalSlots := 1, columns := [column], accessMethod := some "heap"}
  let field : InheritanceField := ⟨⟨"n",23,-1,0⟩,0,true⟩
  let links : TableLinks := {(default : TableLinks) with id := item, fields := [field], permanent := true}
  let env : Environment := ⟨"owner","owner",["owner"],[(item,"owner")],true,[],[]⟩
  let facts : Relationships := {(default : Relationships) with
    tables := [links], environment := some env,
    identitySlots := some [slot]}
  {(default : State) with
    database := "db", schemas := ["public"], usableSchemas := ["public"]
    searchPath := ["public"], closedNames := ["item"], relations := [heap]
    tablespaces := ["pg_default"], defaultSpace := "pg_default", superuser := true
    relationships := some facts }

private def restart := cmd [.changeIdentity "n" [.restart none]]

private def result (s : State) : Option (List IdentitySlot) := do
  let .ok after := evaluate s restart | none
  (← after.relationships).identitySlots

example : legal state = true := rfl
example : IdentitySequence.legal {stock with cache := 2} = false := rfl
example : result state = some [{slot with owned := some {stock with lastValue := 1,isCalled := false}}] := rfl
example : result {state with relationships := none} = none := rfl

private def parentState (strategy : String) : State :=
  let column : Attribute := ⟨"n","int4",1,false,"","",none,[],[]⟩
  let heap : Relation := {(default : Relation) with
    id := item, kind := "p", owned := true, empty := true, physicalSlots := 1, columns := [column]}
  let links : Relationships := {(default : Relationships) with
    partitionKeys := some [⟨item,"n",strategy⟩]}
  {state with relations := [heap], relationships := some links}

private def attach := cmd [.attach target (some (.listWithDefault [none]))]

-- Identical SQL yields different first errors after partition key lookup.
example : evaluate (parentState "l") attach = .error (.rejected "42601") := rfl
example : evaluate (parentState "r") attach = .error (.rejected "42P16") := rfl
example : ¬ (∃ after, Transition (parentState "h") attach after) :=
  noSuccessor (code := "42P16") rfl

end SQLean.Tests.RelationAlterPrerequisites
