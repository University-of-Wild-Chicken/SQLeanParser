import SQLean.RelationIdentityLookup

namespace SQLean.Tests.RelationIdentityLookup
open Advanced RelationSettingsContract SQLean.RelationIdentityLookup

private def col : RelationSettingsContract.Column :=
  {(default : RelationSettingsContract.Column) with
    name := "n", ordinal := 3,
    defaultStorage := "p", storage := "p", statistics := -1}

private def target : Relation :=
  {(default : Relation) with
    schema := "public", name := "t", kind := "r",
    owned := true, columns := [col], hasOwnedSequences := true, persistence := "p", identity := "d"}

private def edge : SequenceLink := ⟨"public","t",3,"generated","i"⟩

#guard identity? target col none == none
#guard identity? {target with hasOwnedSequences := false} col none == some false
#guard identity? target col (some [edge]) == some true
#guard identity? target col (some [{edge with column := 1}]) == some false
#guard identity? target col (some [{edge with dependency := "a"}]) == some false
#guard identity? target col (some [{edge with schema := "private"}]) == some false
#guard identity? target col (some [edge,{edge with sequence := "duplicate"}]) == none

private def table : State :=
  {(default : State) with
    database := "db", searchPath := ["pg_catalog","public"],
    usableSchemas := ["pg_catalog","public"], closedNames := ["t"],
    relations := [{target with hasOwnedSequences := false}]}

private def sql (r : State) := (Lean.Json.mkObj [
  ("tables",Lean.Json.arr #[]),("relationSettings",Lean.toJson r)]).compress

private def cmd (xs : List RelationAlterStep) : RelationAlteration :=
  ⟨.table,.relation false .descendants ⟨["t"],[]⟩ xs⟩

private def decision (r : State) (xs : List RelationAlterStep) :=
  (inspect? (sql r) (cmd xs)).map (·.plan.test.unchanged)

#guard decision table [.dropIdentity "n" true] == some true
#guard decision table [.dropIdentity "n" false] == some false
#guard decision table [.logged true,.changeIdentity "n" [.cycle false]] == some false
#guard decision table [.dropExpression "n" true] == none
#guard decision table [.changeIdentity "n" [.generated true,.generated false]] == none
#guard decision {table with relations := [target]} [.dropIdentity "n" true] == none
#guard decision {table with relations := [{target with persistence := "u", hasOwnedSequences := false}]}
    [.logged true,.dropIdentity "n" true] == none

end SQLean.Tests.RelationIdentityLookup
