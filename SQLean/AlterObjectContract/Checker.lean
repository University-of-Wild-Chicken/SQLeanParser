import SQLean.AlterObjectContract.Spec
import SQLean.SelectContract.Checker

namespace SQLean.AlterObjectContract
open Advanced SelectContract

private def need (p : Prop) [Decidable p] (err : Failure) : Except Failure (PLift p) :=
  if h : p then pure ⟨h⟩ else throw err

private def absent (s : State) (ref : AlterIdentity) : Failure := match ref with
  | .routine .. => invalid "postgresql.42883" "Routine signature is absent"
  | .trigger _ parent =>
    let name : TruncateTarget := {name := parent.name,schema := parent.schema,database := parent.database}
    match candidates s (.relation .table name false) with
    | [] => invalid "postgresql.42P01" "The relation for this trigger is absent"
    | t :: _ =>
      if t.kind == .index then invalid "postgresql.42809" "The trigger parent must be a relation"
      else invalid "postgresql.42704" "No such trigger on the specified relation"
  | .relation .. => invalid "postgresql.42P01" "Relation is absent"

private def move (s : State) (cmd : AlterObject) (o : Object) (ns : Name) (edit : cmd.action = .setSchema ns)
    (lookup : visibleCandidates s cmd.target = [o]) (kind : rightKind cmd.target o = true) :
    Except Failure {a // Transition s cmd a} := do
  let denied := invalid "postgresql.42501" "Object ownership or destination schema CREATE is required"
  if o.kind.className == "pg_class" && !owns s o then throw denied
  let ⟨seq⟩ ← need (o.kind ≠ .sequence ∨ o.parent = none)
    (invalid "postgresql.0A000" "An owned sequence cannot move independently")
  let ⟨dst⟩ ← need (ns ∈ s.schemas) (invalid "postgresql.3F000" "Destination schema does not exist")
  let ⟨auth⟩ ← need (permission s o ns = true) denied
  if collision s o ns "pg_class" then
    throw (invalid "postgresql.42P07" "A destination relation or attached relation name is occupied")
  if collision s o ns "pg_proc" then
    throw (invalid "postgresql.42723" "The destination already has this routine signature")
  let ⟨free⟩ ← need (["pg_class","pg_proc","pg_type"].all (fun cl => !collision s o ns cl) = true)
    (invalid "postgresql.42710" "A destination row type or its array name is occupied")
  return ⟨_,.move edit lookup kind dst auth seq free⟩

private def step (s : State) (cmd : AlterObject) : Except Failure {a // Transition s cmd a} := do
  match h : visibleCandidates s cmd.target with
  | [] =>
    let ⟨ok⟩ ← need (skipOK cmd = true) (absent s cmd.target)
    return ⟨s,.skip ok h⟩
  | [o] =>
    let ⟨kind⟩ ← need (rightKind cmd.target o = true) (invalid "postgresql.42809" "Resolved object has the wrong kind")
    match edit : cmd.action with
    | .setSchema ns => move s cmd o ns edit h kind
    | .extensionDependency _remove ext =>
      let ⟨owner⟩ ← need (owns s o = true) (invalid "postgresql.42501" "Object ownership is required")
      let ⟨installed⟩ ← need (ext ∈ s.extensions) (invalid "postgresql.42704" "Extension is absent")
      return ⟨_,.dependency edit h kind owner installed⟩
  | _ :: _ :: _ => throw (invalid "postgresql.42725" "The omitted signature names more than one visible routine")

def check (state : Option State) (cmd : AlterObject) (fuel : Nat) : Except Failure (Certificate state cmd) := do
  if fuel == 0 then throw exhausted
  let some s := state | throw (unsupported "alter_object.state" "An object address, namespace and dependency inventory is required")
  let ⟨bound⟩ ← need (state = some s) (unsupported "alter_object.state" "Missing ALTER object inventory")
  let ⟨wf⟩ ← need (legal s = true) (invalid "alter_object.state" "Inconsistent object address inventory")
  let ⟨form⟩ ← need (permittedForm cmd = true) (unsupported "alter_object.kind" "Unsupported object class for this operation")
  let ⟨sig⟩ ← need (signatureOK cmd.target = true) (unsupported "alter_object.signature" "Routine argument type is outside the exact input-signature profile")
  let ⟨loc⟩ ← need (locationOK s cmd.target = true) (unsupported "alter_object.namespace" "Source namespace is inaccessible or belongs to another database")
  let ⟨after,transition⟩ ← step s cmd
  let ⟨post⟩ ← need (legal after = true) (unsupported "alter_object.output" "The resulting object layout is outside the supplied namespace profile")
  return ⟨s,bound,wf,form,sig,loc,after,transition,post⟩

end SQLean.AlterObjectContract
