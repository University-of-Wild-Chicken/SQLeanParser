import SQLean.ViewContract.Spec
import SQLean.TableNamespace

namespace SQLean.ViewContract
open Advanced

/-- A positive occurrence is sufficient to reject an external argument inside
a stored view. Unvisited expression forms yield no rejection from this rule. -/
def externalParameter : Advanced.Expr → Bool
  | .parameter _ => true
  | .cast x _ | .unary _ x | .isNull x _ => externalParameter x
  | .binary _ a b | .pattern a b _ => externalParameter a || externalParameter b
  | .between a b c _ => externalParameter a || externalParameter b || externalParameter c
  | _ => false

def parameterized (q : Advanced.Query) := match q.body with
  | .select sel => sel.whereClause.any externalParameter || sel.having.any externalParameter ||
    sel.items.any (fun item => match item with | .expression e _ => externalParameter e | _ => false)
  | _ => false

def absentRelation (s : TableNamespace.State) (schema : Option Name) (name : Name) :=
  let ns := schema.map List.singleton |>.getD s.searchPath
  TableNamespace.idOK name && ns.all s.namespaces.contains && ns.all (fun n => !s.relations.contains (n,name))

inductive Refuted (state : Option TableNamespace.State) : ViewStatement → Prop where
  | parameter (occurrence : parameterized q) : Refuted state (.create schema name aliases q)
  | missing (inventory : state = some s) (valid : TableNamespace.wellFormed s) (absent : absentRelation s schema name) :
      Refuted state (.drop schema name false mode)

def reject? (state : Option TableNamespace.State) : (cmd : ViewStatement) →
    Option (String × PLift (Refuted state cmd))
  | .define _ => none
  | .create _ _ _ q => if present : parameterized q then some ⟨"view_parameter",⟨.parameter present⟩⟩ else none
  | .drop schema name false _ => do
    match h : state with
    | none => none
    | some s =>
      if valid : TableNamespace.wellFormed s then
        if absent : absentRelation s schema name then return ⟨"view_missing",⟨.missing h valid absent⟩⟩
        else none
      else none
  | .drop _ _ true _ => none
end SQLean.ViewContract
