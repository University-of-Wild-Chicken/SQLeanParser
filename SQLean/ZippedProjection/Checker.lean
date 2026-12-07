import SQLean.ZippedProjection.Spec

namespace SQLean.ZippedProjection
open Advanced SelectContract CatalogStatementContract.Rows

private structure Checked (s : NominalContract.Snapshot) (ps : SelectContract.ParameterEnv) (e : Advanced.Expr) where
  column : Field
  param : Parameter
  proof : Expression s ps e column param

private def expression (s : NominalContract.Snapshot) (ps : SelectContract.ParameterEnv) :
    (fuel : Nat) → (e : Advanced.Expr) → Option (Checked s ps e)
  | 0, _ => none
  | k+1,e => do
    match shape : e with
    | .call ids [.cast (.parameter (.numbered n)) decl] =>
      if fn : SetReturningContract.builtin ids then
        match h : arrayElement s ps n decl with
        | some _ => return ⟨_, _, shape.symm ▸ Expression.unnest fn h⟩
        | none => none
      else none
    | .call ids [child,.literal (.text _)] =>
      if fn : ids = ["string_to_array"] ∨ ids = ["pg_catalog", "string_to_array"] then
        let ⟨col,u,h⟩ ← expression s ps k child
        match hc : col with
        | .ordinary c => if ty : c.type.base = .text then return ⟨_, u, shape.symm ▸ Expression.split fn (hc ▸ h) ty⟩ else none
        | _ => none
      else none
    | .nullIf child literal =>
      let ⟨col,u,h⟩ ← expression s ps k child
      if cmp : nullIfInput col literal then return ⟨_, u, shape.symm ▸ Expression.nullIf h cmp⟩ else none
    | .cast child decl =>
      let ⟨col,u,h⟩ ← expression s ps k child
      match eq : castField s col decl with
      | some _ => return ⟨_, u, shape.symm ▸ Expression.cast h eq⟩
      | none => none
    | _ => none

private def items (s : NominalContract.Snapshot) (ps : SelectContract.ParameterEnv) :
    (is : List Advanced.SelectItem) → Option {v : List Field × List Parameter // Items s ps is v.1 v.2}
  | [] => some ⟨([],[]), .nil⟩
  | .expression e a :: rest => do
    if name : a.all NominalContract.nameOK then
      let ⟨col,par,h⟩ ← expression s ps 512 e
      let ⟨(cols,pars),t⟩ ← items s ps rest
      return ⟨(Field.rename (outputName e a) col :: cols, par :: pars), .cons name h t⟩
    else none
  | _ => none

def check (p : Profile) (s : NominalContract.Snapshot) (ps : SelectContract.ParameterEnv) (q : Advanced.Query) :
    Except Failure (Certificate p s ps q) := do
  let gap := Failure.unsupported ⟨"unnest_projection", "Expected a FROM-free projection of typed arrays and supported scalar wrappers"⟩
  match h : q with
  | ⟨.select ⟨is,none,none,[],none,false,[]⟩,[],false,[],none,none,[],_⟩ =>
    if present : is ≠ [] then
      let some ⟨(out,uses),pr⟩ := items s ps is | throw gap
      return ⟨out, uses, h.symm ▸ Valid.select present pr⟩
    else throw gap
  | _ => throw gap
end SQLean.ZippedProjection
