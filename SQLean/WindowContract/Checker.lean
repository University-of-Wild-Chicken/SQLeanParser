import SQLean.RenderContract.Admissibility
import SQLean.WindowContract.Spec
import SQLean.SelectContract.Checker

namespace SQLean.WindowContract
open Advanced SelectContract

private def checkKeys (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) : (fuel : Nat) → (list : List WindowColumn) →
    Except Failure (PLift (KeysValid profile catalog params scope list))
  | _, [] => .ok ⟨.nil⟩
  | 0, _ :: _ => .error exhausted
  | n + 1, key :: rest => do
    let name ← if h : keyNameSupported key then pure (PLift.up h)
      else throw (unsupported "window_key_name" "Window key identifiers require PostgreSQL name normalization")
    let value ← checkCompleteExprCore _ [] (checkExpressionSubquery (n + 1) profile catalog params [])
      (n + 1) profile params scope (keyExpr key)
    match concrete : value.type with
    | none => throw (unsupported "window_key_type" "Window keys require a concrete input column")
    | some t =>
      if cmp : t.base.orderable then
        if coll : keyCollation t value.derivation then
          if uses : value.uses = [] then
            return ⟨.cons name.down (concrete ▸ uses ▸ value.valid) (concrete ▸ value.collationValid) cmp coll
              (← checkKeys profile catalog params scope n rest).down⟩
          else throw (unsupported "window_key" "Window keys must be input column references")
        else throw (unsupported "window_collation" "Window comparison needs a resolved key collation")
      else throw (operatorFailure [some t] false "window_comparison" "Window key has no supported comparison operator")

private def frameDiagnostic (_refuted : FramedRefuted profile catalog params source readScope w es state) : Failure :=
  invalid ("postgresql." ++ state) "PostgreSQL rejects the window frame, offset or aggregate modifiers"

def checkFramed (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (source readScope : Scope) (fuel : Nat) (w : WindowApplication) (es : List Advanced.Expr) :
    Except Failure ((c : OutputColumn) × {uses // FramedValid profile catalog params source readScope w es c uses}) := do
  let keyProof ← checkKeys profile catalog params readScope fuel (keys w.window)
  let typed ← checkExprList fuel params readScope es
  let colls ← checkCollationList fuel profile params readScope es
  if equal : colls.types = typed.types then
    let states := equal ▸ colls.valid
    match selected : selectFrame source readScope w es typed.types colls.derivations with
    | .ok choice => return ⟨choice.column,typed.uses,⟨keyProof.down,⟨_,_,choice.offsetTypes,typed.valid,states,selected⟩⟩⟩
    | .error cause => match status : cause.sqlstate with
      | some _ => throw (frameDiagnostic (FramedRefuted.mk keyProof.down ⟨_,_,_,_,typed.valid,states,selected,status⟩))
      | none => throw (unsupported "window_frame" "This frame requires further key, operator, coercion or variable-scope rules")
  else throw (unsupported "window_frame_input" "Window operands require a consistent type and collation derivation")

private structure Projection (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) (items : List Advanced.SelectItem) where
  output : List OutputColumn
  uses : List Parameter
  valid : ItemsValid profile catalog params scope items output uses

private def checkItems (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) : (fuel : Nat) → (items : List Advanced.SelectItem) →
    Except Failure (Projection profile catalog params scope items)
  | _, [] => .ok ⟨[], [], .nil⟩
  | 0, _ :: _ => .error exhausted
  | n + 1, item :: rest => do
    if ordinary : direct item = false then
      let head ← checkReturningIn (n + 1) profile catalog params [] scope [item]
      let tail ← checkItems profile catalog params scope n rest
      return ⟨head.output ++ tail.output, head.uses ++ tail.uses, .ordinary ordinary head.valid tail.valid⟩
    else
      match eq : item with
      | .expression (.pgScalar (.windowed w) es) alias =>
        if label : ∀ n ∈ alias, n ≠ "" then
          let ⟨c,uses,witness⟩ ← checkFramed profile catalog params scope scope (n+1) w es
          let tail ← checkItems profile catalog params scope n rest
          return ⟨{c with name := alias.getD c.name} :: tail.output, uses ++ tail.uses,
            eq.symm ▸ .framed witness label tail.valid⟩
        else throw (invalid "empty_alias" "A projection alias must be nonempty")
      | .expression (.rowNumber w) alias =>
        if label : ∀ name ∈ alias, name ≠ "" then
          let columns ← checkKeys profile catalog params scope (n + 1) (keys w)
          let tail ← checkItems profile catalog params scope n rest
          return ⟨rowNumberColumn alias :: tail.output, tail.uses, eq.symm ▸ .window columns.down label tail.valid⟩
        else throw (invalid "empty_alias" "A projection alias must be nonempty")
      | _ => throw (unsupported "window_projection" "Expected a direct window-function projection")

private def checkBase (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (fuel : Nat := 1024) : Except Failure (Certificate profile catalog params q) := do
  if fuel = 0 then throw exhausted
  let _ ← (RenderContract.inspectQuery q).mapError (fun _ =>
    unsupported "window_representation" "Query fields must have an exact PostgreSQL representation")
  let ⟨env⟩ ← checkEnvironment profile catalog params
  let gap := unsupported "window_query" "This profile supports direct window-function projections in a plain SELECT with FROM and WHERE"
  match eq : q with
  | ⟨.select ⟨items, src, whereClause, [], none, false, []⟩, [], false, [], none, none, [], false⟩ =>
    if present : items.any direct then
      let source ← checkSource fuel profile catalog params [] src
      let columns ← checkItems profile catalog params source.scope fuel items
      let labels ← if h : columns.output.all (fun col => exactName col.name) then pure (PLift.up h)
        else throw (unsupported "window_label" "Projection labels require PostgreSQL identifier normalization")
      let predicate ← checkPredicateCore _ [] (checkExpressionSubquery fuel profile catalog params [])
        fuel profile params source.scope whereClause
      if ordered : ParameterOrder (columns.uses ++ source.uses ++ predicate.val) then
        return ⟨columns.output, eq.symm ▸ .plain env.wellFormed env.collations env.supported
          present source.valid columns.valid labels.down predicate.property ordered⟩
      else throw (invalid "parameter_notation" "Window queries must use a consistent parameter notation")
    else throw gap
  | _ => throw gap

private structure DeclarationResults (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (probes : List Advanced.Query) where
  entries : List (Advanced.Query × List OutputColumn)
  listed : entries.map Prod.fst = probes
  valid : ∀ e ∈ entries, Valid profile catalog params e.1 e.2

private def checkDeclarations (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) (fuel : Nat) :
    (probes : List Advanced.Query) → Except Failure (DeclarationResults profile catalog params probes)
  | [] => return ⟨[],rfl,by simp⟩
  | p :: ps => do
    let cert ← checkBase profile catalog params p fuel
    let rest ← checkDeclarations profile catalog params fuel ps
    return ⟨(p,cert.output) :: rest.entries,by simp [rest.listed],by
      intro e member
      rcases List.mem_cons.mp member with h | h
      · subst e; exact cert.valid
      · exact rest.valid e h⟩

def check (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (fuel : Nat := 1024) : Except Failure (Certificate profile catalog params q) := do
  if fuel == 0 then throw exhausted
  if needsBinding q then
    match binding : resolvedQueries q with
    | .error (.sql code) => throw (invalid ("postgresql." ++ code) "Invalid window name or specification inheritance")
    | .error (.outside why) => throw (unsupported "window.declarations" why)
    | .ok (child,probes) =>
      let declarations ← checkDeclarations profile catalog params fuel probes
      if handles child then
        let cert ← checkBase profile catalog params child fuel
        return ⟨cert.output,.named binding cert.valid declarations.entries declarations.listed declarations.valid⟩
      let cert ← checkQuery profile catalog params child fuel
      return ⟨cert.output,.plainNamed binding cert.valid declarations.entries declarations.listed declarations.valid⟩
  checkBase profile catalog params q fuel

end SQLean.WindowContract
