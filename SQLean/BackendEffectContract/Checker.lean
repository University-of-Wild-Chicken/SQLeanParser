import SQLean.BackendEffectContract.Spec
import SQLean.SetReturningContract.Checker
import SQLean.RenderContract.Admissibility

namespace SQLean.BackendEffectContract
open Advanced SelectContract

private def gap := unsupported "backend_void_call"
  "Expected one top-level backend function with exact arguments, optionally reading a single set-returning WITH query"

private structure Bindings (p : Profile) (params : SelectContract.ParameterEnv) (ctes : List Advanced.CTE) where
  env : CTEEnv
  uses : List Parameter
  proof : Definitions p params ctes env uses

private def definitions (fuel : Nat) (p : Profile) (params : SelectContract.ParameterEnv) :
    (ctes : List Advanced.CTE) → Except Failure (Bindings p params ctes)
  | [] => return ⟨[],[],.nil⟩
  | [⟨n,q,[],opts⟩] => do
    if ordinary : opts.traversal = false then
      if ok : n ≠ "" ∧ n.utf8ByteSize < 64 then
        let rows ← SetReturningContract.analyze fuel p [] params [] q
        return ⟨[⟨n,rows.output,.ordinary⟩],rows.uses,.setRows ordinary ok rows.valid⟩
      else throw gap
    else throw gap
  | _ => throw gap

private def analyze (fuel : Nat) (p : Profile) (params : SelectContract.ParameterEnv) (q : Advanced.Query) :
    Except Failure (Certificate p params q) := do
  if fuel == 0 then throw exhausted
  if let .error _ := RenderContract.inspectQuery q then throw gap
  let ⟨env⟩ ← checkEnvironment p [] params
  match shape : q with
  | ⟨.select ⟨[.expression (.call ids args) alias],source,none,[],none,false,[]⟩,ctes,false,[],none,none,[],false⟩ =>
    match hf : function? ids with
    | none => throw gap
    | some f => do
      let bindings ← definitions fuel p params ctes
      let src ← checkSource fuel p [] params bindings.env source
      let sub := checkExpressionSubquery fuel p [] params bindings.env
      let ts ← checkExprListCore _ bindings.env sub fuel params src.scope args
      let ds ← checkCollationListCore _ bindings.env sub fuel p params src.scope args
      if same : ts.types = ds.types then
        if exact : soleTextInputs (scalarInputs args ts.types) f.inputs = true then
          match hc : contextualCollations args ts.types ds.derivations (concreteCollationTargets f.inputs) with
          | none => throw gap
          | some inputs =>
            match hm : CollationDerivation.mergeList inputs with
            | none => throw (invalid "collation_conflict" "Conflicting explicit argument collations")
            | some _ =>
              if label : ∀ n ∈ alias, n ≠ "" ∧ n.utf8ByteSize < 64 then
                if order : ParameterOrder (bindings.uses ++ ts.uses ++ src.uses) then
                  return ⟨alias.getD f.name,env.wellFormed,env.supported,env.collations,
                    shape.symm ▸ .projection bindings.proof src.valid hf ts.valid (same.symm ▸ ds.valid)
                      (soleTextInputs_sound exact) hc hm label order⟩
                else throw (invalid "parameter_notation" "Use one parameter notation in lexical order")
              else throw gap
        else throw gap
       else throw gap
  | _ => throw gap

/-- This projection profile uses no physical relations. Missing physical bindings
may exist in the caller's catalog, so unsuccessful subset analysis is a coverage gap. -/
def check (fuel : Nat) (p : Profile) (params : SelectContract.ParameterEnv) (q : Advanced.Query) :
    Except Failure (Certificate p params q) :=
  match analyze fuel p params q with
  | .error (.invalid d) =>
    if d.code == "collation_conflict" || d.code == "parameter_notation" then .error (.invalid d)
    else .error (unsupported "backend_arguments" d.message)
  | other => other

end SQLean.BackendEffectContract
