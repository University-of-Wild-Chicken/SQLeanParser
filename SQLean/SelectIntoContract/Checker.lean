import SQLean.SelectIntoContract.Spec
import SQLean.SelectContract.Descriptor.Checker

namespace SQLean.SelectIntoContract
open Advanced SelectContract

private def outside := unsupported "select_into.catalog" "SELECT INTO needs an exact table, namespace and row-type inventory"

def check (p : Profile) (tables : Catalog) (ps : ParameterEnv) (ns : TableNamespace.State) (s : ViewDefinitionContract.State)
    (target : SelectIntoTarget) (q : Advanced.Query) (fuel : Nat) : Except Failure (Certificate p tables ps ns s target q) := do
  if fuel == 0 then throw exhausted
  if left : hasSelect q then
    if before : ViewDefinitionContract.legal ns s tables then
      let cat := ViewDefinitionContract.queryCatalog ns s tables
      let c ← (Descriptor.check p cat ps q fuel).mapError fun e => match e with
        | .invalid d =>
          if d.code == "relation_binding" && ns.relations.any (fun (schema,n) =>
              !cat.any (fun t => t.schema == some schema && t.name == n)) then outside else e
        | _ => e
      match h : create tables ns s target c.output with
      | .error .outside => throw outside
      | .error (.sql code) => throw (invalid ("postgresql." ++ code) "The SELECT INTO target or stored fields are invalid")
      | .ok r =>
        if post : TableNamespace.wellFormed r.after = true ∧ TableNamespace.compatible r.after r.tables = true then
          let ⟨env⟩ ← checkEnvironment p r.tables []
          return ⟨before,left,c.output,c.valid,r,h,post,env.wellFormed,env.collations⟩
        throw outside
    throw outside
  throw (invalid "select_into.position" "The INTO target belongs to the leftmost SELECT")

end SQLean.SelectIntoContract
