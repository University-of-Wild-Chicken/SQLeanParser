import SQLean.MergeFieldContract.Spec
import SQLean.MutationContract.Checker

namespace SQLean.MergeFieldContract
open Advanced SelectContract MutationContract

def profileName := "sqlean-pg16-composite-insert-v0.1"

def conditions := [
  "Writable base tables and named row descriptors match the effective PostgreSQL 16.15 namespace. Supplied field names and types are complete, including any array element type. Ordinary built-in casts, operators and default field collations apply.",
  "No identity, generated columns or rewrite rules. Privileges, triggers, constraints, array bounds at execution and the number of affected rows are external."]

def checkBounds (p : Profile) (c : Catalog) (ps : SelectContract.ParameterEnv)
    (src : SelectContract.Scope) : (fuel : Nat) → (xss : List (List Subscript)) →
    Except Failure {uses // Bounds p c ps src xss uses}
  | 0,_ => .error exhausted
  | _+1,[] => pure ⟨[],.nil⟩
  | fuel+1,xs :: xss => do
    let child := checkExpressionSubquery fuel p c ps []
    let b ← checkSubscriptsCore _ [] child fuel ps src xs
    let coll ← checkCollationListCore _ [] child fuel p ps src (xs.flatMap Subscript.expressions)
    let tail ← checkBounds p c ps src fuel xss
    return ⟨_,.cons b.valid coll.valid tail.property⟩

def check (p : Profile) (tables rows : Catalog) (ps : SelectContract.ParameterEnv)
    (stmt : Advanced.Statement) (fuel : Nat) : Except Failure (Certificate p tables rows ps stmt) := do
  match extracted : request? stmt with
  | none => throw (unsupported "merge_field_shape" "Expected a field INSERT")
  | some request =>
    match found : resolve tables request.table request.schema with
    | none => throw (unsupported "merge_field_relation" "Supply the target table")
    | some table =>
      if layout : CatalogWellFormed (tables ++ rows) then
        let env ← checkEnvironment p (scalars tables) ps
        if isolatedReads : isolated fuel tables table request then
          let child := checkExpressionSubquery fuel p (scalars tables) ps []
          let t ← checkTargetScope fuel p (scalars tables) ps request.table request.alias request.schema
          let s ← checkSource fuel p (scalars tables) ps [] request.source
          let join ← checkMergeJoin fuel p (scalars tables) ps [] (t.scope ++ s.scope) request.join
          let cond ← checkPredicateCore _ [] child fuel p ps s.scope request.condition
          match paths : leaves (tables ++ rows) table request with
          | .error issue => throw issue
          | .ok columns =>
            let bounds ← checkBounds p (scalars tables) ps s.scope fuel (groups request.targets)
            let values ← checkWrites p (scalars tables) ps [] s.scope child fuel request.values columns
            if ordered : ParameterOrder (t.uses ++ s.uses ++ join.val ++ cond.val ++ bounds.val ++ values.val) then
              return ⟨request,extracted,table,found,layout,env.down.supported,env.down.wellFormed,
                env.down.collations,⟨fuel,isolatedReads⟩,t.scope,s.scope,t.uses,s.uses,join.val,cond.val,
                bounds.val,values.val,columns,t.valid,s.valid,join.property,cond.property,paths,
                bounds.property,values.property,ordered⟩
            throw (invalid "parameter_order" "Invalid PostgreSQL parameter order")
        throw (unsupported "merge_field_scope" "The field insertion needs additional relation or expression scope rules")
      throw (invalid "merge_field_environment" "The table and row inventories must have distinct identities and well-formed columns")

end SQLean.MergeFieldContract
