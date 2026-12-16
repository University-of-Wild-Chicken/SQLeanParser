import SQLean.CallContract.Json
import SQLean.RenderContract.Admissibility
import SQLean.SchemaJson
import SQLean.SelectContract.Checker

/-! Stock generate_series overload ambiguity under supplied routine metadata.
A table list alone cannot exclude a user-defined exact smallint overload. -/
namespace SQLean.SuppliedSeries
open Advanced SelectContract

def profileName := "sqlean-pg16-supplied-series-v0.1"

def conditions := [
  "The routineRegistry lists every non-system routine visible in public. The stock pg_catalog precedes public.",
  "PostgreSQL 16.15 generate_series overloads, implicit numeric casts and preferred types match the stock catalog."]

private def inputs? (q : Advanced.Query) : Option (List Name × List Advanced.Expr) := do
  let ⟨.select sel,[],false,[],none,none,[],false⟩ := q | none
  let some (.rangeFunction (.call path args) ..) := sel.source | none
  guard (builtinName path == some "generate_series" && (args.length == 2 || args.length == 3))
  guard (args.all fun
    | .cast (.literal _) ⟨.smallInt,[]⟩ | .cast .null ⟨.smallInt,[]⟩ => true
    | _ => false)
  return (path,args)

private def inventory? (schema : String) (path : List Name) : Option CallContract.Registry := do
  let fields ← (Lean.Json.parse schema >>= Lean.Json.getObj?).toOption
  guard (fields.toList.all (fun (k,_) => ["tables","routineRegistry"].contains k))
  let some reg ← (CallContract.decodeRegistry schema).toOption | none
  guard (reg.wellFormed && reg.concrete && reg.searchPath == ["public"] &&
    reg.definitions.all (fun d => d.schema == some "public") &&
    !CallContract.hasVisibleFunctionName reg path)
  return reg

/-- Both arities have the three homogeneous numeric candidates. Each
argument coerces to all three targets. No candidate obtains an exact
match or a preferred-type advantage, and there are no unknown inputs. -/
def tied (types : List SelectContract.ExprType) : Bool :=
  let targets := [ScalarType.int32,.int64,.numeric []]
  (types.length == 2 || types.length == 3) &&
    types.all (fun a => a.any (fun t => t.base == .smallInt &&
      targets.all (fun u => t.base != u && implicitCast t.base u && !preferredType u)))

structure Ambiguous (schema : String) (q : Advanced.Query) : Prop where
  witnesses : ∃ catalog path args reg ts,
    inputs? q = some (path,args) ∧ inventory? schema path = some reg ∧
    Advanced.decodeCatalogJson schema = .ok catalog ∧ EnvironmentEvidence .basicV37 catalog [] ∧
    ExprListValid [] .empty args ts [] ∧ tied ts = true

def check? (schema : String) (q : Advanced.Query) (fuel : Nat) : Option (PLift (Ambiguous schema q)) := do
  match shape : inputs? q with
  | none => none
  | some (path,args) =>
    let .ok _ := RenderContract.inspectQuery q | none
    match supplied : inventory? schema path, decoded : Advanced.decodeCatalogJson schema with
    | some reg,.ok cat =>
      let env ← (checkEnvironment .basicV37 cat []).toOption
      let typed ← (checkExprList fuel [] .empty args).toOption
      if quiet : typed.uses = [] then
        if tie : tied typed.types then
          return ⟨⟨cat,path,args,reg,_,shape,supplied,decoded,env.down,quiet ▸ typed.valid,tie⟩⟩
      none
    | _,_ => none

end SQLean.SuppliedSeries
