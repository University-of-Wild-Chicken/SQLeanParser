import SQLean.ViewDefinitionContract.Checker
import SQLean.ExplainContract.Spec
import SQLean.SuppliedGroupedInto
import SQLean.SuppliedAbsentCall
import SQLean.SystemAttributeContract.Spec

/-! EXPLAIN without ANALYZE checks the query and destination but does
not install a table or save a materialized view. Use the same closed
ordinary namespace as SELECT INTO, checking that creation would be legal.
A materialized view additionally requires a permanent source. -/
namespace SQLean.SuppliedPlanDestination
open Advanced SelectContract

def profileName := "sqlean-pg16-supplied-plan-destination-v0.1"
def conditions := SuppliedGroupExpressions.conditions ++ [
  "The supplied public tables are permanent. The public creation namespace, visible relations, row types and create privileges are complete under the default SELECT INTO catalog.",
  "The destination name and its array type have no other occupants. This is non-executing EXPLAIN. No rows, table or stored view are created."]

private def permanentInput (ts : Catalog) (q : Advanced.Query) : Bool := Id.run do
  let ⟨.select s,[],false,_,none,none,[],false⟩ := q | return false
  let some (.table n _ _ ns) := s.source | return false
  return ns.all (· == "public") && ts.any (fun t => t.name == n && t.schema.getD "public" == "public")

private def destination (schema : Option Name) (name : Name) : SelectIntoTarget :=
  ⟨.permanent,⟨name,schema,none⟩⟩

inductive Command (ts : Catalog) : ExplainChild → SelectIntoTarget → Advanced.Query → Prop where
  | into : Command ts (.selectInto t q) t q
  | creation (permanent : mv = true → permanentInput ts q = true) :
      Command ts (.materialization (.create mv false ns n [] q true)) (destination ns n) q

private def command? (ts : Catalog) (cmd : ExplainChild) :
    Option {pair : SelectIntoTarget × Advanced.Query // Command ts cmd pair.1 pair.2} := do
  match h : cmd with
  | .selectInto t q => return ⟨(t,q),h.symm ▸ Command.into⟩
  | .materialization (.create mv false ns n [] q true) =>
    if ok : mv = true → permanentInput ts q = true then
      return ⟨(destination ns n,q),h.symm ▸ Command.creation ok⟩
    none
  | _ => none

private def eligible (schema : String) (ts : Catalog) (t : SelectIntoTarget) :=
  (PLpgSQL.LocalValue.tablesOnly schema || (SuppliedAbsentCall.tablesOnly? schema).isSome) &&
    !ts.isEmpty && SystemAttributeContract.ordinary ts &&
    ts.all (fun x => x.schema.getD "public" == "public") &&
    t.persistence == .permanent && t.relation.schema.all (· == "public") &&
    t.relation.database.isNone && TableNamespace.idOK ("_" ++ t.relation.name) &&
    !ts.any (fun x => x.name == "_" ++ t.relation.name)

private def namespaceFor (tables : Catalog) :=
  ViewDefinitionContract.namespaceFor none tables [] {}

structure Certificate (schema : String) (opts : List ExplainOption) (cmd : ExplainChild) where
  plan : ExplainContract.OptionsValid opts ∧ explainFlag opts .analyze = false
  tables : Catalog
  decoded : Advanced.decodeCatalogJson schema = .ok tables
  target : SelectIntoTarget
  query : Advanced.Query
  child : Command tables cmd target query
  ordinary : eligible schema tables target = true
  projected : SuppliedGroupedInto.Certificate tables (namespaceFor tables) {} target query

def check? (schema : String) (opts : List ExplainOption) (cmd : ExplainChild) :
    Option (Certificate schema opts cmd) := do
  if plan : ExplainContract.OptionsValid opts ∧ explainFlag opts .analyze = false then
    match h : Advanced.decodeCatalogJson schema with
    | .ok ts =>
      let child ← command? ts cmd
      if ok : eligible schema ts child.val.1 then
        let p ← SuppliedGroupedInto.check? ts (namespaceFor ts) {} child.val.1 child.val.2
        return ⟨plan,ts,h,_,_,child.property,ok,p⟩
      none
    | _ => none
  none

end SQLean.SuppliedPlanDestination
