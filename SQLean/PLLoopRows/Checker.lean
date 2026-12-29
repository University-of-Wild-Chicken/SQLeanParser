import SQLean.PLLoopRows.Spec
import SQLean.PLMutationRows.Checker

namespace SQLean.PLLoopRows
open Advanced SelectContract
open Lean (Json toJson)

def conditions := PLMutationRows.conditions ++ [
  "Each delivered record must supply every referenced field before RETURN NEXT. A missing field is an error if that iteration executes. The loop may deliver zero rows."]

inductive Decision (p : Profile) (ts rows : Catalog) (stmt : Advanced.Statement) where
  | proved (certificate : Certificate p ts rows stmt)
  | rejected (reason : Refutation p ts rows stmt)

private def needed (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

def check? (p : Profile) (ts rows : Catalog) (stmt : Advanced.Statement) (fuel := 1024) :
    Option (Decision p ts rows stmt) := do
  guard (fuel > 0)
  let ⟨l,seen⟩ ← (loop? stmt).attach
  let ⟨layout⟩ ← needed (CatalogWellFormed (ts ++ rows))
  match produced : CopyContract.producesRows l.tree with
  | false =>
    guard (l.tree matches .update .. | .insert .. | .delete .. | .merge ..)
    return .rejected (.noResult l seen produced)
  | true =>
    let ⟨q,found⟩ ← (plan? stmt).attach
    let ⟨complete⟩ ← needed ((q.transfers.map Prod.fst).Perm (q.command.site.locals.map Prod.fst))
    match present : PLMutationRows.bound ts q.command with
    | false =>
      guard (PLMutationRows.absentUserTarget ts rows q.command)
      return .rejected (.target q found present)
    | true =>
      let write ← PLMutationRows.derive? p ts rows q.command fuel layout present
      let ⟨fields,exposed⟩ ← (project? q write.columns).attach
      let ⟨distinct⟩ ← needed ((fields.map OutputColumn.name).Nodup)
      let source : Source p ts rows q := ⟨write,fields,exposed,distinct⟩
      for step in q.transfers.attach do
        if absent : step.val.2 ∉ fields.map OutputColumn.name then
          return .rejected (.field q found source step.val step.property absent)
      let ⟨valid⟩ ← needed (∀ step ∈ q.transfers, Delivers q fields step)
      return .proved ⟨by simp [seen,produced],q,found,source,complete,valid⟩

def Decision.issue : Decision p ts rows stmt → Option Diagnostic
  | .proved _ => none
  | .rejected (.noResult ..) =>
    some ⟨"plpgsql_loop.no_result","A record loop requires a row-producing SQL command"⟩
  | .rejected (.target ..) =>
    some ⟨"postgresql.42P01","The record loop's mutation target is absent"⟩
  | .rejected (.field ..) =>
    some ⟨"postgresql.42703","The record loop reads a field absent from its row descriptor"⟩

private def shapeJson (q : Plan) (source : Option (Source p ts rows q)) : Json :=
  let c := q.command
  Json.mkObj [("record",toJson q.variableName),("target",toJson (c.schema.toList ++ [c.relation])),
    ("command",toJson (if c.action.input.isSome then "upsert" else "update")),
    ("cte",toJson (c.site.cte.map (·.name))),("aliases",toJson (c.site.cte.map (·.aliases))),
    ("projection",toJson (c.site.cte.map (·.items))),
    ("returned",toJson (source.map (fun h => h.write.columns.map OutputColumn.name))),
    ("recordFields",toJson (source.map (fun h => h.fields.map OutputColumn.name))),
    ("leafWrites",toJson (source.map (fun h => h.write.leaves.length))),
    ("assignments",toJson (q.transfers.map fun (dest,attr) =>
      Json.mkObj [("output",toJson dest),("field",toJson attr)]))]

def Decision.json : Decision p ts rows stmt → Json
  | .proved c => shapeJson c.plan (some c.source)
  | .rejected (.noResult l ..) =>
    Json.mkObj [("record",toJson l.variableName),("producesRows",toJson false)]
  | .rejected (.target q ..) => shapeJson (p := p) (ts := ts) (rows := rows) q none
  | .rejected (.field q _ s step ..) =>
    (shapeJson q (some s)).setObjVal! "missingField" (toJson step.2)

end SQLean.PLLoopRows
