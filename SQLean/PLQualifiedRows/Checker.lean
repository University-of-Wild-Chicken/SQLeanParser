import SQLean.PLQualifiedRows.Spec
import SQLean.PLMutationRows.Checker

namespace SQLean.PLQualifiedRows
open Advanced SelectContract
open Lean (Json toJson)

def conditions := [
  "Static PL/pgSQL body planning in PostgreSQL 16.15 with variable_conflict=error. For writes the effective table inventory is complete and named composite descriptors and visibility are explicit.",
  "Ordinary writable tables, immediate unconditional conflict keys, built-in casts and operators, default collations and sufficient privileges. No row security, generated or identity columns, rewrite rules, hidden types, or field-call reinterpretation.",
  "Installation, invocation, constraints, triggers, execution-time array bounds and arithmetic overflow, concurrent changes and resulting data remain external.",
  "The ordinary refcursor type and conflict-free block scope are assumed. Cursors start unbound to a portal, use default or NO SCROLL with a fresh portal, and are consumed without an intervening transaction boundary.",
  "Field reads and field assignments require the named descriptor on entry to the iteration. The invocation may deliver zero rows. FETCH can supply nulls at end of input."]

inductive Decision (p : Profile) (ts rows : Catalog) (stmt : Advanced.Statement) where
  | proved (certificate : Certificate p ts rows stmt)
  | rejected (reason : Refutation p ts rows stmt)

private def needed (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

private def literal? (p : Profile) (r : LiteralRow) (fuel : Nat) : Option (PLift (r.Valid p)) := do
  let c ← (checkQuery p [] r.params r.query fuel).toOption
  let ⟨h⟩ ← needed (c.output.map OutputColumn.name = r.names ∧
    c.output.all (·.type.base == .int32) = true)
  return ⟨⟨_,c.valid,h⟩⟩

private def context? (p : Profile) (fuel : Nat) :
    (ctx : Context) → Option (PLift (ctx.Checked p))
  | .plain => some ⟨trivial⟩
  | .argument _ actual _ => literal? p actual fuel
  | .shadow _ other => literal? p other fuel

private def initial? (p : Profile) (fuel : Nat) :
    (dest : Destination) → Option (PLift (dest.Initialized p))
  | .fields _ seed .. => literal? p seed fuel
  | .scalars .. | .fetch .. | .record .. => some ⟨trivial⟩

private def source? (p : Profile) (ts rows : Catalog) (fuel : Nat)
    (layout : CatalogWellFormed (ts ++ rows)) :
    (src : Input) → src.bound ts = true → Option (Σ labels, Source p ts rows src labels)
  | .command _, _ => none
  | .read r, _ => do
    let ⟨valid⟩ ← literal? p r fuel
    return ⟨_,.read r valid⟩
  | .write cmd, present => do
    let b ← PLMutationRows.derive? p ts rows cmd fuel layout present
    let ⟨cols,projected⟩ ← (PLLoopRows.projectCommand? cmd b.columns).attach
    let ⟨typed⟩ ← needed (cols.all (·.type.base == .int32) = true)
    return ⟨_,.write cmd b cols projected typed⟩

def check? (p : Profile) (ts rows : Catalog) (stmt : Advanced.Statement) (fuel := 1024) :
    Option (Decision p ts rows stmt) := do
  guard (fuel > 0)
  let ⟨h,seen⟩ ← (plan? stmt).attach
  let ⟨layout⟩ ← needed (CatalogWellFormed (ts ++ rows))
  let ⟨resolved⟩ ← needed h.Resolved
  let ⟨initial⟩ ← initial? p fuel h.dest
  let ⟨ctx⟩ ← context? p fuel h.consumer.context
  let ⟨complete⟩ ← needed ((h.dest.moves.map Prod.fst).Perm h.outputs)
  if missing : h.input.returns = false then return .rejected (.noResult h seen missing)
  match present : h.input.bound ts with
  | false =>
    let .write cmd := h.input | none
    guard (PLMutationRows.absentUserTarget ts rows cmd)
    return .rejected (.target h seen present)
  | true =>
    let ⟨labels,src⟩ ← source? p ts rows fuel layout h.input present
    let ⟨distinct⟩ ← needed (h.dest.slots labels).Nodup
    let ⟨width⟩ ← needed ((h.dest.slots labels).length = labels.length)
    for n in (h.required labels).attach do
      if absent : n.val ∉ h.dest.visible h.outputs labels then
        guard (h.dest matches .record .. | .fields ..)
        return .rejected (.field h seen labels src n.val n.property absent)
    let ⟨visible⟩ ← needed (∀ n ∈ h.required labels, n ∈ h.dest.visible h.outputs labels)
    let ⟨delivered⟩ ← needed (∀ step ∈ h.dest.moves, step.2 ∈ h.dest.slots labels)
    return .proved ⟨h,seen,resolved,initial,ctx,labels,src,distinct,width,visible,delivered,complete⟩

def Decision.issue : Decision p ts rows stmt → Option Diagnostic
  | .proved _ => none
  | .rejected (.noResult ..) =>
    some ⟨"plpgsql_loop.no_result","A cursor or FOR loop requires a row-producing SQL command"⟩
  | .rejected (.target ..) =>
    some ⟨"postgresql.42P01","The cursor or FOR source requires an absent mutation target"⟩
  | .rejected (.field ..) =>
    some ⟨"postgresql.42703","A field read or assignment is absent from the record descriptor"⟩

private def destinationJson : Destination → Json
  | .scalars _ => Json.mkObj [("kind",toJson "scalarFor")]
  | .record c r _ => Json.mkObj [("kind",toJson "cursorFor"),("cursor",toJson c),("record",toJson r)]
  | .fields r init _ direct _ => Json.mkObj [("kind",toJson "fieldFor"),("record",toJson r),
      ("initialized",toJson init.names),("scalars",toJson direct)]
  | .fetch c b _ => Json.mkObj [("kind",toJson "fetch"),("cursor",toJson c),("bound",toJson b)]

private def inputJson : Input → Json
  | .command _ => Json.mkObj [("producesRows",toJson false)]
  | .read r => Json.mkObj [("kind",toJson "select"),("names",toJson r.names)]
  | .write cmd => Json.mkObj [("kind",toJson (if cmd.action.input.isSome then "upsert" else "update")),
      ("target",toJson (cmd.schema.toList ++ [cmd.relation])),
      ("cte",toJson (cmd.site.cte.map PLMutationRows.Projection.name)),
      ("projection",toJson (cmd.site.cte.map PLMutationRows.Projection.items))]

private def contextJson : Context → Json
  | .plain => Json.null
  | .argument name .. => Json.mkObj [("formal",toJson name)]
  | .shadow outer _ => Json.mkObj [("cursorScope",toJson (if outer then "outer" else "inner"))]

private def shapeJson (h : Plan) (labels : Option (List Name)) : Json :=
  Json.mkObj [("block",toJson h.blockName),("loop",toJson h.consumer.label),
    ("context",contextJson h.consumer.context),("references",toJson h.consumer.refs),("destination",destinationJson h.dest),
    ("input",inputJson h.input),("sourceColumns",toJson labels),
    ("slots",toJson (labels.map h.dest.slots)),("outputs",toJson h.dest.moves)]

def Decision.json : Decision p ts rows stmt → Json
  | .proved c => shapeJson c.plan (some c.labels)
  | .rejected (.target h ..) | .rejected (.noResult h ..) => shapeJson h none
  | .rejected (.field h _ labels _ n ..) => (shapeJson h (some labels)).setObjVal! "missingField" (toJson n)

end SQLean.PLQualifiedRows
