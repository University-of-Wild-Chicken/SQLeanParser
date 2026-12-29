import SQLean.PLMutationRows.Spec
import SQLean.MutationTreeContract.Checker
import SQLean.MergeFieldContract.Checker
import SQLean.InitialCatalog.Relations
import Lean.Data.Json

namespace SQLean.PLMutationRows
open Advanced SelectContract MergeFieldContract
open Lean (Json toJson)

def conditions := [
  "Static PL/pgSQL body planning in PostgreSQL 16.15 under variable_conflict=error. The effective table inventory is complete. Named composite attributes and visibility are supplied explicitly.",
  "Ordinary writable tables, immediate unconditional conflict keys, built-in casts, default collations and sufficient privileges. No row security, generated or identity columns, rewrite rules, shadowing or field-call reinterpretation.",
  "No installation or invocation is certified. STRICT row counts, constraints, triggers, array bounds at execution, concurrent changes and resulting data remain external."]

def supportedSource (source : String) : Bool := Id.run do
  let .ok obj := Json.parse source >>= Json.getObj? | return false
  return (obj.get? "tables").any (·.getArr?.isOk) &&
    obj.toList.all fun (k,v) => k == "tables" || k == "plpgsqlCompositeTypes" ||
      (k == "rawModeVariables" && v == Json.arr #[])

private def checked {α : Type} (x : Except Failure α) : Option {a // x = .ok a} :=
  match x with
  | .ok a => some ⟨a,rfl⟩
  | .error _ => none

private def needed (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

private def input? (p : Profile) (ts : Catalog) (fuel : Nat) :
    (tree : Option MutationTree) → Option (PLift (CopyContract.Field.Input p ts tree))
  | none => some ⟨trivial⟩
  | some tree => do
    let c ← (MutationTreeContract.check p (scalars ts) [] tree fuel).toOption
    return ⟨⟨_,c.valid⟩⟩

def derive? (p : Profile) (ts rows : Catalog) (r : Request) (fuel : Nat)
    (layout : CatalogWellFormed (ts ++ rows)) (present : bound ts r = true) :
    Option (Body p ts rows r) := do
  let ⟨table,found⟩ ← (resolve ts r.relation r.schema).attach
  let ⟨declared⟩ ← needed (described rows table = true ∧ rows.all (described rows) = true)
  let ⟨dest⟩ ← needed (destinations ts r table = true)
  let ⟨safe⟩ ← needed (CopyContract.Field.safeProjection ts r.action table = true)
  let env ← (checkEnvironment p (scalars ts) []).toOption
  let source ← input? p ts fuel r.action.input
  let req ← checked (CopyContract.Field.assignments (ts ++ rows) table r.action)
  let leaves ← checked (MergeFieldContract.leaves (ts ++ rows) table req.val)
  let bounds ← (checkBounds p (scalars ts) [] .empty fuel (groups req.val.targets)).toOption
  let child := checkExpressionSubquery fuel p (scalars ts) [] []
  let values ← (MutationContract.checkWrites p (scalars ts) [] [] .empty child fuel req.val.values leaves.val).toOption
  let cols ← checked (r.action.returning.mapM (CopyContract.Field.result (ts ++ rows) table))
  let ⟨int⟩ ← needed (cols.val.all (·.type.base == .int32) = true)
  let ⟨hb⟩ ← needed (bounds.val = [])
  let ⟨hv⟩ ← needed (values.val = [])
  return ⟨present,layout,⟨env.down.wellFormed,env.down.supported,env.down.collations⟩,table,found,declared,dest,safe,
    source.down,req.val,req.property,leaves.val,leaves.property,hb ▸ bounds.property,hv ▸ values.property,
    cols.val,cols.property,int⟩

inductive Decision (p : Profile) (ts rows : Catalog) (stmt : Advanced.Statement) where
  | proved (certificate : Certificate p ts rows stmt)
  | rejected (reason : Refutation p ts rows stmt)

def absentUserTarget (ts rows : Catalog) (r : Request) :=
  r.schema.isNone && !InitialCatalog.relationNames.contains r.relation &&
    (ts ++ rows).all (·.name != r.relation)

def check? (p : Profile) (ts rows : Catalog) (stmt : Advanced.Statement) (fuel := 1024) :
    Option (Decision p ts rows stmt) := do
  guard (fuel > 0)
  let ⟨r,found⟩ ← (request? stmt).attach
  let ⟨layout⟩ ← needed (CatalogWellFormed (ts ++ rows))
  match present : bound ts r with
  | false =>
    guard (absentUserTarget ts rows r)
    return .rejected (.missing r found present)
  | true =>
    let b ← derive? p ts rows r fuel layout present
    match fits : matchesRow r b.columns with
    | true => return .proved ⟨r,found,b,fits⟩
    | false =>
      -- INTO can coerce, pad or truncate in PL/pgSQL. An exact mismatch
      -- only refutes RETURN QUERY in this non-polymorphic table profile.
      match query : r.site.route with
      | .returnQuery => return .rejected (.mismatch r found b query fits)
      | _ => none

def Decision.issue : Decision p ts rows stmt → Option Diagnostic
  | .proved _ => none
  | .rejected (.missing ..) => some ⟨"postgresql.42P01","Mutation target is absent from the table inventory"⟩
  | .rejected (.mismatch ..) => some ⟨"postgresql.42804","RETURN QUERY descriptor differs from RETURNS TABLE"⟩

private def routeJson : Route → Json
  | .iteration names => Json.mkObj [("kind",toJson "iteration"),("variables",toJson names)]
  | .recordLoop n => Json.mkObj [("kind","recordLoop"),("record",toJson n)]
  | .returnQuery => Json.mkObj [("kind","returnQuery")]
  | .returnNext strict => Json.mkObj [("kind","returnNext"),("strict",toJson strict)]
  | .store strict n s =>
    Json.mkObj [("kind","insert"),("strict",toJson strict),("table",toJson n),("schema",toJson s)]

private def shapeJson (r : Request) (body : Option (Body p ts rows r)) : Json :=
  Json.mkObj [("target",toJson (r.schema.toList ++ [r.relation])),
    ("command",toJson (if r.action.input.isSome then "upsert" else "update")),
    ("destination",routeJson r.site.route),("locals",toJson (r.site.locals.map Prod.fst)),
    ("cte",toJson (r.site.cte.map Projection.name)),("aliases",toJson (r.site.cte.map Projection.aliases)),
    ("returned",toJson (body.map fun b => b.columns.map OutputColumn.name)),
    ("projected",toJson (body.map fun b => resultNames r b.columns)),
    ("types",toJson (body.map fun b => b.columns.map fun _ => "int32")),
    ("leafWrites",toJson (body.map fun b => b.leaves.length))]

def Decision.json : Decision p ts rows stmt → Json
  | .proved c => shapeJson c.request (some c.body)
  | .rejected (.missing r ..) => shapeJson (p := p) (ts := ts) (rows := rows) r none
  | .rejected (.mismatch r _ b ..) => shapeJson r (some b)

end SQLean.PLMutationRows
