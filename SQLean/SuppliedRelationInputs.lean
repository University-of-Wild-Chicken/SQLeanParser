import SQLean.SelectContract.RequiredCallLookup
import SQLean.SelectContract.DependencyLookup
import SQLean.SuppliedAbsentCall

/-! A stock function with a single regclass argument coerces a literal
during parse analysis. The table inventory covers names only under the
stated path assumptions. It includes named key indexes. An omitted
routine registry cannot exclude an overload accepting the literal as text. -/
namespace SQLean.SuppliedRelationInputs
open Advanced SelectContract Dependencies RequiredCalls

def profileName := "sqlean-pg16-supplied-relation-inputs-v0.1"

def conditions := [
  "The concrete public registry and PostgreSQL 16.15 give all visible routine candidates. The selected stock function has a single regclass input, with no competing casts or hooks.",
  "The table descriptors, named key indexes and stock names cover all relations on the searched path, including sequences, views and temporary relations. Another error may be reported first."]

structure Need (tables : Catalog) (reg : CallContract.Registry) where
  signature : RequiredCallLookup.Signature reg
  relation : Name
  schema : Option Name
  absent : ClosedAlter.Absent tables InitialCatalog.relationNames relation

def Covers (need : Need tables reg) (v : ScopedInputs.Candidates) (s : NominalContract.Snapshot) : Prop :=
  v need.signature.path 1 = [(need.signature.proc.oid,[2205])] ∧
  ∀ id ∈ s.relations, id.schema ∈ (need.schema.map List.singleton).getD s.searchPath →
    ClosedAlter.Represented tables InitialCatalog.relationNames id.name

structure Miss (tables : Catalog) (reg : CallContract.Registry) (root : Fragment) where
  need : Need tables reg
  excludes : ∀ {rs ts} v s, Covers need v s → ¬ Analyzed rs ts v s root

abbrev Result (tables : Catalog) (reg : CallContract.Registry) (root : Fragment) :=
  Option (Miss tables reg root)

private def lift (edge : Requires root child) (hit : Result tables reg child) : Result tables reg root := do
  let m ← hit
  return ⟨m.need,fun v s covered h => m.excludes v s covered (RequiredCalls.descend (.mandatory edge) h)⟩

private def input? (tables : Catalog) (reg : CallContract.Registry) (path : List Name) (raw : String) :
    Result tables reg (.term (.call path [.literal (.text raw)])) := do
  let n ← builtinName path
  guard (!tables.any (·.name == n))
  match candidates : InitialCatalog.Functions.candidates n 1 with
  | [p] =>
    if h : builtinName path = some p.name ∧ n = p.name ∧ p.variadicText = false ∧
        p.inputs = [2205] ∧ p.name ∉ reg.definitions.map (·.name) ∧ p.name ∉ InitialCatalog.catalogNames then
      let sig : RequiredCallLookup.Signature reg :=
        ⟨path,p,h.1,by rw [← h.2.1]; exact candidates,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩
      let (ns,id) ← match raw.splitOn "." with
        | [id] => some (none,id)
        | [k,id] => some (some k,id)
        | _ => none
      guard (!id.startsWith "pg_" && ns.all (fun k => !k.startsWith "pg_" && k != "information_schema"))
      if hit : reference raw id ns ∧ id ∉ InitialCatalog.relationNames ∧
          DDLContract.namespaceAvailable tables id = true then
        let miss : ClosedAlter.Absent tables InitialCatalog.relationNames id := ⟨hit.2.1,hit.2.2⟩
        return ⟨⟨sig,id,ns,miss⟩,by
          intro rs ts v s covered proof
          obtain ⟨only,complete⟩ := covered
          obtain ⟨k,visible,found⟩ := RequiredCalls.stock hit.1 only proof
          exact miss.excludes (complete ⟨k,id⟩ found visible)⟩
    none
  | _ => none

private def term (tables : Catalog) (reg : CallContract.Registry) :
    Nat → (e : Advanced.Expr) → Result tables reg (.term e)
  | _+1,.call path [.literal (.text raw)] => input? tables reg path raw
  | k+1,.binary _ l r => lift .left (term tables reg k l) <|> lift .right (term tables reg k r)
  | k+1,.unary _ e => lift .unary (term tables reg k e)
  | k+1,.cast e _ => lift .cast (term tables reg k e)
  | _,_ => none

private def selected (tables : Catalog) (reg : CallContract.Registry) (s : Advanced.Select) :
    Result tables reg (.select s) :=
  (s.items.attach.findSome? fun
    | ⟨.expression e _,mem⟩ => lift (.project mem) (term tables reg 128 e)
    | _ => none) <|>
  match h : s.whereClause with
  | some e => lift (.predicate h) (term tables reg 128 e)
  | none => none

structure Refutation (src : String) (q : Advanced.Query) where
  snapshot : SuppliedAbsentCall.Snapshot
  decoded : SuppliedAbsentCall.decode? src = some snapshot
  isolated : DDLContract.isolatedTables snapshot.tables = true
  miss : Miss snapshot.tables snapshot.registry (.query q)

def check? (src : String) (q : Advanced.Query) : Option (Refutation src q) := do
  let .ok _ := RenderContract.inspectQuery q | none
  match decoded : SuppliedAbsentCall.decode? src with
  | some snap =>
    if safe : DDLContract.isolatedTables snap.tables then
      match shape : q with
      | ⟨.select s,[],false,_,_,_,_,_⟩ =>
        let failure : Result snap.tables snap.registry (.query q) :=
          shape.symm ▸ lift .plain (selected snap.tables snap.registry s)
        return ⟨snap,decoded,safe,← failure⟩
      | _ => none
    none
  | none => none

end SQLean.SuppliedRelationInputs
