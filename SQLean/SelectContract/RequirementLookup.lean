import SQLean.SelectContract.Requirements
import SQLean.SelectContract.RequiredCallLookup
import SQLean.NominalContract.CastLookup

namespace SQLean.SelectContract.RequirementLookup
open Advanced Requirements NominalContract
open Lean (Json toJson)

def profileName := "sqlean-pg16-select-requirements-v0.1"

structure Catalogs (src : String) where
  snapshot : Snapshot
  registry : CallContract.Registry
  tables : Advanced.decodeCatalogJson src = .ok []
  types : NominalContract.decode? src = .ok (some snapshot)
  routines : CallContract.decodeRegistry src = .ok (some registry)
  valid : WellFormed snapshot
  concrete : registry.wellFormed = true ∧ registry.concrete = true
  path : snapshot.searchPath = ["pg_catalog","public"] ∧ registry.searchPath = ["public"]
  closed : "pg_catalog" ∈ snapshot.closedNamespaces ∧ "public" ∈ snapshot.closedNamespaces

def catalogs? (src : String) : Option (Catalogs src) := do
  let obj ← (Json.parse src >>= Json.getObj?).toOption
  guard (obj.toList.all (fun (k,v) =>
    ["tables","typeCatalog","routineRegistry"].contains k || (k == "rawModeVariables" && v == Json.arr #[])))
  guard ((obj.get? "typeCatalog").isSome && (obj.get? "routineRegistry").isSome)
  match ts : Advanced.decodeCatalogJson src, types : NominalContract.decode? src,
      routines : CallContract.decodeRegistry src with
  | .ok [],.ok (some s),.ok (some r) =>
    guard (r.definitions.all (fun d => d.schema == some "public" && RoutineContract.exactIdentifier d.name))
    if ok : WellFormed s ∧ (r.wellFormed = true ∧ r.concrete = true) ∧
        (s.searchPath = ["pg_catalog","public"] ∧ r.searchPath = ["public"]) ∧
        "pg_catalog" ∈ s.closedNamespaces ∧ "public" ∈ s.closedNamespaces then
      return ⟨s,r,ts,types,routines,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩
    none
  | _,_,_ => none

inductive Reason (c : Catalogs src) where
  | cast (schema : Option Name) (name : Name)
  | special (name : Name)
  | procedure (name : Name)
  | call (reason : RequiredCallLookup.Reason c.registry)

def Covered (c : Catalogs src) (reason : Reason c) (types : RequiredTypes.Inventory)
    (v : ScopedInputs.Candidates) (relations : Snapshot) : Prop :=
  RequiredTypes.Covers types c.snapshot NominalContract.CastLookup.stock [] ∧
  match reason with
  | .call reason => RequiredCallLookup.Covers v relations reason
  | _ => True

structure Refusal (src : String) (q : Advanced.Query) where
  catalogs : Catalogs src
  reason : Reason catalogs
  excludes : ∀ types v s, Covered catalogs reason types v s →
    ¬ Bound types catalogs.snapshot (StockCallLookup.routines catalogs.registry)
      InitialCatalog.catalogNames v s q

private def need? (c : Catalogs src) (q : Advanced.Query) (n : Name) (need : Needs n q) (proc := false) :
    Option (Refusal src q) := do
  guard (RoutineContract.exactIdentifier n)
  if absent : n ∉ StockCallLookup.routines c.registry ∧ n ∉ InitialCatalog.catalogNames then
    return ⟨c,if proc then .procedure n else .special n,fun _ _ _ _ => missing absent need⟩
  none

private def special? (c : Catalogs src) (q : Advanced.Query) : Option (Refusal src q) := do
  match body : q.body with
  | .select core =>
    if let some hit := core.items.attach.findSome? (fun
        | ⟨.expression e _,item⟩ => do
          match requested : demanded core.source e with
          | some n => need? c q n (.target body item requested)
          | none =>
            match input : projectedProcedure e with
            | some n => need? c q n (.procedure body item input) true
            | none => none
        | _ => none) then return hit
    match source : core.source with
    | some (.join _ l (.rangeFunction (.call [n] [a]) ..) _) =>
      if scope : plainColumn (some l) a then need? c q n (.lateral body source scope)
      else none
    | _ => none
  | _ => none

def check? (src : String) (q : Advanced.Query) : Option (Refusal src q) := do
  let c ← catalogs? src
  if let some untyped := NominalContract.CastLookup.scan c.snapshot [] 1024 [] (.query q) then
    return ⟨c,.cast untyped.namespaceName untyped.name,fun _ _ _ covered ok =>
      untyped.rejects covered.1 ok.casts⟩
  -- A registered type can also be invoked with function syntax.
  guard (c.snapshot.enums.isEmpty && c.snapshot.otherTypes.isEmpty && c.snapshot.relations.isEmpty)
  if let some hit ← pure (special? c q) then return hit
  let call ← RequiredCallLookup.scan c.registry 1024 (.query q)
  return ⟨c,.call call.reason,fun _ _ _ covered ok => call.excludes _ _ covered.2 ok.calls⟩

def Refusal.issue (r : Refusal src q) : String × String :=
  match r.reason with
  | .cast .. => ("select.required_type","The target type of a required cast is absent")
  | .procedure .. => ("select.required_procedure","A required regproc or regprocedure input has no routine binding")
  | .special .. => ("select.required_function","The required function or aggregate name is absent")
  | .call (.routine _) => ("select.required_call","A required call has no routine, conversion or field binding")
  | .call (.relation ..) => ("select.required_relation","A required regclass input has no relation binding")

def Refusal.fields (r : Refusal src q) : List (String × Json) :=
  [("refutation",toJson "joint-lookup"),("typePath",toJson r.catalogs.snapshot.searchPath),
   ("routinePath",toJson r.catalogs.registry.searchPath)] ++ match r.reason with
  | .cast ns n => [("missingType",toJson (ns.toList ++ [n]))]
  | .procedure n | .special n | .call (.routine n) => [("missingRoutine",toJson n)]
  | .call (.relation sig n ns) => [("missingRelation",toJson (ns.toList ++ [n])),
      ("procedureOid",toJson sig.proc.oid),("procedureName",toJson sig.proc.name),
      ("argumentOids",toJson sig.proc.inputs)]

def Refusal.conditions (r : Refusal src q) := [
  "The supplied registry and type catalog are complete in the effective search path. Stock pg_catalog precedes public. Each closed type namespace includes any table row and generated types.",
  "These requirements concern analysis. Another input error may occur first."] ++
  match r.reason with
  | .cast .. => []
  | other => ["Stock expression and operator rules apply. No additional conversions, procedures or hooks participate."] ++
    match other with
    | .call (.relation sig ..) =>
      [s!"The only candidate is {sig.proc.name} (OID {sig.proc.oid}) with regclass input. Only stock relation names are present in the searched namespaces, including indexes, sequences and temporary objects."]
    | _ => []

structure Conflict (src : String) (q : Advanced.Query) where
  compact : IndexContract.Lookup.compact src = true
  empty : Advanced.decodeCatalogJson src = .ok []
  left : Name
  right : Name
  pair : Paired q left right
  excludes : ¬ Consistent q

def conflict? (src : String) (q : Advanced.Query) : Option (Conflict src q) := do
  if recFlag : q.recursive then
    if compact : IndexContract.Lookup.compact src then
      match empty : Advanced.decodeCatalogJson src with
      | .ok [] =>
        q.ctes.attach.findSome? fun d => do
          guard (RoutineContract.exactIdentifier d.val.name)
          match shape : d.val.query with
          | ⟨.set .union true l r,[],false,[],none,none,[],false⟩ =>
            match ha : seed l, hb : step d.val.name r with
            | some a,some b =>
              guard (nameOK a && nameOK b)
              if diff : a ≠ b then
                let edge := Paired.intro recFlag d.property shape ha hb
                return ⟨compact,empty,a,b,edge,mismatch edge diff⟩
              none
            | _,_ => none
          | _ => none
      | _ => none
    else none
  else none

structure RecursiveMutation (src : String) (t : MutationTree) where
  compact : IndexContract.Lookup.compact src = true
  empty : Advanced.decodeCatalogJson src = .ok []
  name : Name
  excludes : ¬ RecursiveForm t

private def firstRead? (name : Name) : (t : MutationTree) → Option (PLift (SelfRead name t))
  | .common false ((_,.selectQuery ⟨.select s,[],false,_,_,_,_,_⟩ none)::_) _ => do
    match edge : s.source with
    | some (.table n _ _ none) =>
      if same : n = name then return ⟨.nested (.table (same ▸ edge))⟩
      none
    | _ => none
  | _ => none

def mutation? (src : String) : (t : MutationTree) → Option (RecursiveMutation src t)
  | .common true ds (.selectQuery _ none) => do
    if compact : IndexContract.Lookup.compact src then
      match empty : Advanced.decodeCatalogJson src with
      | .ok [] =>
        ds.attach.findSome? fun ⟨(d,child),mem⟩ => do
          guard (RoutineContract.exactIdentifier d.name)
          if write : writes child then
            let edge ← firstRead? d.name child
            return ⟨compact,empty,d.name,recursiveWrite mem edge.down write⟩
          none
      | _ => none
    else none
  | _ => none

end SQLean.SelectContract.RequirementLookup
