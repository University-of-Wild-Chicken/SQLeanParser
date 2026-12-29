import SQLean.SelectContract.RequiredCalls
import SQLean.SelectContract.StockCallLookup
import SQLean.InitialCatalog.Functions
import SQLean.InitialCatalog.Relations

namespace SQLean.SelectContract.RequiredCallLookup
open Advanced RequiredCalls Dependencies
open Lean (Json toJson)

def profileName := "sqlean-pg16-required-calls-v0.1"

structure Registry (schema : String) where
  inventory : CallContract.Registry
  tables : Advanced.decodeCatalogJson schema = .ok []
  supplied : CallContract.decodeRegistry schema = .ok (some inventory)
  valid : inventory.wellFormed = true

private def registry? (schema : String) : Option (Registry schema) := do
  let obj ← (Json.parse schema >>= Json.getObj?).toOption
  guard ((obj.get? "routineRegistry").isSome && obj.toList.all (fun (k,v) =>
    ["tables","routineRegistry"].contains k || (k == "rawModeVariables" && v == Json.arr #[])))
  match tables : Advanced.decodeCatalogJson schema, supplied : CallContract.decodeRegistry schema with
  | .ok [],.ok (some r) =>
    guard (r.concrete && r.searchPath == ["public"] &&
      r.definitions.all (fun d => d.schema == some "public" && RoutineContract.exactIdentifier d.name))
    if valid : r.wellFormed then return ⟨r,tables,supplied,valid⟩
    none
  | _,_ => none

structure Signature (reg : CallContract.Registry) where
  path : List Name
  proc : InitialCatalog.FunctionInventory.Signature
  stock : builtinName path = some proc.name
  unique : InitialCatalog.Functions.candidates proc.name 1 = [proc]
  fixed : proc.variadicText = false
  inputs : proc.inputs = [2205]
  unshadowed : proc.name ∉ reg.definitions.map (·.name)
  noConversion : proc.name ∉ InitialCatalog.catalogNames

inductive Reason (reg : CallContract.Registry) where
  | routine (n : Name)
  | relation (sig : Signature reg) (n : Name) (ns : Option Name)

def Covers (v : ScopedInputs.Candidates) (s : NominalContract.Snapshot) : Reason reg → Prop
  | .routine _ => True
  | .relation sig _ ns =>
    v sig.path 1 = [(sig.proc.oid,[2205])] ∧
    ∀ id ∈ s.relations, id.schema ∈ (ns.map List.singleton).getD s.searchPath →
      id.name ∈ InitialCatalog.relationNames

structure Miss (reg : CallContract.Registry) (root : Fragment) where
  reason : Reason reg
  excludes : ∀ v s, Covers v s reason →
    ¬ Analyzed (StockCallLookup.routines reg) InitialCatalog.catalogNames v s root

abbrev Result (reg : CallContract.Registry) (root : Fragment) := Option (Miss reg root)

private def lift (step : Child root child) (hit : Result reg child) : Result reg root := do
  let m ← hit
  return ⟨m.reason,fun v s covered ok => m.excludes v s covered (descend step ok)⟩

private def via (step : Requires root child) (hit : Result reg child) : Result reg root :=
  lift (.mandatory step) hit

private def nonComposite? (reg : CallContract.Registry) (args : List Advanced.Expr) :
    Option (PLift (NoAttribute args)) := do
  if plain : args.length ≠ 1 ∨ args.all scalar = true then return ⟨.direct plain⟩
  guard reg.definitions.isEmpty
  match shape : args with
  | [e] =>
    let typed ← (checkExpr 256 [] .empty e).toOption
    match known : typed.type with
    | some t =>
      if valid : typed.uses = [] ∧ nonRecord t.base = true then
        return ⟨shape.symm ▸ NoAttribute.typed (e := e) (known ▸ valid.1 ▸ typed.valid) valid.2⟩
      none
    | none => none
  | _ => none

private def missing? (reg : CallContract.Registry) (e : Advanced.Expr) : Result reg (.term e) := do
  match hit : StockCalls.written e with
  | none => none
  | some (n,args) =>
    guard (RoutineContract.exactIdentifier n)
    if impossible : n ∉ StockCallLookup.routines reg ∧ n ∉ InitialCatalog.catalogNames then
      let plain ← nonComposite? reg args
      return ⟨.routine n,fun _ _ _ h => absent impossible.1 impossible.2 plain.down (required hit h)⟩
    none

private def relation? (reg : CallContract.Registry) (path : List Name) (raw : String) :
    Result reg (.term (.call path [.literal (.text raw)])) := do
  let n ← builtinName path
  match candidates : InitialCatalog.Functions.candidates n 1 with
  | [p] =>
    if selected : builtinName path = some p.name ∧ n = p.name ∧ p.variadicText = false ∧
        p.inputs = [2205] ∧ p.name ∉ reg.definitions.map (·.name) ∧ p.name ∉ InitialCatalog.catalogNames then
      let sig : Signature reg := ⟨path,p,selected.1,by rw [← selected.2.1]; exact candidates,
        selected.2.2.1,selected.2.2.2.1,selected.2.2.2.2.1,selected.2.2.2.2.2⟩
      let (ns,id) ← match raw.splitOn "." with
        | [id] => some (none,id)
        | [k,id] => some (some k,id)
        | _ => none
      guard (!id.startsWith "pg_" && ns.all (fun k => !k.startsWith "pg_" && k != "information_schema"))
      if miss : reference raw id ns ∧ id ∉ InitialCatalog.relationNames then
        return ⟨.relation sig id ns,by
          intro v s covered h
          obtain ⟨only,complete⟩ := covered
          obtain ⟨k,visible,found⟩ := stock miss.1 only h
          exact miss.2 (complete ⟨k,id⟩ found visible)⟩
    none
  | _ => none

def scan (reg : CallContract.Registry) : Nat → (root : Fragment) → Result reg root
  | k+1,.query ⟨b,d::ds,_,o,l,p,locks,f⟩ =>
    lift (.main (by simp)) (scan reg k (.query ⟨b,[],false,o,l,p,locks,f⟩)) <|>
      (d::ds).attach.findSome? fun c => lift (.cte c.property) (scan reg k (.query c.val.query))
  | k+1,.query ⟨.select s,[],false,_,_,_,_,_⟩ => via .plain (scan reg k (.select s))
  | k+1,.query ⟨.namedWindows s _ _,[],false,_,_,_,_,_⟩ => via .windows (scan reg k (.select s))
  | k+1,.query ⟨.set _ _ l r,[],false,_,_,_,_,_⟩ =>
    via .setLeft (scan reg k (.query l)) <|> via .setRight (scan reg k (.query r))
  | k+1,.query ⟨.values rows,[],false,_,_,_,_,_⟩ =>
    rows.attach.findSome? fun row => row.val.attach.findSome? fun e =>
      via (.value row.property e.property) (scan reg k (.term e.val))
  | k+1,.select s =>
    (match h : s.source with
      | some f => via (.fromItem h) (scan reg k (.source f))
      | none => none) <|>
    (s.items.attach.findSome? fun
      | ⟨.expression e _,mem⟩ => via (.project mem) (scan reg k (.term e))
      | _ => none) <|>
    (match h : s.whereClause with
      | some e => via (.predicate h) (scan reg k (.term e))
      | none => none)
  | k+1,.source (.join _ l r _) =>
    via .joinLeft (scan reg k (.source l)) <|> via .joinRight (scan reg k (.source r))
  | k+1,.source (.derived q ..) => via .derived (scan reg k (.query q))
  | k+1,.source (.derivedAnonymous q ..) => via .anonymous (scan reg k (.query q))
  | k+1,.source (.rangeFunction e ..) => via .range (scan reg k (.term e))
  | k+1,.source (.functionTable spec es) =>
    if spec.outerDescriptor.isEmpty && spec.descriptors.all List.isEmpty then
      es.attach.findSome? fun e => via (.rowsFrom e.property) (scan reg k (.term e.val))
    else
      match es with
      | e::_ => via (.rowsFrom (by simp)) (scan reg k (.term e))
      | _ => none
  | _+1,.term (.call path [.literal (.text raw)]) =>
    missing? reg (.call path [.literal (.text raw)]) <|> relation? reg path raw
  | k+1,.term (.call path es) =>
    missing? reg (.call path es) <|>
      es.attach.findSome? fun e => via (.positional e.property) (scan reg k (.term e.val))
  | k+1,.term (.namedCall path es) =>
    missing? reg (.namedCall path es) <|>
      es.attach.findSome? fun e => via (.named e.property) (scan reg k (.term e.val.expression))
  | k+1,.term (.cast e _) => via .cast (scan reg k (.term e))
  | k+1,.term (.unary _ e) => via .unary (scan reg k (.term e))
  | k+1,.term (.isNull e _) => via .nullTest (scan reg k (.term e))
  | k+1,.term (.aggregate _ e _) => via .aggregate (scan reg k (.term e))
  | k+1,.term (.binary _ l r) =>
    via .left (scan reg k (.term l)) <|> via .right (scan reg k (.term r))
  | k+1,.term (.array es) =>
    es.attach.findSome? fun e => via (.array e.property) (scan reg k (.term e.val))
  | k+1,.term (.row es) =>
    es.attach.findSome? fun e => via (.row e.property) (scan reg k (.term e.val))
  | k+1,.term (.inQuery _ q) => via .sublist (scan reg k (.query q))
  | k+1,.term (.quantifiedQuery _ _ _ q) => via .quantified (scan reg k (.query q))
  | k+1,.term (.scalarQuery q) => via .scalar (scan reg k (.query q))
  | k+1,.term (.exists q) => via .existsSub (scan reg k (.query q))
  | k+1,.term (.arrayQuery q) => via .arraySub (scan reg k (.query q))
  | k+1,.term e =>
    (operands e).attach.findSome? fun c => lift (.argument c.property) (scan reg k (.term c.val))
  | _,_ => none

structure Refusal (schema : String) (q : Advanced.Query) where
  source : Registry schema
  miss : Miss source.inventory (.query q)

def check? (schema : String) (q : Advanced.Query) : Option (Refusal schema q) := do
  let source ← registry? schema
  return ⟨source,← scan source.inventory 1024 (.query q)⟩

def Refusal.diagnostic (r : Refusal schema q) : String × String :=
  match r.miss.reason with
  | .routine _ => ("select.unbound_call","A required call has no routine, conversion or attribute binding")
  | .relation .. => ("select.missing_routine_input","A required stock regclass input names an absent relation")

def Refusal.conditions (r : Refusal schema q) := [
  "The supplied routineRegistry lists every public routine. The unmodified pg_catalog precedes public. Stock expression and operator rules apply. No additional type, conversion or hook participates.",
  "This is a necessary input to analysis. PostgreSQL may report an earlier error."] ++
  match r.miss.reason with
  | .routine _ => []
  | .relation sig .. => [s!"The only candidate is the stock function {sig.proc.name} (OID {sig.proc.oid}) with regclass input. Only stock relation names can supply the reference, including temporary objects, indexes and sequences."]

def Refusal.fields (r : Refusal schema q) : List (String × Json) :=
  [("refutation",toJson "required-call")] ++
  match r.miss.reason with
  | .routine n => [("missingRoutine",toJson n)]
  | .relation sig n ns =>
    [("missingRelation",toJson (ns.toList ++ [n])),("procedureOid",toJson sig.proc.oid),
     ("routinePath",toJson sig.path),("argumentOids",toJson sig.proc.inputs)]

end SQLean.SelectContract.RequiredCallLookup

namespace SQLean.SelectContract.RequiredCallLookup
open Advanced RequiredCalls
open Lean (Json toJson)

private def reads? (n : Name) : (q : Advanced.Query) → Option (PLift (Reads n q))
  | ⟨.select s,[],false,_,_,_,_,_⟩ => do
    match edge : s.source with
    | some (.table t _ _ none) =>
      if equal : t = n then return ⟨.table (equal ▸ edge)⟩
      none
    | _ => none
  | ⟨.set _ _ l r,[],false,_,_,_,_,_⟩ =>
    (reads? n l).map (fun h => ⟨.left h.down⟩) <|> (reads? n r).map (fun h => ⟨.right h.down⟩)
  | _ => none

private def count? (n : Name) : (q : Advanced.Query) → Option (PLift (RecursiveCount n q))
  | ⟨.set .union _ _ ⟨.select s,[],false,_,_,_,_,_⟩,[],false,_,_,_,_,_⟩ => do
    match edge : s.source with
    | some (.table t _ _ none) =>
      if equal : t = n then
        s.items.attach.findSome? fun
          | ⟨.expression .countAll _,mem⟩ => some ⟨.step (equal ▸ edge) mem⟩
          | _ => none
      else none
    | _ => none
  | _ => none

private def independent? : (q : Advanced.Query) → Option (PLift (Independent q))
  | ⟨.values rows,[],false,[],none,none,[],false⟩ =>
    if ok : rows.all (fun row => row.all StockCalls.atom) then some ⟨.values ok⟩ else none
  | _ => none

inductive Outcome (q : Advanced.Query) where
  | cycle (first second : Name) (excludes : ¬ Schedulable q)
  | count (name : Name) (excludes : ¬ Schedulable q)
  | forward (first second : Name) (cols : List OutputColumn) (checked : Ordered q cols)

private def failed? (q : Advanced.Query) (recFlag : q.recursive = true) : Option (Outcome q) :=
  q.ctes.attach.findSome? fun a => do
    guard (RoutineContract.exactIdentifier a.val.name)
    if let some h := count? a.val.name a.val.query then
      return .count a.val.name (recursiveCount recFlag a.property h.down)
    q.ctes.attach.findSome? fun b => do
      guard (RoutineContract.exactIdentifier b.val.name)
      if distinct : a.val.name ≠ b.val.name then
        let ab ← reads? b.val.name a.val.query
        let ba ← reads? a.val.name b.val.query
        return .cycle a.val.name b.val.name (cycle recFlag a.property b.property distinct ab.down ba.down)
      none

private def forward? : (q : Advanced.Query) → Option (Outcome q)
  | ⟨body,[a,b],true,o,l,p,k,f⟩ => do
    guard (RoutineContract.exactIdentifier a.name && RoutineContract.exactIdentifier b.name)
    if distinct : a.name ≠ b.name then
      let closed ← independent? b.query
      let edge ← reads? b.name a.query
      let checked ← (checkQuery .basicV37 [] [] ⟨body,[b,a],true,o,l,p,k,f⟩ 1024).toOption
      return .forward b.name a.name checked.output (.forward distinct edge.down closed.down checked.valid)
    none
  | _ => none

structure Recursive (schema : String) (q : Advanced.Query) where
  compact : IndexContract.Lookup.compact schema = true
  tables : Advanced.decodeCatalogJson schema = .ok []
  result : Outcome q

def recursive? (schema : String) (q : Advanced.Query) : Option (Recursive schema q) := do
  if recFlag : q.recursive then
    if compact : IndexContract.Lookup.compact schema then
      match tables : Advanced.decodeCatalogJson schema with
      | .ok [] => return ⟨compact,tables,← failed? q recFlag <|> forward? q⟩
      | _ => none
  none

def forwardConditions := [
  "The second definition is a closed VALUES provider. The first has a direct dependency on it. Stock PostgreSQL 16.15 expression, input and collation rules apply throughout the reordered analysis."]

end SQLean.SelectContract.RequiredCallLookup
