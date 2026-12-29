import SQLean.SelectContract.ScopedInputs
import SQLean.SelectContract.DependencyLookup
import SQLean.InitialCatalog.Functions

namespace SQLean.SelectContract.ScopedLookup
open Advanced Dependencies NominalContract ScopedInputs
open Lean (Json toJson)

/-- A single unknown argument in scalar notation can also be a type
conversion. Only extend the stock profile to explicitly qualified calls,
range functions with named OUT columns, or a call with an independently
typed second operand. This guard does not rule out a competing overload. -/
def anchor (path : List Name) (tail : List Advanced.Expr) (rangeSite : Bool)
    (sig : InitialCatalog.FunctionInventory.Signature) : Bool :=
  path.length == 2 || (rangeSite && sig.returnsSet && !sig.outputs.isEmpty) ||
    match tail with
    | .literal (.int _) :: _ | .literal (.bool _) :: _
    | .unary .neg (.literal (.int _)) :: _ | .unary .pos (.literal (.int _)) :: _ => true
    | _ => false

structure Selection where
  path : List Name
  tail : List Advanced.Expr
  rangeSite : Bool
  sig : InitialCatalog.FunctionInventory.Signature
  rest : List Nat
  identified : builtinName path = some sig.name
  unique : InitialCatalog.Functions.candidates sig.name (tail.length+1) = [sig]
  fixed : sig.variadicText = false
  first : sig.inputs = 2205 :: rest
  context : anchor path tail rangeSite sig = true

theorem Selection.onlyCandidate (chosen : Selection)
    (mem : p ∈ InitialCatalog.Functions.candidates chosen.sig.name (chosen.tail.length+1)) :
    p.oid = chosen.sig.oid ∧ p.inputs = 2205 :: chosen.rest := by
  rw [chosen.unique,List.mem_singleton] at mem
  exact mem.symm ▸ And.intro rfl chosen.first

inductive Reason where
  | relation
  | cast (ns : Option Name)
  | call (selection : Selection)

def Covers (tables : Catalog) (ns : Option Name) (v : Candidates) (ts : Catalog) (s : Snapshot) :
    Reason → Prop
  | .relation => CopyContract.TargetLookup.Covers tables ts ns
  | .cast k => DependencyLookup.CoversNames tables ns ts s (.regclass k)
  | .call chosen =>
    v chosen.path (chosen.tail.length + 1) = [(chosen.sig.oid,2205 :: chosen.rest)] ∧
    ∀ id ∈ s.relations, id.schema ∈ (ns.map List.singleton).getD s.searchPath →
      ClosedAlter.Represented tables InitialCatalog.relationNames id.name

structure Refutation (src : String) (scope : List Name) (root : Fragment) where
  name : Name
  schema : Option Name
  reason : Reason
  lookup : ClosedAlter.Lookup src name
  excludes : ∀ v ts s ps, Covers lookup.tables schema v ts s reason → ¬ Analyzed v ts s ps scope root

abbrev Result (src : String) (scope : List Name) (root : Fragment) :=
  Option (Refutation src scope root)

private def lift (edge : Step scope root ns child) (hit : Result src ns child) :
    Result src scope root := do
  let r ← hit
  return ⟨r.name,r.schema,r.reason,r.lookup,fun v ts s ps coverage h =>
    r.excludes v ts s ps coverage (ScopedInputs.descend edge h)⟩

private def via (edge : Requires root child) (hit : Result src scope child) :
    Result src scope root := lift (.ordinary edge) hit

private def resolve? (src raw : String) :
    Option ((n : Name) × (ns : Option Name) × { _l : ClosedAlter.Lookup src n // reference raw n ns }) := do
  let (ns,n) ← match raw.splitOn "." with
    | [n] => some (none,n)
    | [k,n] => some (some k,n)
    | _ => none
  if ref : reference raw n ns then return ⟨n,ns,⟨← ClosedAlter.lookup? src ns n,ref⟩⟩
  none

private def cast? (src : String) (scope : List Name) (raw : String) (t : Advanced.DataType) :
    Result src scope (.term (.cast (.literal (.text raw)) t)) := do
  let .named k _ := t.name | none
  if target : t = ⟨.named k "regclass",[]⟩ then
    guard (k.all (· == "pg_catalog"))
    let ⟨n,ns,⟨l,ref⟩⟩ ← resolve? src raw
    return ⟨n,ns,.cast k,l,by
      intro v ts s ps coverage h
      obtain ⟨stock,covered⟩ := coverage
      obtain ⟨key,visible,found⟩ := explicitCast ref (target ▸ stock) h
      exact l.absent.excludes (covered ⟨key,n⟩ found visible)⟩
  none

private def call? (src : String) (scope path : List Name) (raw : String)
    (tail : List Advanced.Expr) (rangeSite : Bool) :
    Result src scope (.term (.call path (.literal (.text raw) :: tail))) := do
  let some n := builtinName path | none
  match unique : InitialCatalog.Functions.candidates n (tail.length+1) with
  | [p] =>
    if ok : builtinName path = some p.name ∧ n = p.name ∧ p.variadicText = false ∧
        anchor path tail rangeSite p = true then
      match first : p.inputs with
      | 2205 :: rest =>
        let chosen : Selection := ⟨path,tail,rangeSite,p,rest,ok.1,by rw [← ok.2.1]; exact unique,
          ok.2.2.1,first,ok.2.2.2⟩
        let ⟨name,ns,⟨l,ref⟩⟩ ← resolve? src raw
        return ⟨name,ns,.call chosen,l,by
          intro v ts s ps coverage h
          obtain ⟨only,covered⟩ := coverage
          obtain ⟨key,visible,found⟩ := positional ref only h
          exact l.absent.excludes (covered ⟨key,name⟩ found visible)⟩
      | _ => none
    else none
  | _ => none

/-- Preserve the CTE names while descending. A physical FROM source
must be free of all possible captures. regclassin uses the real catalog
even when the name coincides with a CTE. -/
def scan (src : String) : Nat → (scope : List Name) → (part : Fragment) → Result src scope part
  | k+1, scope, .query ⟨b,d::ds,_,o,l,p,locks,f⟩ =>
    let inner := names (d::ds) scope
    lift (.body (by simp)) (scan src k inner (.query ⟨b,[],false,o,l,p,locks,f⟩)) <|>
      (d::ds).attach.findSome? fun cte =>
        lift (.definition cte.property) (scan src k inner (.query cte.val.query))
  | k+1, scope, .query ⟨.select s,[],false,_,_,_,_,_⟩ => via .plain (scan src k scope (.select s))
  | k+1, scope, .query ⟨.namedWindows s _ _,[],false,_,_,_,_,_⟩ =>
    via .windows (scan src k scope (.select s))
  | k+1, scope, .query ⟨.set _ _ l r,[],false,_,_,_,_,_⟩ =>
    via .setLeft (scan src k scope (.query l)) <|> via .setRight (scan src k scope (.query r))
  | k+1, scope, .query ⟨.values rows,[],false,_,_,_,_,_⟩ =>
    rows.attach.findSome? fun row => row.val.attach.findSome? fun e =>
      via (.value row.property e.property) (scan src k scope (.term e.val))
  | k+1, scope, .select s =>
    (match h : s.source with
      | some f => via (.fromItem h) (scan src k scope (.source f))
      | none => none) <|>
    (s.items.attach.findSome? fun
      | ⟨.expression e _,mem⟩ => via (.project mem) (scan src k scope (.term e))
      | _ => none) <|>
    (match h : s.whereClause with
      | some e => via (.predicate h) (scan src k scope (.term e))
      | none => none)
  | _+1, scope, .source (.table n _ _ ns) => do
    if free : ¬ Captured scope n ns then
      let l ← ClosedAlter.lookup? src ns n
      return ⟨n,ns,.relation,l,fun _ _ _ _ covered h =>
        CopyContract.TargetLookup.noBinding l covered (physical free h)⟩
    none
  | k+1, scope, .source (.decorated f d _) =>
    if same : transparent d then via (.decorate same) (scan src k scope (.source f)) else none
  | k+1, scope, .source (.join _ l r _) =>
    via .joinLeft (scan src k scope (.source l)) <|> via .joinRight (scan src k scope (.source r))
  | k+1, scope, .source (.derived q ..) => via .derived (scan src k scope (.query q))
  | k+1, scope, .source (.derivedAnonymous q ..) => via .anonymous (scan src k scope (.query q))
  | _+1, scope, .source (.rangeFunction (.call path (.literal (.text raw) :: tail)) ..) =>
    via .range (call? src scope path raw tail true)
  | k+1, scope, .source (.rangeFunction e ..) => via .range (scan src k scope (.term e))
  | _+1, scope, .term (.call path (.literal (.text raw) :: tail)) =>
    call? src scope path raw tail false
  | k+1, scope, .term (.call _ es) =>
    es.attach.findSome? fun e => via (.positional e.property) (scan src k scope (.term e.val))
  | _+1, scope, .term (.cast (.literal (.text raw)) t) => cast? src scope raw t
  | k+1, scope, .term (.cast e _) => via .cast (scan src k scope (.term e))
  | k+1, scope, .term (.binary _ l r) =>
    via .left (scan src k scope (.term l)) <|> via .right (scan src k scope (.term r))
  | k+1, scope, .term (.inQuery _ q) => via .sublist (scan src k scope (.query q))
  | k+1, scope, .term (.quantifiedQuery _ _ _ q) => via .quantified (scan src k scope (.query q))
  | k+1, scope, .term (.scalarQuery q) => via .scalar (scan src k scope (.query q))
  | k+1, scope, .term (.exists q) => via .existsSub (scan src k scope (.query q))
  | k+1, scope, .term (.arrayQuery q) => via .arraySub (scan src k scope (.query q))
  | _, _, _ => none

def profileName := "sqlean-pg16-select-inputs-v0.1"

def Refutation.code (r : Refutation src scope part) := match r.reason with
  | .relation => "select.missing_with_relation"
  | .cast _ => "select.missing_with_regclass"
  | .call _ => "select.missing_call_relation"

def Refutation.conditions (r : Refutation src scope part) := [
  "The supplied tables, named key indexes and stock names cover every possible relation on the effective path or in the requested schema, including temporary relations, views, partitions, sequences and foreign tables.",
  "Standalone PostgreSQL 16.15 analysis with stable lookup, no hooks or ephemeral named relations. Another check can determine the first SQLSTATE."] ++
  match r.reason with
  | .relation => []
  | .cast _ => ["The written regclass type resolves to pg_catalog.regclass with its stock input function."]
  | .call c => [s!"At the reported name and arity the sole visible candidate is stock pg_catalog.{c.sig.name} (OID {c.sig.oid}). No competing overload, type conversion or notation participates. Its first parameter uses the stock regclass input function."]

def Refutation.json (r : Refutation src scope part) : Json :=
  let fields := match r.reason with
    | .call c => [("routinePath",toJson c.path),("arity",toJson (c.tail.length+1)),
        ("procedureOid",toJson c.sig.oid),("argumentOids",toJson c.sig.inputs),
        ("rangeFunction",toJson c.rangeSite),("returnsSet",toJson c.sig.returnsSet)]
    | _ => []
  Json.mkObj ([("kind",toJson "select-required-inputs"),("stage",toJson "catalog-check"),
    ("status",toJson "invalid"),("resolution",toJson "closed-relations"),
    ("missingRelation",toJson (r.schema.toList ++ [r.name])),
    ("obstruction",toJson r.code),("obligations",Json.arr #[]),("conditions",toJson r.conditions)] ++ fields)

structure WriteRefusal (src : String) (cmd : WithStatement) where
  binding : WithBinding
  member : binding ∈ cmd.bindings
  miss : CopyContract.TargetLookup.Missing src (Bodies cmd)
  target : ScopedInputs.target binding.body = some (miss.name,miss.schema)

theorem WriteRefusal.noStatement (r : WriteRefusal src cmd)
    (covered : CopyContract.TargetLookup.Covers r.miss.lookup.tables ts r.miss.schema) :
    ¬ WithContract.ValidIn p ts ps snap cmd out uses := by
  intro accepted
  exact CopyContract.TargetLookup.noBinding r.miss.lookup covered (r.miss.requires ts (bodies accepted))

def write? (src : String) (cmd : WithStatement) : Option (WriteRefusal src cmd) := do
  let .query _ := cmd.body | none
  cmd.bindings.attach.findSome? fun b => do
    match hit : ScopedInputs.target b.val.body with
    | none => none
    | some (n,ns) =>
      let l ← ClosedAlter.lookup? src ns n
      return ⟨b.val,b.property,⟨n,ns,l,fun _ h => writes b.property hit h⟩,hit⟩

def writeConditions := [
  "The supplied tables, named key indexes and stock names cover all writable relations in the requested schema or on the effective search path, including temporary objects, views and foreign tables.",
  "Standalone PostgreSQL 16.15 analysis without hooks or intervening DDL. A writable CTE requires a real target irrespective of recursive ordering or RETURNING. A different error may occur first."]

def writeCode := "select.missing_with_target"

def WriteRefusal.json (r : WriteRefusal src cmd) : Json :=
  Json.mkObj [("kind",toJson "select-required-inputs"),("stage",toJson "catalog-check"),
    ("status",toJson "invalid"),("resolution",toJson "closed-relations"),
    ("binding",toJson r.binding.name),
    ("missingRelation",toJson (r.miss.schema.toList ++ [r.miss.name])),
    ("obstruction",toJson writeCode),("obligations",Json.arr #[]),("conditions",toJson writeConditions)]

end SQLean.SelectContract.ScopedLookup
