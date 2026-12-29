import SQLean.SelectContract.StockCallLookup

/-! Text search projections with explicit dictionary and configuration inventories.
The arguments of ts_headline are transformed inside out. Its outer configuration
is an independent requirement, even if the inner call resolves. -/
namespace SQLean.SelectContract.SearchProjection
open Advanced StockCalls
open Lean (Json toJson)

structure Key where
  dictionary : Bool
  raw : String
  deriving DecidableEq, Repr

def Key.Bound (s : TextSearchContract.State) (key : Key) : Prop :=
  SearchBound s (SearchObject.stockNames key.dictionary) key.dictionary key.raw

def Key.present (s : TextSearchContract.State) (key : Key) : Bool :=
  (SearchObject.stockNames key.dictionary).contains key.raw.toLower ||
    (suppliedNames s key.dictionary).contains key.raw.toLower

theorem Key.present_iff (s : TextSearchContract.State) (key : Key) :
    key.present s = true ↔ key.Bound s := by
  simp only [present, Bool.or_eq_true, List.contains_iff_mem]
  constructor
  · rintro (stock | supplied)
    · exact .standard stock
    · exact .supplied supplied
  · intro h
    cases h with
    | standard stock => exact .inl stock
    | supplied supplied => exact .inr supplied

private def unknowns : List ScalarInput := [.unknown false,.unknown false]
private def headlineInputs : List ScalarInput :=
  [.unknown false,.unknown false,.known ⟨.catalogAtom .tsquery,false⟩]

private def projection (path : List Name) (args : List Advanced.Expr) (label : Option Name) : Advanced.Query :=
  ⟨.select ⟨[.expression (.call path args) label],none,none,[],none,false,[]⟩,
    [],false,[],none,none,[],false⟩

/-- Only the object names are converted during analysis. Ordinary text (including
a query string with operators) does not need to be a well-formed tsquery. -/
inductive Prepared : Advanced.Query → List Key → OutputColumn → Prop where
  | direct (stock : builtinName path = some name)
      (labelOK : label.all TableNamespace.idOK = true)
      (simple : SearchObject.simpleName raw = true)
      (overload : scalarCallOverload name unknowns =
        some ⟨[SearchObject.inputType dictionary,.text],ty.base⟩)
      (result : callSignature path unknowns = some ty) :
      Prepared (projection path [.literal (.text raw),.literal (.text arg)] label)
        [⟨dictionary,raw⟩] ⟨label.getD name,ty,ty.base.defaultCollation⟩
  | headline (outer : builtinName path = some "ts_headline")
      (inner : builtinName child = some name)
      (labelOK : label.all TableNamespace.idOK = true)
      (configOK : SearchObject.simpleName config = true)
      (rawOK : SearchObject.simpleName raw = true)
      (childBinding : scalarCallOverload name unknowns =
        some ⟨[SearchObject.inputType false,.text],.catalogAtom .tsquery⟩)
      (childResult : callSignature child unknowns = some ⟨.catalogAtom .tsquery,false⟩)
      (binding : scalarCallOverload "ts_headline" headlineInputs =
        some ⟨[SearchObject.inputType false,.text,.catalogAtom .tsquery],.text⟩)
      (result : callSignature path headlineInputs = some ⟨.text,false⟩) :
      Prepared (projection path [.literal (.text config),.literal (.text doc),
        .call child [.literal (.text raw),.literal (.text arg)]] label)
        [⟨false,raw⟩,⟨false,config⟩] ⟨label.getD "ts_headline",⟨.text,false⟩,ScalarType.text.defaultCollation⟩

/-- Determinacy is independent of any specific registry. -/
theorem Prepared.unique (one : Prepared q keys col) (two : Prepared q other out) :
    keys = other ∧ col = out := by
  cases one with
  | direct stock _ _ overload result =>
    cases two with
    | direct stock' _ _ overload' result' =>
      have same := Option.some.inj (stock.symm.trans stock')
      have sameTy := Option.some.inj (result.symm.trans result')
      subst_vars
      have eq := (overload.symm.trans overload')
      simp only [Option.some.injEq, FunctionOverload.mk.injEq, List.cons.injEq] at eq
      have input := eq.1.1
      have inj : Function.Injective SearchObject.inputType := by
        intro a b eq
        cases a <;> cases b <;> first | rfl | contradiction
      have dict := inj input
      subst_vars
      exact ⟨rfl,rfl⟩
  | headline => cases two; exact ⟨rfl,rfl⟩

def Analyzed (s : TextSearchContract.State) (q : Advanced.Query) (col : OutputColumn) : Prop :=
  ∃ keys, Prepared q keys col ∧ ∀ k ∈ keys, k.Bound s

theorem Prepared.analysis_iff (p : Prepared q keys col) :
    Analyzed s q out ↔ keys.all (Key.present s) = true ∧ col = out := by
  simp only [List.all_eq_true,Key.present_iff]
  constructor
  · rintro ⟨ks,w,bound⟩
    obtain ⟨rfl,rfl⟩ := p.unique w
    exact ⟨bound,rfl⟩
  · rintro ⟨bound,rfl⟩
    exact ⟨_,p,bound⟩

structure Plan (q : Advanced.Query) where
  keys : List Key
  column : OutputColumn
  prepared : Prepared q keys column

private def Plan.ofShape (shape : q = source) (p : Prepared source ks output) : Plan q :=
  ⟨ks,output,shape.symm ▸ p⟩

def plan? (q : Advanced.Query) : Option (Plan q) := do
  match shape : q with
  | ⟨.select ⟨[.expression (.call path [.literal (.text raw),.literal (.text arg)]) label],
      none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    if h : label.all TableNamespace.idOK && SearchObject.simpleName raw then
      match stock : builtinName path, result : callSignature path unknowns with
      | some n,some ty =>
        let dict := n == "ts_lexize"
        if b : scalarCallOverload n unknowns = some ⟨[SearchObject.inputType dict,.text],ty.base⟩ then
          have ⟨a,c⟩ := Bool.and_eq_true _ _ |>.mp h
          return Plan.ofShape shape (Prepared.direct (arg := arg) stock a c b result)
        none
      | _,_ => none
    none
  | ⟨.select ⟨[.expression (.call path [.literal (.text cfg),.literal (.text doc),
      .call child [.literal (.text raw),.literal (.text arg)]]) label],
      none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    match inner : builtinName child with
    | some n =>
      if h : builtinName path = some "ts_headline" ∧ label.all TableNamespace.idOK = true ∧
          SearchObject.simpleName cfg = true ∧ SearchObject.simpleName raw = true ∧
          scalarCallOverload n unknowns = some ⟨[SearchObject.inputType false,.text],.catalogAtom .tsquery⟩ ∧
          callSignature child unknowns = some ⟨.catalogAtom .tsquery,false⟩ ∧
          scalarCallOverload "ts_headline" headlineInputs =
            some ⟨[SearchObject.inputType false,.text,.catalogAtom .tsquery],.text⟩ ∧
          callSignature path headlineInputs = some ⟨.text,false⟩ then
        have ⟨a,b,c,d,e,f,g,i⟩ := h
        return Plan.ofShape shape (Prepared.headline (doc := doc) (arg := arg) a inner b c d e f g i)
      none
    | none => none
  | _ => none

def Key.json (key : Key) : Json :=
  Json.mkObj [("kind",toJson (if key.dictionary then "dictionary" else "configuration")),
    ("name",toJson key.raw.toLower)]

def conditions := [
  "The effective path is pg_catalog followed by the supplied user search path. The inventory contains all visible non-system text search objects.",
  "Stock PostgreSQL 16.15 functions, input conversions and default collation in UTF8. No competing overloads, shadowed input types or hooks.",
  "Only statement analysis is certified. Parsing the document, executing dictionaries, privileges and full text query evaluation are external."]

def profileName := "sqlean-pg16-search-projection-v0.1"

/-- Keep even a well-typed projection open until the inventory is available.
Unrelated fields may specify a competing routine or typing environment. -/
private def supported (source : String) : Bool := Id.run do
  let .ok obj := Json.parse source >>= Json.getObj? | return false
  return obj.contains "tables" && obj.toList.all fun (k,v) =>
    k == "tables" || k == "textSearchState" || (k == "rawModeVariables" && v == Json.arr #[])

structure Inventory (source : String) where
  state : TextSearchContract.State
  decoded : TextSearchContract.decode source = .ok (some state)
  legal : TextSearchContract.legal state = true
  stock : state.namespaces.contains "pg_catalog" = false
  names : state.namespaces.all RoutineContract.exactIdentifier = true
  entries : (state.dictionaries.map (·.id) ++ state.configurations.map (·.id)).all
    (fun p => RoutineContract.exactIdentifier p.2) = true

inductive Decision (source : String) (plan : Plan q) where
  | unresolved (pending : TextSearchContract.decode source = .ok none)
  | ready (catalog : Inventory source) (proof : Analyzed catalog.state q plan.column)
  | absent (catalog : Inventory source) (missing : Key) (used : missing ∈ plan.keys)
      (excluded : ¬ missing.Bound catalog.state)
      (refuted : ∀ col, ¬ Analyzed catalog.state q col)

structure Certificate (source : String) (q : Advanced.Query) where
  plan : Plan q
  isolated : supported source = true
  empty : Advanced.decodeCatalogJson source = .ok []
  decision : Decision source plan

private theorem excludes (p : Plan q) (used : k ∈ p.keys) (missing : ¬ k.Bound s) :
    ∀ col, ¬ Analyzed s q col := by
  intro col ok
  have all := (p.prepared.analysis_iff.mp ok).1
  exact missing ((k.present_iff s).mp (List.all_eq_true.mp all k used))

private def decideIn (p : Plan q) (cat : Inventory source) : Decision source p :=
  if h : p.keys.all (Key.present cat.state) = true then
    .ready cat (p.prepared.analysis_iff.mpr ⟨h,rfl⟩)
  else
    match found : p.keys.find? (fun k => !k.present cat.state) with
    | some k =>
      have used := List.mem_of_find?_eq_some found
      have absent : ¬ k.Bound cat.state := by
        rw [← k.present_iff]
        have bad : (!k.present cat.state) = true := List.find?_some (p := fun (k : Key) => !k.present cat.state) found
        simpa using bad
      .absent cat k used absent (excludes p used absent)
    | none => by
      exfalso
      apply h
      simp [List.find?_eq_none] at found
      exact List.all_eq_true.mpr found

def check? (source : String) (q : Advanced.Query) : Option (Certificate source q) := do
  let p ← plan? q
  if isolated : supported source then
    match empty : Advanced.decodeCatalogJson source with
    | .ok [] =>
      match decoded : TextSearchContract.decode source with
      | .ok none => return ⟨p,isolated,empty,.unresolved decoded⟩
      | .ok (some s) =>
        if h : TextSearchContract.legal s = true ∧ s.namespaces.contains "pg_catalog" = false ∧
            s.namespaces.all RoutineContract.exactIdentifier = true ∧
            (s.dictionaries.map (·.id) ++ s.configurations.map (·.id)).all
              (fun id => RoutineContract.exactIdentifier id.2) = true then
          let cat : Inventory source := ⟨s,decoded,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
          return ⟨p,isolated,empty,decideIn p cat⟩
        none
      | _ => none
    | _ => none
  none

end SQLean.SelectContract.SearchProjection
