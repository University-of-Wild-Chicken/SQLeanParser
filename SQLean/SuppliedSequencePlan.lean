import SQLean.SuppliedRelationInputs
import SQLean.SuppliedView
import SQLean.SequenceContract.Json
import SQLean.SelectContract.Descriptor.Checker
import SQLean.ExplainContract.Spec

/-! Early binding of one nextval(regclass) against an installed backend
temporary sequence. The descriptor witness preserves the volatile call's
position. It is never executed and does not advance the sequence. -/
namespace SQLean.SuppliedSequencePlan
open Advanced SelectContract
open Lean (Json toJson)

def profileName := "sqlean-pg16-supplied-temporary-sequence-v0.1"

def conditions := SuppliedAbsentCall.conditions ++ [
  "The supplied temporary namespace belongs to this backend and precedes pg_catalog and public for relations. Only the listed temporary sequences and ordinary public tables are visible under the inspected names.",
  "PostgreSQL 16.15 performs the stock regclass conversion during analysis. Assume unchanged bindings, ordinary privileges and no hooks or row policies.",
  "Only the static descriptor is certified. Executing SELECT may advance the sequence or fail. No available value, call count, result row or successor counter is inferred. EXPLAIN excludes ANALYZE."]

private def physical (ns : Name) : Bool := Id.run do
  let some n := (ns.drop 8).toString.toNat? | return false
  -- PostgreSQL 16, src/include/postmaster/postmaster.h, MAX_BACKENDS.
  return 0 < n && n ≤ 0x3FFFF && ns == "pg_temp_" ++ toString n && NominalContract.nameOK ns

/-- These entries describe standalone sequences already present in the
session. Duplicates, ownership links, identity counters and potential
shadowing of a table or named key index fall outside this profile. -/
def installed (tables : Catalog) (s : SequenceContract.Inventory) (ns : Name) : Bool :=
  let names := s.entries.map (·.id.name)
  physical ns && s.tempNamespace == some ns && s.tempPrivilege &&
    s.usageSchemas.contains ns && s.usageSchemas.contains "public" &&
    s.usageSchemas.Nodup && s.createSchemas.Nodup && s.defaultAclSchemas.Nodup &&
    NominalContract.nameOK s.actor && s.tables.isEmpty && s.closedTypeNames.isEmpty &&
    !names.isEmpty && names.Nodup && s.closedNames.Nodup &&
    s.closedNames.length == names.length && s.entries.all fun r =>
      r.id.schema == ns && r.persistence == .temporary && r.owner == s.actor &&
      !r.identity && r.ownedBy.isNone && r.params.legal && s.closedNames.contains r.id.name &&
      NominalContract.simpleIdentifier r.id.name && !r.id.name.startsWith "pg_" &&
      !["nextval","regclass","text"].contains r.id.name &&
      !InitialCatalog.relationNames.contains r.id.name &&
      DDLContract.namespaceAvailable tables r.id.name

private def nominal (tables : Catalog) (s : SequenceContract.Inventory) (ns : Name) :
    NominalContract.Snapshot :=
  {searchPath := [ns,"pg_catalog","public"], enums := [],
   relations := s.entries.map (·.id) ++ tables.map (fun t => ⟨"public",t.name⟩)}

structure Inventory where
  snapshot : SuppliedAbsentCall.Snapshot
  state : SequenceContract.Inventory
  temp : Name
  valid : installed snapshot.tables state temp = true
  formed : NominalContract.WellFormed (nominal snapshot.tables state temp)

def inventory? (schema : String) : Option Inventory := do
  let doc ← (Json.parse schema).toOption
  let tables ← (doc.getObjVal? "tables").toOption
  let sequences ← (doc.getObjVal? "sequenceState").toOption
  let reg := Json.mkObj [("searchPath",toJson ["public"]),("definitions",Json.arr #[])]
  guard (doc == Json.mkObj [("tables",tables),("routineRegistry",reg),("sequenceState",sequences)])
  let source := (Json.mkObj [("tables",tables),("routineRegistry",reg)]).compress
  guard (SuppliedAbsentCall.definitionInput source)
  let snap ← SuppliedAbsentCall.decode? source
  guard (SuppliedView.ordinary snap.tables && DDLContract.isolatedTables snap.tables &&
    DDLContract.namespaceAvailable snap.tables "nextval")
  let s ← (SequenceContract.readInventory sequences.compress).toOption
  let ns ← s.tempNamespace
  if h : installed snap.tables s ns = true ∧ NominalContract.WellFormed (nominal snap.tables s ns) then
    return ⟨snap,s,ns,h.1,h.2⟩
  none

/-- The unknown literal in the source must have a successful regclass
input before the call can contribute any descriptor. -/
structure Binding (inv : Inventory) (raw : String) where
  signature : RequiredCallLookup.Signature inv.snapshot.registry
  written : signature.path = ["nextval"]
  scalar : signature.proc.oid = 1574 ∧ signature.proc.result = 20 ∧ signature.proc.returnsSet = false
  literal : Dependencies.reference raw raw none
  row : SequenceContract.Row
  member : row ∈ inv.state.entries
  backend : row.id = ⟨inv.temp,raw⟩
  resolved : NominalContract.relationFor (nominal inv.snapshot.tables inv.state inv.temp) raw = some row.id

theorem Binding.input {inv raw} (b : Binding inv raw) :
    NominalContract.InputValid (nominal inv.snapshot.tables inv.state inv.temp) []
      ⟨.regclass,false⟩ (.literal (.text raw)) false :=
  .atom (.literal (by simp [NominalContract.literalOK,b.resolved]))

private def bind? (inv : Inventory) (raw : String) : Option (Binding inv raw) := do
  match candidates : InitialCatalog.Functions.candidates "nextval" 1 with
  | [p] =>
    if h : p.name = "nextval" ∧ p.variadicText = false ∧ p.inputs = [2205] ∧
        p.name ∉ inv.snapshot.registry.definitions.map (·.name) ∧ p.name ∉ InitialCatalog.catalogNames then
      let sig : RequiredCallLookup.Signature inv.snapshot.registry :=
        ⟨["nextval"],p,congrArg some h.1.symm,by rw [h.1]; exact candidates,
          h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
      if stock : p.oid = 1574 ∧ p.result = 20 ∧ p.returnsSet = false then
        match selected : inv.state.entries.find? (·.id.name == raw) with
        | none => none
        | some row =>
          if ok : Dependencies.reference raw raw none ∧ row.id = ⟨inv.temp,raw⟩ ∧
              NominalContract.relationFor (nominal inv.snapshot.tables inv.state inv.temp) raw = some row.id then
            return ⟨sig,rfl,stock,ok.1,row,List.mem_of_find?_eq_some selected,ok.2.1,ok.2.2⟩
          none
    none
  | _ => none

inductive Site where
  | target (table first second key : Name) (limit : Nat)
  | predicate (table projected label compared : Name) (offset : Nat)

private def int4 (tables : Catalog) (table : Name) (keys : List Name) : Bool := Id.run do
  let [t] := tables.filter (·.matchesReference table none) | return false
  return keys.all fun key => key != "nextval" && t.columns.any fun c =>
    c.name == key && concreteType c.type == some .int32

def Site.compatible (tables : Catalog) : Site → Bool
  | .target t a b k n => a != b && n ≤ 2147483647 && int4 tables t [a,b,k]
  | .predicate t a label b n =>
    a == b && label != a && n ≤ 2147483647 && int4 tables t [a]

/-- Keep the original table, sort, limit, DISTINCT and predicate. The
call remains above DISTINCT or in its original target position. -/
def Site.query (site : Site) (e : Advanced.Expr) : Advanced.Query :=
  match site with
  | .target t a b key n =>
    {body := .select {items := [.expression (.column none a none) none,
      .expression (.column none b none) none,.expression e none], source := some (.table t)}
     orderBy := [{expr := .column none key none}],limit := some (.literal (.int n))}
  | .predicate t a label b n =>
    let child : Advanced.Query := {body := .select {
      items := [.expression (.column none a none) none]
      source := some (.table t),distinct := true}}
    {body := .select {
       items := [.all none none],source := some (.derived child label)
       whereClause := some (.binary .lt (.column none b none) (.binary .add (.literal (.int n)) e))}
     orderBy := [{expr := .literal (.int 1)}]}

def call (raw : String) : Advanced.Expr := .call ["nextval"] [.literal (.text raw)]

/-- The explicit type witness is only used for the enclosing descriptor.
It cannot establish that the original unknown literal resolves. -/
def witness (raw : String) : Advanced.Expr :=
  .call ["pg_catalog","nextval"]
    [.cast (.cast (.literal (.text raw)) ⟨.text,[]⟩) ⟨.named (some "pg_catalog") "regclass",[]⟩]

structure Occurrence (q : Advanced.Query) where
  site : Site
  raw : String
  source : q = site.query (call raw)

def occurrence? : (q : Advanced.Query) → Option (Occurrence q)
  | ⟨.select ⟨[.expression (.column none a none) none,.expression (.column none b none) none,
        .expression (.call ["nextval"] [.literal (.text raw)]) none],
      some (.table t none [] none),none,[],none,false,[]⟩,[],false,
      [⟨.column none k none,.basic false,none⟩],some (.literal (.int n)),none,[],false⟩ =>
    some ⟨.target t a b k n,raw,rfl⟩
  | ⟨.select ⟨[.all none none],some (.derived
        ⟨.select ⟨[.expression (.column none a none) none],some (.table t none [] none),
          none,[],none,true,[]⟩,[],false,[],none,none,[],false⟩ label [] false),
      some (.binary .lt (.column none b none) (.binary .add (.literal (.int n))
        (.call ["nextval"] [.literal (.text raw)]))),[],none,false,[]⟩,
      [],false,[⟨.literal (.int 1),.basic false,none⟩],none,none,[],false⟩ =>
    some ⟨.predicate t a label b n,raw,rfl⟩
  | _ => none

structure Certificate (schema : String) (q : Advanced.Query) where
  site : Occurrence q
  inv : Inventory
  supplied : inventory? schema = some inv
  context : site.site.compatible inv.snapshot.tables = true
  binding : Binding inv site.raw
  checked : Descriptor.Certificate .basicV37 inv.snapshot.tables [] (site.site.query (witness site.raw))

def check? (schema : String) (q : Advanced.Query) : Option (Certificate schema q) := do
  let atSite ← occurrence? q
  match supplied : inventory? schema with
  | none => none
  | some inv =>
    if ok : atSite.site.compatible inv.snapshot.tables then
      let binding ← bind? inv atSite.raw
      let checked ← (Descriptor.check .basicV37 inv.snapshot.tables []
        (atSite.site.query (witness atSite.raw)) 1024).toOption
      return ⟨atSite,inv,supplied,ok,binding,checked⟩
    none

def Certificate.output (c : Certificate schema q) := c.checked.output

def Certificate.fields (c : Certificate schema q) : List (String × Json) :=
  [("procedureOid",toJson c.binding.signature.proc.oid),
   ("sequenceRelation",toJson [c.inv.temp,c.site.raw]),
   ("sequenceSite",toJson (match c.site.site with | .target .. => "target" | .predicate .. => "predicate"))]

structure Plan (schema : String) (opts : List ExplainOption) (q : Advanced.Query) where
  options : ExplainContract.OptionsValid opts
  noExecution : explainFlag opts .analyze = false
  child : Certificate schema q

def plan? (schema : String) (opts : List ExplainOption) (q : Advanced.Query) :
    Option (Plan schema opts q) := do
  if h : ExplainContract.OptionsValid opts ∧ explainFlag opts .analyze = false then
    return ⟨h.1,h.2,← check? schema q⟩
  none

def Plan.fields (c : Plan schema opts q) : List (String × Json) :=
  ("explainedProfile",toJson profileName) :: c.child.fields

end SQLean.SuppliedSequencePlan
