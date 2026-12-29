import SQLean.PLpgSQL.RowInvocation
import SQLean.PostgresScript.PLDefinition

/-! Check an unchanged PL/pgSQL routine under two catalogs. The initial
one rejects the signature. In the second, a standalone composite supplies
the return descriptor and a pg_class identity for declarations. It does
not supply a table, a scan result, a sequence or a helper function. -/
namespace SQLean.PLpgSQL.CompositeReturn
open Advanced LanguageRoutineContract PostgresScript.PLDefinition

variable {src : String} {r : Routine}

def stockPlan (s : RowEntry.Certificate src r) : RowEntry.Plan r := ⟨s.header,s.use⟩

/-- Recover the full typed plan from each checker. Equality of the target
name or of the printed operation would lose the operands and continuation. -/
private theorem selectedStock {s : RowEntry.Certificate src r}
    (checked : RowEntry.certify? src r = some s) : RowEntry.plan? r = some (stockPlan s) := by
  unfold RowEntry.certify? at checked
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨⟨header,usage⟩,selected,result⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at result
  split at result
  · cases result
    exact selected
  · contradiction

private theorem selectedEntry {e : RowInvocation.Certificate r} {pending : Lean.Json}
    (checked : RowInvocation.check? r pending = some e) : RowEntry.plan? r = some e.plan := by
  unfold RowInvocation.check? at checked
  obtain ⟨_,selected,rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp rest
  split at result
  · contradiction
  · dsimp only at result
    split at result
    · contradiction
    · split at result
      · split at result
        · cases result
          exact selected
        · contradiction
      · obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp result
        cases done
        exact selected

private def fresh (s : State) (n : Name) : Bool :=
  RuntimeSQL.simpleIdentifier n && !n.startsWith "pg_" &&
    !InitialCatalog.routineNames.contains n && !InitialCatalog.catalogNames.contains n &&
    !InitialCatalog.relationNames.contains n && !s.types.any (·.name == n) &&
    s.visibleRelations.any (fun rels => !rels.any (·.2 == n))

private def safe (s : State) (r : Routine) (target : Name) (sc : RowInvocation.Scenario) : Bool :=
  s.searchPath == ["pg_catalog","public"] && s.closedTypes && s.creationSchema == "public" &&
  r.schema.all (· == "public") && fresh s r.name && fresh s target &&
  !target.startsWith "_" && target.utf8ByteSize < 63 && fresh s ("_" ++ target) &&
  r.name != target && r.name != "_" ++ target &&
  !sc.fields.isEmpty && (sc.fields.map Prod.fst).eraseDups.length == sc.fields.length &&
  sc.fields.all (fun (n,_) => RuntimeSQL.simpleIdentifier n && ScanTransfer.ordinary target n) &&
  sc.args.all (fun i => -2147483648 ≤ i && i ≤ 2147483647)

abbrev Attributes := List (Name × Nat)

def attributes? (s : State) (sc : RowInvocation.Scenario) : Option Attributes :=
  sc.fields.mapM fun (n,t) => (typeOid s t.dataType).toOption.map (n,·)

def columns (sc : RowInvocation.Scenario) : List SelectContract.OutputColumn :=
  sc.fields.map fun (n,t) => ⟨n,⟨t,true⟩,t.defaultCollation⟩

/-- 17000 and 17001 are fresh symbolic identities in the supplied catalog.
Only the named composite gets a declaration descriptor. -/
def project (s : State) (target : Name) (attrs : Attributes) : State :=
  let ty : TypeBinding := ⟨17000,"public",target,true,true,some 17001,some true⟩
  let arr : TypeBinding := ⟨17001,"public","_" ++ target,true,true,none,some false⟩
  let cls : DeclarationRelation := ⟨"public",target,17000,attrs⟩
  {s with
    types := ty :: arr :: s.types
    visibleRelations := s.visibleRelations.map (("public",target) :: ·)
    declarationRelations := cls :: s.declarationRelations}

structure Certificate (src : String) (r : Routine) where
  outer : Advanced.parse src = .ok (.routine r)
  stock : RowEntry.Certificate src r
  refused : RowEntry.certify? src r = some stock
  entry : RowInvocation.Certificate r
  invoked : RowInvocation.check? r (RowCalls.pending (stockPlan stock)) = some entry
  aligned : stockPlan stock = entry.plan
  ordinary : safe stock.refusal.initial r stock.header.target entry.scenario = true
  descriptor : entry.columns = columns entry.scenario
  attrs : Attributes
  initialFields : attributes? stock.refusal.initial entry.scenario = some attrs
  state : State
  exactState : state = project stock.refusal.initial stock.header.target attrs
  installedFields : attributes? state entry.scenario = some attrs
  named : typeOid state ⟨.named none stock.header.target,[]⟩ = .ok 17000
  companion : typeOid state ⟨.array (.named none stock.header.target),[]⟩ = .ok 17001
  checkBodies : state.checkFunctionBodies = true
  registered : RegisteredPL src r (some state)
  checked : registerPL src r (some state) [] 1024 outer = .ok registered
  dest : registered.registration.certificate.row.schema = "public"
  formals : registered.registration.certificate.row.args = List.replicate entry.scenario.args.length 23
  result : registered.registration.certificate.row.result = 17000
  shape : registered.registration.certificate.row.setResult = entry.plan.header.many
  nonStrict : registered.registration.certificate.row.strict = false

theorem Certificate.unavailable (c : Certificate src r) :
    ¬ Nonempty (RegisteredPL src r (some c.stock.refusal.initial)) := by
  rintro ⟨p⟩
  have failed := c.stock.refusal.rejected
  rw [Option.some.inj p.registration.supplied,Option.some.inj (c.stock.refusal.read.symm.trans p.header),
      p.registration.certificate.types] at failed
  contradiction

theorem Certificate.legalState (c : Certificate src r) : legal c.state = true := by
  rw [Option.some.inj c.registered.registration.supplied]
  exact c.registered.registration.certificate.wf

theorem Certificate.declaration (c : Certificate src r) :
    c.state.declarationRelations.head? = some ⟨"public",c.entry.plan.header.target,17000,c.attrs⟩ := by
  rw [c.exactState,← c.aligned]
  rfl

theorem Certificate.signature (c : Certificate src r) :
    LanguageRoutineContract.signature c.state c.stock.refusal.decl =
      .ok (List.replicate c.entry.scenario.args.length 23,17000,c.entry.plan.header.many) := by
  rw [Option.some.inj c.registered.registration.supplied,
      Option.some.inj (c.stock.refusal.read.symm.trans c.registered.header)]
  have sig := c.registered.registration.certificate.types
  rw [c.formals,c.result,c.shape] at sig
  exact sig

theorem Certificate.compiles (c : Certificate src r) :
    Nonempty (StoredPLDefinition src r c.stock.refusal.decl (some c.state)
      c.registered.registration.certificate.row.source) := by
  rw [Option.some.inj (c.stock.refusal.read.symm.trans c.registered.header)]
  apply c.registered.compiled
  rw [← Option.some.inj c.registered.registration.supplied]
  exact c.checkBodies

/-- This statement is about the exact stock plan, in the independently
supplied standalone type environment. No table rows are postulated. -/
theorem Certificate.exact (c : Certificate src r) (answer : RowCalls.Outcome) :
    RowInvocation.Invokes (stockPlan c.stock)
      (c.entry.scenario.types (stockPlan c.stock).header.target) c.entry.scenario.doc answer ↔
        answer = c.entry.outcome := by
  rw [c.aligned]
  constructor
  · intro other
    exact RowInvocation.unique other c.entry.proof
  · rintro rfl
    exact c.entry.proof

/-- Even if a declaration can bind %ROWTYPE, scanning the same standalone
composite must fail before any row or column could be observed. -/
theorem Certificate.scan (c : Certificate src r)
    (reads : RowInvocation.readTarget c.entry.plan.use = some c.entry.plan.header.target) :
    c.entry.outcome = .error "42809" :=
  RowInvocation.unique c.entry.proof (.wrongKind reads c.entry.bound)

private def requireProof (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

private def certifyRoutine? (outer : Advanced.parse src = .ok (.routine r)) :
    Option (Certificate src r) := do
  let ⟨stock,refused⟩ ← (RowEntry.certify? src r).attach
  let ⟨entry,invoked⟩ ← (RowInvocation.check? r (RowCalls.pending (stockPlan stock))).attach
  have aligned := Option.some.inj ((selectedStock refused).symm.trans (selectedEntry invoked))
  let target := stock.header.target
  let initial := stock.refusal.initial
  let ⟨ordinary⟩ ← requireProof (safe initial r target entry.scenario = true)
  let ⟨descriptor⟩ ← requireProof (entry.columns = columns entry.scenario)
  let ⟨fields,layout⟩ ← (attributes? initial entry.scenario).attach
  let s := project initial target fields
  let ⟨installed⟩ ← requireProof (attributes? s entry.scenario = some fields)
  let ⟨enabled⟩ ← requireProof (s.checkFunctionBodies = true)
  match named : typeOid s ⟨.named none target,[]⟩, array : typeOid s ⟨.array (.named none target),[]⟩ with
  | .ok 17000, .ok 17001 =>
    match reg : registerPL src r (some s) [] 1024 outer with
    | .error _ => none
    | .ok p =>
      let row := p.registration.certificate.row
      let ⟨dest⟩ ← requireProof (row.schema = "public")
      let ⟨formals⟩ ← requireProof (row.args = List.replicate entry.scenario.args.length 23)
      let ⟨result⟩ ← requireProof (row.result = 17000)
      let ⟨shape⟩ ← requireProof (row.setResult = entry.plan.header.many)
      let ⟨nonStrict⟩ ← requireProof (row.strict = false)
      return ⟨outer,stock,refused,entry,invoked,aligned,ordinary,descriptor,fields,layout,
        s,rfl,installed,named,array,enabled,p,reg,dest,formals,result,shape,nonStrict⟩
  | _, _ => none

def certify? (src : String) : Option (Σ r : Routine, Certificate src r) := do
  match outer : Advanced.parse src with
  | .ok (.routine r) => return ⟨r,← certifyRoutine? outer⟩
  | _ => none

def Certificate.report (c : Certificate src r) : Lean.Json := c.entry.report

def Certificate.conditions (c : Certificate src r) : List String :=
  c.entry.conditions ++ [
    "The original CREATE fails with 42704 in the fresh catalog. In a separate installation the owner can create in public and the stock PL/pgSQL validator checks the same declaration with check_function_bodies enabled.",
    "The standalone composite and its array are present before registration. Their OIDs are symbolic. The declaration, ordered attributes and visible objects stay unchanged through the displayed call."]

end SQLean.PLpgSQL.CompositeReturn
