import SQLean.RelationAlterContract.Checker
import SQLean.SuppliedView

/-! A compact table descriptor can identify the table and the edited
option but supplies no previous reloptions. Report the edit as a function
of the old options. An explicit alteration snapshot retains precedence. -/
namespace SQLean.SuppliedParallelWorkers
open Advanced RelationAlterContract
open Lean (Json toJson)

def profileName := "sqlean-pg16-supplied-parallel-workers-v0.1"

def conditions := [
  "The supplied tables are ordinary permanent public heaps with stock pg_catalog precedence. No temporary or inherited relation, partition, rule, hook or concurrent DDL changes the target.",
  "The effective role owns the table and may alter it in this transaction. PostgreSQL 16.15 heap option rules apply.",
  "The result describes only the requested parallel_workers edit. Existing unrelated options are preserved. It does not assert the previous value or a particular number of workers at execution."]

structure Request where
  name : Name
  value : Option String

def request? (cmd : RelationAlteration) : Option Request := do
  let ⟨.table,.relation false .descendants ⟨path,[]⟩
      [.reloptions none reset [⟨["parallel_workers"],value⟩]]⟩ := cmd | none
  let name ← match path with | [n] | ["public",n] => some n | _ => none
  match reset,value with
  | true,none => return ⟨name,none⟩
  | false,some (.number raw) =>
    let value ← raw.toInt?
    guard (value ≥ -2147483648 && value ≤ 2147483647 && toString value == raw)
    return ⟨name,some raw⟩
  | _,_ => none

def Request.edit (q : Request) (old : Options) : Options :=
  old.filter (·.1 != "parallel_workers") ++ q.value.toList.map (fun v => ("parallel_workers",v))

theorem Request.agrees (q : Request) (old : Options) :
    q.edit old = RelationAlterContract.setOption old "parallel_workers" (q.value.getD "true") q.value.isNone := by
  cases h : q.value <;> simp [Request.edit, h, RelationAlterContract.setOption]

theorem Request.key (q : Request) (old : Options) :
    (q.edit old).filter (·.1 == "parallel_workers") =
    q.value.toList.map (fun v => ("parallel_workers",v)) := by
  unfold edit
  rw [List.filter_append,List.filter_filter]
  have h : old.filter (fun x => (x.1 == "parallel_workers") && (x.1 != "parallel_workers")) = [] := by
    simp [bne_iff_ne]
  rw [h]
  cases q.value <;> simp

theorem Request.frame (q : Request) (old : Options) :
    (q.edit old).filter (·.1 != "parallel_workers") = old.filter (·.1 != "parallel_workers") := by
  unfold edit
  rw [List.filter_append,List.filter_filter]
  cases q.value <;> simp

/-- Test the exact parsed action against the ordinary owner's isolated
heap. The witness contains only the target and the option being edited.
It is never emitted as a physical table or a session state. -/
private def witness (q : Request) (opts : Options) : State :=
  let heap : Relation :=
    ⟨⟨"public",q.name⟩,"r",true,false,false,false,0,[],[],opts,none,[],false,"pg_default",some "heap"⟩
  ⟨"postgres",["pg_catalog","public"],["pg_catalog","public"],["pg_catalog","public"],
    [q.name],[heap],["pg_default"],[],"pg_default",["heap"],false,none⟩

inductive Outcome (cmd : RelationAlteration) (q : Request) : Option String → Prop where
  | apply (valid : Transition (witness q []) cmd (witness q (q.edit []))) : Outcome cmd q none
  | refused (reason : evaluate (witness q []) cmd = .error (.rejected "22023"))
      (impossible : ¬ ∃ after, Transition (witness q []) cmd after) : Outcome cmd q (some "22023")

structure Certificate (schema : String) (cmd : RelationAlteration) where
  tables : Catalog
  input : SuppliedAbsentCall.definitionInput schema = true
  decoded : Advanced.decodeCatalogJson schema = .ok tables
  publicTables : SuppliedView.ordinary tables = true
  legal : ViewContract.inventoryValid tables [] = true
  environment : SelectContract.EnvironmentEvidence .basicV37 (ViewContract.queryCatalog tables) []
  request : Request
  parsed : request? cmd = some request
  target : (tables.filter (·.name == request.name)).length = 1
  code : Option String
  checked : Outcome cmd request code

def check? (schema : String) (cmd : RelationAlteration) : Option (Certificate schema cmd) := do
  let some ⟨q,parsed⟩ := (request? cmd).attach | none
  match decoded : Advanced.decodeCatalogJson schema with
  | .ok ts =>
    if ok : SuppliedAbsentCall.definitionInput schema = true ∧ SuppliedView.ordinary ts = true ∧
        ViewContract.inventoryValid ts [] = true ∧ (ts.filter (·.name == q.name)).length = 1 then
      let e ← (SelectContract.checkEnvironment .basicV37 (ViewContract.queryCatalog ts) []).toOption
      match decideRelation (witness q []) cmd with
      | .accepted c =>
        if after : c.after = witness q (q.edit []) then
          return ⟨ts,ok.1,decoded,ok.2.1,ok.2.2.1,e.down,q,parsed,ok.2.2.2,none,.apply (after ▸ c.valid)⟩
        none
      | .rejected "22023" _ reason impossible =>
        return ⟨ts,ok.1,decoded,ok.2.1,ok.2.2.1,e.down,q,parsed,ok.2.2.2,_,.refused reason impossible⟩
      | _ => none
    none
  | _ => none

def Certificate.issue (c : Certificate schema cmd) : Option SelectContract.Diagnostic :=
  c.code.map fun code => ⟨"postgresql." ++ code,"parallel_workers must be between 0 and 1024"⟩

def Certificate.fields (c : Certificate schema cmd) : List (String × Json) :=
  [("relationOption",Json.mkObj [("schema","public"),("name",toJson c.request.name),
    ("key","parallel_workers"),("reset",toJson c.request.value.isNone),("value",toJson c.request.value)])]

structure Checked (schema source : String) where
  grammar : PostgresGrammar.Parsed source
  actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none
  cmd : RelationAlteration
  parsed : Advanced.parse source = .ok (.relationAlteration cmd)
  proof : Certificate schema cmd

def parsePostgreSQL? (schema source : String) : Option (Checked schema source) := do
  let grammar ← (PostgresGrammar.parse source 1000000).toOption
  if actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none then
    match parsed : Advanced.parse source with
    | .ok (.relationAlteration cmd) => return ⟨grammar,actions,cmd,parsed,← check? schema cmd⟩
    | _ => none
  else none

end SQLean.SuppliedParallelWorkers
