import SQLean.PLpgSQL.BodyDynamic
import SQLean.RoutineContract.Spec

/-! Site obligations for bodies with trigger fields, dynamic record
descriptors or a first utility command that cannot complete. -/
namespace SQLean.PLpgSQL.SiteEntry
open Advanced RoutineContract BodyEffects
open Lean (Json toJson)

/-- Only the INSERT path can ignore a conditional lookup of OLD.
The normal trigger context still checks the table and NEW image. -/
def fires (site : TriggerSite) : Bool :=
  site.valid && site.timing == "before" && site.operation == "insert" && site.rowLevel

theorem beforeInsert (schema table : Name) :
    fires {schema,table,timing := "before",operation := "insert",rowLevel := true} = true := rfl

theorem noTransitions {site : TriggerSite} (h : fires site = true) :
    site.oldTable = none ∧ site.newTable = none := by
  simp only [fires, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨valid,timing⟩,_⟩,_⟩ := h
  cases a : site.oldTable <;> cases b : site.newTable <;>
    simp [TriggerSite.valid,timing,a,b] at valid ⊢

structure Trigger (r : Routine) where
  data : triggerKind? r = some .data
  behavior : FunctionBehavior
  legal : functionBehavior r = .ok behavior

def Trigger.Bound {r : Routine} (_ : Trigger r) (catalog : Catalog)
    (caller : Caller) (site : TriggerSite) :=
  fires site = true ∧ ∃ ctx, triggerContext? r catalog site caller = some ctx

theorem Trigger.noUpdate {r} (t : Trigger r) (catalog : Catalog) (caller : Caller)
    {site : TriggerSite} (update : site.operation = "update") :
    ¬ t.Bound catalog caller site := by
  intro h
  have f := h.1
  simp [fires,update] at f

/-- The first failing utility precludes every following statement.
The duplicate-extension case is intentionally conditional on the
installation. No claim is made for other installation histories. -/
inductive Installation : PLProgram → List Name → String → Prop where
  | exists (member : n ∈ existing) :
      Installation (.sqlStatement (.extension ⟨n,.create false [.version v]⟩) tail)
        existing "42710"

theorem duplicateOnly {p existing state} (run : Installation p existing state) :
    state = "42710" := by cases run; rfl

inductive Fact (r : Routine) where
  | append (t : Trigger r) (proof : OperationProof r) (field suffix : String)
      (action : proof.plan = .appendField field suffix)
  | parent (t : Trigger r) (proof : LookupProof r)
  | installed (proof : OperationProof r) (n v : Name) (p : PLProgram)
      (body : r.body = .plpgsql p)
      (forced : ∀ existing : List Name, n ∈ existing → Installation p existing "42710")
  | dynamic (proof : BodyDynamic.Proof r)

theorem site_iff {r} (p : BodyDynamic.Proof r) (site : BodyDynamic.Site)
    (before : List BodyDynamic.Row) :
    (∃ after, BodyDynamic.Runs p.commands p.output site before after) ↔
      site = BodyDynamic.required p.chain := by
  constructor
  · rintro ⟨after,run⟩
    exact (BodyDynamic.effects p.commands p.output run).1
  · rintro rfl
    exact p.total before

private def trigger? (r : Routine) : Option (Trigger r) :=
  match h : triggerKind? r, g : functionBehavior r with
  | some .data, .ok b => some ⟨h,b,g⟩
  | _,_ => none

def derive? (r : Routine) : Option (Fact r) := do
  guard (r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty && r.properties.isEmpty)
  if let some p := BodyDynamic.certify r then return .dynamic p
  if let some t := trigger? r then
    if let some p := lookupProof? r then return .parent t p
    let p ← operationProof? r
    match plan : p.plan with
    | .appendField f s => return .append t p f s plan
    | _ => none
  let p ← operationProof? r
  match body : r.body with
  | .plpgsql (.sqlStatement (.extension ⟨n,.create false [.version v]⟩) _) =>
    return .installed p n v _ body (fun _ h => .exists h)
  | _ => none

def report? (stmt : Advanced.Statement) : Option Json := do
  let .routine r := stmt | none
  let f ← derive? r
  let emit := fun (kind : String) (fields : List (String × Json)) (obligations : List String) =>
    Json.mkObj ([("kind",toJson kind),("stage","on-entry"),("invocation","unresolved"),
      ("conditions",toJson ["Successful compilation in the supplied catalog, stock SQL resolution and no concurrent changes.",
        "Privileges, resources, the specified firing or invocation and success of external operations are required."]),
      ("obligations",toJson obligations)] ++ fields)
  let trigger := "Supply a BEFORE INSERT row trigger context and a writable NEW image without transition relations."
  match f with
  | .append _ _ field suffix _ =>
    return emit "trigger-append" [("field",toJson field),("suffix",toJson suffix)]
      [trigger,"The named field accepts unmodified text. The stock concatenation preserves NULL."]
  | .parent _ p =>
    return emit "trigger-lookup" [("relation",toJson p.plan.source),("parent",toJson p.plan.table),
      ("key",toJson p.plan.key),("limit",toJson p.plan.bound),("label",toJson p.plan.target),
      ("maxLength",toJson p.plan.maxLength)]
      [trigger,"Supply a unique parent key and an integer slot bound. The key, slot and bound must be non-NULL.",
       "The label field accepts text up to the indicated limit. Missing parent, invalid slot or excess length raises P0001."]
  | .installed _ n v .. =>
    return emit "extension-conflict" [("extension",toJson n),("version",toJson v),("error",toJson "42710")]
      ["The extension is already installed before the first utility. That command fails and no subsequent command is reached."]
  | .dynamic p =>
    return emit "dynamic-row" [("requiredSite",toJson (BodyDynamic.required p.chain)),
      ("addedRows",toJson 1),("notices",toJson 3)]
      ["The supplied argument denotes the named writable ordinary table with the listed columns. The composite and caller descriptors must agree.",
       "The insert is visible to both reads. Each LIMIT 1 chooses an arbitrary visible row independently. No triggers, filtering policies, rules or constraint failures."]

end SQLean.PLpgSQL.SiteEntry
