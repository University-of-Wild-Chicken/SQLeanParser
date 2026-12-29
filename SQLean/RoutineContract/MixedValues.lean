import SQLean.RoutineContract.NamedArguments

/-! A single VALUES scan can produce both NULL and non-NULL arguments.
Candidate selection and the input types are shared by the scan. Whether
STRICT enters the body is a decision for each row after declaration-order
mapping, default insertion and variadic packing. -/
namespace SQLean.RoutineContract.NamedArguments.MixedValues
open Advanced SelectContract ValuesArguments
open Lean (Json toJson)

variable {r : Routine} {source : String} {q : Request r source} {s : Scope q.tree}

structure Entry (q : Request r source) (s : Scope q.tree) where
  index : Fin s.table.rows.length
  values : List Value
  actuals : q.cmd.arguments.mapM (actualAt? q.tree (some ⟨s,index⟩)) = some values
  decision : Decision (q.apply (some ⟨s,index⟩) actuals)
  checked : decide? (q.apply (some ⟨s,index⟩) actuals) = some decision

def Entry.call (e : Entry q s) : Call r source :=
  q.apply (some ⟨s,e.index⟩) e.actuals

theorem Entry.typed (e : Entry q s) :
    q.cmd.arguments.length = e.values.length ∧
      ∀ a v, (a,v) ∈ q.cmd.arguments.zip e.values → Actual q.tree (some e.index.val) a v := by
  obtain ⟨len,read⟩ := aligned e.actuals
  exact ⟨len,fun a v h => sound (read a v h)⟩

def Entry.types (e : Entry q s) := e.decision.inputs.map Prod.fst
def Entry.issue (e : Entry q s) := e.decision.issue.map (·.code)
def Entry.action (e : Entry q s) :=
  e.decision.inputs.bind fun (_,flags) => nullInputAction? r flags
def Entry.enters (e : Entry q s) := decide (e.action = some .enterBody)

private def entry? (q : Request r source) (s : Scope q.tree) (i : Fin s.table.rows.length) :
    Option (Entry q s) := do
  let row : Row q.tree := ⟨s,i⟩
  match args : q.cmd.arguments.mapM (actualAt? q.tree (some row)) with
  | none => none
  | some values =>
    match checked : decide? (q.apply (some row) args) with
    | none => none
    | some d => return ⟨i,values,args,d,checked⟩

structure Batch (q : Request r source) where
  scope : Scope q.tree
  entries : List (Entry q scope)
  ordered : entries.map Entry.index = List.finRange scope.table.rows.length
  selected : Entry q scope
  present : selected ∈ entries
  same : ∀ x ∈ entries, x.types = selected.types ∧ x.issue = selected.issue
  complete : ∀ x ∈ entries, x.action.isSome = x.types.isSome
  demand : entries.any Entry.enters = selected.enters

theorem Batch.covers (b : Batch q) (i : Fin b.scope.table.rows.length) :
    ∃ e ∈ b.entries, e.index = i := by
  apply List.mem_map.mp
  rw [b.ordered]
  exact List.mem_finRange i

theorem Batch.once (b : Batch q) : (b.entries.map Entry.index).Nodup := by
  rw [b.ordered]
  exact List.nodup_finRange _

theorem Batch.enter_iff (b : Batch q) :
    b.selected.action = some .enterBody ↔ ∃ e ∈ b.entries, e.action = some .enterBody := by
  simpa [Entry.enters] using
    (show b.selected.enters = true ↔ b.entries.any Entry.enters = true by rw [b.demand])

/-- The chosen call uses every row's input types. The flags used by
STRICT remain local to that row. -/
theorem Batch.bound (b : Batch q) (bound : b.selected.decision.inputs = some (types,flags))
    (i : Fin b.scope.table.rows.length) :
    ∃ e ∈ b.entries, e.index = i ∧ ∃ fs act,
      e.decision.inputs = some (types,fs) ∧ nullInputAction? r fs = some act := by
  obtain ⟨e,mem,idx⟩ := b.covers i
  refine ⟨e,mem,idx,?_⟩
  have same := (b.same e mem).1
  have assigned := b.complete e mem
  simp [Entry.types,bound] at same
  obtain ⟨fs,he⟩ := same
  simp [Entry.types,Entry.action,he] at assigned
  exact ⟨fs,_,he,Option.isSome_iff_exists.mp assigned |>.choose_spec⟩

def check? (q : Request r source) : Option (Batch q) := do
  let s ← scope? q.tree
  let es ← (List.finRange s.table.rows.length).mapM (entry? q s)
  let selected ← (es.attach.find? (fun x => x.val.enters)) <|> es.attach.head?
  if order : es.map Entry.index = List.finRange s.table.rows.length then
    if same : es.all (fun x => decide (x.types = selected.val.types ∧ x.issue = selected.val.issue)) then
      if complete : es.all (fun x => decide (x.action.isSome = x.types.isSome)) then
        if demand : es.any Entry.enters = selected.val.enters then
          return ⟨s,es,order,selected.val,selected.property,
            fun x h => of_decide_eq_true (List.all_eq_true.mp same x h),
            fun x h => of_decide_eq_true (List.all_eq_true.mp complete x h),demand⟩
  none

def actionName : NullInputAction → String
  | .enterBody => "enterBody" | .returnNull => "returnNull" | .returnEmptySet => "returnEmptySet"

def Batch.report (b : Batch q) : Json :=
  let base := b.selected.decision.report
  if b.selected.types.isNone then base else
  let rows := b.entries.map fun e =>
    Json.mkObj [("index",toJson e.index.val),("nullInputs",toJson (e.decision.inputs.map Prod.snd)),
      ("onCall",toJson (e.action.map actionName))]
  match base with
  | .obj fields => .obj ((fields.erase "nullInputs").insert "rowBindings" (toJson rows))
  | _ => base

def conditions := [
  "VALUES resolves each column once. Row bindings describe SQL null handling after successful planning, in written VALUES order. They impose no output ordering or execution guarantee."]

end SQLean.RoutineContract.NamedArguments.MixedValues

