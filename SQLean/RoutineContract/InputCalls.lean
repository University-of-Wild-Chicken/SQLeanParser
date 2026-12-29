import SQLean.RoutineContract.SearchPath
import SQLean.RoutineContract.RecordCall
import SQLean.SelectContract.LiteralInput

/-! Additional checks around an installed polymorphic SQL call.
An argument expression can fail before lookup. An unknown string is
converted after selecting a candidate and solving its polymorphic types.
Assignment to the caller's record descriptor comes after body analysis. -/
namespace SQLean.RoutineContract.InputCalls
open Advanced SelectContract NamedArguments
open Lean (Json toJson)

variable {r : Routine} {sql : String} {call : Call r sql}

/-- The first actual is transformed before any subsequent argument.
The stock single-input multirange constructor transforms its own first
actual before attempting lookup. -/
def firstCall? : List Advanced.Expr → Option (Name × List Advanced.Expr)
  | .call ["multirange"] [.call [n] args] :: _ => some (n,args)
  | .call [n] args :: _ => some (n,args)
  | _ => none

/-- A two-or-more argument nested application cannot be a type-name
coercion or a column selection. Its arguments must already be typed or
admissible unknown literals. The complete registry must exclude the name. -/
structure Missing (s : SearchPath.Selection r doc source) where
  lookup : SearchPath.Witness doc source s.request
  seen : s.search = some lookup
  name : Name
  args : List Advanced.Expr
  nested : firstCall? s.request.cmd.arguments = some (name,args)
  arity : 2 ≤ args.length ∧ args.length ≤ 100
  closed : ∀ e ∈ args, (Literal.value? e).isSome = true
  stock : name ∉ InitialCatalog.routineNames
  other : name ≠ r.name

theorem Missing.absent {s : SearchPath.Selection r doc source} (m : Missing s)
    (cmd : ProcedureCall) (named : cmd.name = m.name) :
    CallContract.visibleNamed m.lookup.registry cmd = [] := by
  simp [CallContract.visibleNamed,m.lookup.only,m.lookup.sameName,named,Ne.symm m.other]

def missing? (s : SearchPath.Selection r doc source) : Option (Missing s) := do
  guard ((ordinaryTarget? r s.request.tree).isSome && (ValuesArguments.table? s.request.tree).isNone)
  match seen : s.search, nested : firstCall? s.request.cmd.arguments with
  | some w, some (n,args) =>
    guard (exactIdentifier n)
    if ok : (2 ≤ args.length ∧ args.length ≤ 100) ∧ n ∉ InitialCatalog.routineNames ∧ n ≠ r.name then
      if closed : args.all (fun e => (Literal.value? e).isSome) then
        return ⟨w,seen,n,args,nested,ok.1,List.all_eq_true.mp closed,ok.2.1,ok.2.2⟩
    none
  | _,_ => none

def Missing.report (m : Missing s) : Json :=
  Json.mkObj [("stage",toJson "nested-lookup"),("name",toJson m.name),
    ("supplied",toJson m.args.length),("sqlstate",toJson "42883")]

/-- Closed point input fragment. Both coordinates must pass the stock
double precision input rule. Leave other geometric spellings open. -/
def pointInput (raw : String) : Bool := Id.run do
  let s := raw.trimAscii.toString
  unless s.startsWith "(" && s.endsWith ")" do return false
  let [a,b] := ((s.drop 1).dropEnd 1).toString.splitOn "," | return false
  return [a,b].all fun n => LiteralInput.classify .doublePrecision n == .accepted

def convert (t : ScalarType) (raw : String) : LiteralInput.Outcome :=
  match t with
  | .catalogAtom .point => if pointInput raw then .accepted else .outside
  | .numeric [] =>
    -- Numeric input supports separators between digits. A string made
    -- solely of letters and underscores with at least one underscore has
    -- neither a digit nor the spelling of NaN or infinity.
    if raw.contains '_' && raw.toList.all (fun c => c.isAlpha || c == '_') then .refused "22P02"
    else LiteralInput.classify t raw
  | .text | .varchar [] | .bool | .smallInt | .int32 | .int64
  | .array .smallInt | .array .int32 | .array .int64 | .array (.numeric []) =>
      LiteralInput.classify t raw
  | _ => .outside

/-- Map the written argument index to the chosen destination. This
precedes reordering the actuals and building a variadic array. -/
def target? (d : Decision call) (index : Nat) : Option ScalarType := do
  match d with
  | .expanded _ _ x => return x.packed.leading[index]?.getD x.packed.item
  | .matched _ _ _ p (.execute a) => a.target? (← p.supplied[index]?)
  | _ => none

structure Conversion (d : Decision call) where
  index : Nat
  text : String
  literal : call.cmd.arguments[index]? = some (.literal (.text text))
  unknown : (call.values[index]?.map Value.unknownString) = some true
  target : ScalarType
  chosen : target? d index = some target
  supported : convert target text ≠ .outside

theorem Conversion.unique {d : Decision call} (a b : Conversion d) (same : a.index = b.index) :
    a.text = b.text ∧ a.target = b.target := by
  have lit := a.literal
  have ty := a.chosen
  rw [same,b.literal] at lit
  rw [same,b.chosen] at ty
  exact ⟨by simpa using lit.symm, (Option.some.inj ty).symm⟩

def Conversion.issue (x : Conversion d) : Option String :=
  match convert x.target x.text with
  | .refused code => some code
  | _ => none

theorem Conversion.accepted (x : Conversion d) (ok : x.issue = none) :
    convert x.target x.text = .accepted := by
  cases h : convert x.target x.text with
  | accepted => rfl
  | outside => exact False.elim (x.supported h)
  | refused => simp [issue,h] at ok

def Conversion.report (x : Conversion d) : Json := Json.mkObj
  [("index",toJson x.index),("target",toJson (UnknownArguments.label x.target)),
   ("sqlstate",toJson (x.issue.getD "00000"))]

private def conversion? (d : Decision call) (i : Nat) : Option (Conversion d) := do
  if unknown : (call.values[i]?.map Value.unknownString) = some true then
    match literal : call.cmd.arguments[i]?, chosen : target? d i with
    | some (.literal (.text text)), some t =>
      if supported : convert t text ≠ .outside then
        return ⟨i,text,literal,unknown,t,chosen,supported⟩
      none
    | _,_ => none
  none

def required (c : Call r sql) : List Nat :=
  (List.range c.values.length).filter fun i => (c.values[i]?.map Value.unknownString) == some true

structure Conversions (d : Decision call) where
  checks : List (Conversion d)
  complete : checks.map Conversion.index = required call

theorem Conversions.covers {d : Decision call} (xs : Conversions d)
    (h : call.values[i]? = some v) (str : v.unknownString = true) :
    ∃ x ∈ xs.checks, x.index = i := by
  apply List.mem_map.mp
  rw [xs.complete]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp h).choose,by simp [h,str]⟩

theorem Conversions.once (xs : Conversions d) : (xs.checks.map Conversion.index).Nodup := by
  rw [xs.complete]
  exact List.nodup_range.filter _

/-- The first failing input in written order takes precedence over any
subsequent failure or the execution of a STRICT function. -/
def Conversions.first? (xs : Conversions d) : Option (Conversion d) :=
  xs.checks.find? fun c => c.issue.isSome

theorem Conversions.success (xs : Conversions d) (ok : xs.first? = none) :
    ∀ x ∈ xs.checks, convert x.target x.text = .accepted := by
  intro x h
  have passed := List.find?_eq_none.mp ok x h
  exact x.accepted (by simpa using passed)

/-- When conversion succeeds, every unknown non-NULL actual has
both a literal at its original position and a successful conversion to
the type selected by the candidate. No caller-provided value is needed. -/
theorem Conversions.allAccepted {d : Decision call} (xs : Conversions d)
    (ok : xs.first? = none) (h : call.values[i]? = some v) (str : v.unknownString = true) :
    ∃ raw t, call.cmd.arguments[i]? = some (.literal (.text raw)) ∧
      target? d i = some t ∧ convert t raw = .accepted := by
  obtain ⟨x,mem,same⟩ := xs.covers h str
  rw [← same]
  exact ⟨x.text,x.target,x.literal,x.chosen,xs.success ok x mem⟩

private def unresolved : Decision call → Bool
  | .matched _ _ _ _ (.unresolved ..) => true
  | _ => false

inductive Admission (doc : Json) (d : Decision call) where
  | basic (checked : d.conversions = true)
  | unresolved (registry : SearchPath.Installation r doc)
      (failed : unresolved d = true) (blocked : d.inputs = none)
  | converted (registry : SearchPath.Installation r doc) (ready : d.issue = none)
      (proof : Conversions d)

structure Evaluation (doc : Json) (c : Call r sql) where
  decision : Decision c
  selected : candidate? c = some decision
  admitted : Admission doc decision

def evaluate? (s : SearchPath.Selection r doc source) (c : Call r s.sql) :
    Option (Evaluation doc c) := do
  match selected : candidate? c with
  | none => none
  | some d =>
    if checked : d.conversions then return ⟨d,selected,.basic checked⟩
    let w ← s.search
    guard (r.result != .procedure)
    if stopped : unresolved d = true ∧ d.inputs = none then
      return ⟨d,selected,.unresolved w.toInstallation stopped.1 stopped.2⟩
    if ready : d.issue = none then
      let xs ← (required c).mapM (conversion? d)
      if all : xs.map Conversion.index = required c then
        return ⟨d,selected,.converted w.toInstallation ready ⟨xs,all⟩⟩
    none

def Evaluation.fields (e : Evaluation doc c) : List (String × Json) :=
  match e.admitted with
  | .converted _ _ proof =>
    let reached := proof.checks.takeWhile (fun x => x.issue.isNone) ++ proof.first?.toList
    [("inputConversions",toJson (reached.map Conversion.report))]
  | _ => []

def Evaluation.error? (e : Evaluation doc c) : Option String :=
  match e.admitted with
  | .converted _ _ proof => proof.first?.bind Conversion.issue
  | _ => none

/-- A multi-column SQL projection cannot transfer a numeric attribute
into a point slot. This check uses the actual output row of the specialized
query and the caller's complete descriptor before converting any values. -/
structure Mismatch (d : Decision call) (record : RecordCall.Checked d) where
  types : List ScalarType
  flags : List Bool
  bound : d.inputs = some (types,flags)
  entered : nullInputAction? r flags = some .enterBody
  specialized : Routine
  determined : invocationRoutine r (some types) (arrayPolymorphic r) = .ok specialized
  row : List OutputColumn
  produced : RecordCall.projection? specialized = some row
  descriptor : List OutputColumn
  assigned : record.columns = some descriptor
  multiple : 1 < row.length
  width : row.length = descriptor.length
  index : Nat
  field : OutputColumn
  target : OutputColumn
  found : row[index]? = some field
  expected : descriptor[index]? = some target
  numeric : field.type.base.numericRank.isSome = true
  point : target.type.base = .catalogAtom .point
  noPath : sqlResultAssignable field.type.base target.type.base = false

theorem Mismatch.incompatible (m : Mismatch d record) :
    ¬ ∀ (i : Nat) (a b : OutputColumn), m.row[i]? = some a → m.descriptor[i]? = some b →
      sqlResultAssignable a.type.base b.type.base = true := by
  intro all
  have ok := all m.index _ _ m.found m.expected
  rw [m.noPath] at ok
  contradiction

def mismatch? (d : Decision call) (record : RecordCall.Checked d) : Option (Mismatch d record) := do
  match bound : d.inputs, assigned : record.columns with
  | some (types,flags), some descriptor =>
    guard (descriptor.any fun c => c.type.base == .catalogAtom .point)
    if entered : nullInputAction? r flags = some .enterBody then
      match determined : invocationRoutine r (some types) (arrayPolymorphic r) with
      | .ok inst =>
        match produced : RecordCall.projection? inst with
        | some row =>
          if size : 1 < row.length ∧ row.length = descriptor.length then
            let i := (row.zip descriptor).findIdx fun (f,t) =>
              f.type.base.numericRank.isSome && t.type.base == .catalogAtom .point
            match found : row[i]?, expected : descriptor[i]? with
            | some f, some t =>
              if bad : f.type.base.numericRank.isSome = true ∧ t.type.base = .catalogAtom .point ∧
                  sqlResultAssignable f.type.base t.type.base = false then
                return ⟨types,flags,bound,entered,inst,determined,row,produced,descriptor,assigned,
                  size.1,size.2,i,f,t,found,expected,bad.1,bad.2.1,bad.2.2⟩
              none
            | _,_ => none
          else none
        | none => none
      | .error _ => none
    else none
  | _,_ => none

def Mismatch.report (m : Mismatch d record) : Json :=
  Json.mkObj [("index",toJson m.index),("source",toJson (UnknownArguments.label m.field.type.base)),
    ("target",toJson (UnknownArguments.label m.target.type.base)),("sqlstate",toJson "42P13")]

end SQLean.RoutineContract.InputCalls
