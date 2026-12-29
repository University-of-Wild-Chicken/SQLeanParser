import SQLean.PLpgSQL.RowCoercion
import SQLean.InitialCatalog.Types

/-! Transfer literal SELECT results into a named PL/pgSQL composite local.
The query's INTO STRICT checks row count. The session's strict_multi_assignment
checks the number of live fields after the conversions that were reached. -/
namespace SQLean.PLpgSQL.CompositeInto
open Advanced SelectContract
open Lean (Json toJson)

inductive Kind where
  | integer (bits : Nat)
  | boolean
  | string
  | bounded (fixed : Bool) (width : Nat)

structure Field where
  number : Nat
  kind : Kind

/-- The stock assignment paths here agree on the textual representation of
the supported literals. Boolean-to-integer assignment via IO fails on both
't' and 'f', just as it does on 'true' and 'false'. -/
def convert (f : Field) (v : Option String) : Except String Json := do
  let some s := v | return .null
  match f.kind with
  | .integer bits => return toJson (← LiteralInput.integerValue s bits)
  | .boolean =>
    let some x := LiteralInput.booleanValue s | throw "22P02"
    return toJson x
  | .string => return .str s
  | .bounded fixed width => RowCoercion.characters false fixed width s

structure Failure where
  state : String
  slot : Option Nat := none
  deriving BEq, Repr

abbrev Row := List Json
abbrev Values := List (Option String)
abbrev Outcome := Except Failure Row

/-- Physical field numbers survive compaction. Only the live fields consume
source items. Excess items are discarded and a missing suffix becomes NULL. -/
def transfer : List Field → Values → Outcome
  | [],_ => .ok []
  | _::fs,[] => .ok (List.replicate (fs.length+1) .null)
  | f::fs,v::vs =>
    match convert f v with
    | .error code => .error ⟨code,some f.number⟩
    | .ok x => (transfer fs vs).map (fun tail => x::tail)

/-- A failed conversion leaves no successful row. The suffix can determine
an error only after all preceding matched fields converted successfully. -/
inductive Transfer : List Field → Values → Outcome → Prop where
  | exhausted : Transfer [] vs (.ok [])
  | pad : Transfer (f::fs) [] (.ok (List.replicate (fs.length+1) .null))
  | first (failed : convert f v = .error code) :
      Transfer (f::fs) (v::vs) (.error ⟨code,some f.number⟩)
  | rest (ok : convert f v = .ok x) (tail : Transfer fs vs result) :
      Transfer (f::fs) (v::vs) (result.map (fun tail => x::tail))

theorem transfer_iff (fs vs outcome) :
    Transfer fs vs outcome ↔ transfer fs vs = outcome := by
  constructor
  · intro h
    induction h with
    | exhausted => rfl
    | pad => rfl
    | first bad => simp [transfer,bad]
    | rest ok _ ih => simp [transfer,ok,ih]
  · rintro rfl
    induction fs generalizing vs with
    | nil => exact .exhausted
    | cons f fs ih =>
      cases vs with
      | nil => exact .pad
      | cons v vs =>
        simp only [transfer]
        cases h : convert f v with
        | error code => exact .first h
        | ok x => exact .rest h (ih vs)

theorem failed_slot (fs vs bad) (h : Transfer fs vs (.error bad)) :
    ∃ f ∈ fs, bad.slot = some f.number := by
  rw [transfer_iff] at h
  induction fs generalizing vs with
  | nil => simp [transfer] at h
  | cons f fs ih =>
    cases vs with
    | nil => simp [transfer] at h
    | cons v vs =>
      cases c : convert f v with
      | error code =>
        simp [transfer,c] at h
        exact ⟨f,by simp,by rw [← h]⟩
      | ok x =>
        cases t : transfer fs vs with
        | ok row => simp [transfer,c,t,Except.map] at h
        | error failure =>
          simp [transfer,c,t,Except.map] at h
          obtain ⟨g,mem,slot⟩ := ih vs (h ▸ t)
          exact ⟨g,List.mem_cons_of_mem _ mem,slot⟩

theorem live_width (fs vs row) (ok : transfer fs vs = .ok row) :
    row.length = fs.length := by
  induction fs generalizing vs row with
  | nil => simp [transfer] at ok; simp [← ok]
  | cons f fs ih =>
    cases vs with
    | nil => simp [transfer] at ok; simp [← ok]
    | cons v vs =>
      cases h : convert f v with
      | error code => simp [transfer,h] at ok
      | ok x =>
        cases t : transfer fs vs with
        | error code => simp [transfer,h,t,Except.map] at ok
        | ok tail =>
          simp [transfer,h,t,Except.map] at ok
          simp [← ok,ih vs tail t]

structure Query where
  values : Values
  strict : Bool
  found : Bool

def assign (multi : Bool) (fields : List Field) (q : Query) : Outcome :=
  if !q.found then
    if q.strict then .error ⟨"P0002",none⟩
    else .ok (List.replicate fields.length .null)
  else
    match transfer fields q.values with
    | .error failure => .error failure
    | .ok row =>
      if multi && fields.length != q.values.length then .error ⟨"42804",none⟩
      else .ok row

theorem no_row (multi strict : Bool) (fields : List Field) (vs : Values) :
    assign multi fields ⟨vs,strict,false⟩ =
      if strict then .error ⟨"P0002",none⟩ else .ok (List.replicate fields.length .null) := by
  simp [assign]

theorem conversion_first (multi strict : Bool) (failed : Transfer fs vs (.error bad)) :
    assign multi fs ⟨vs,strict,true⟩ = .error bad := by
  simp [assign,(transfer_iff ..).mp failed]

theorem mismatch_iff (multi strict : Bool) (fs : List Field) (vs : Values) (row : Row)
    (h : Transfer fs vs (.ok row)) :
    assign multi fs ⟨vs,strict,true⟩ = .error ⟨"42804",none⟩ ↔
      multi = true ∧ fs.length ≠ vs.length := by
  simp [assign,(transfer_iff ..).mp h]

structure Trace where
  completed : List (Bool × Row)
  failure : Option Failure

def run (multi : Bool) (fields : List Field) : List Query → Trace
  | [] => ⟨[],none⟩
  | q::qs =>
    match assign multi fields q with
    | .error e => ⟨[],some e⟩
    | .ok row =>
      let rest := run multi fields qs
      ⟨(q.found,row)::rest.completed,rest.failure⟩

theorem all_done (multi fs qs) :
    (run multi fs qs).failure = none ↔
      ∀ q ∈ qs, ∃ row, assign multi fs q = .ok row := by
  induction qs with
  | nil => simp [run]
  | cons q qs ih =>
    cases h : assign multi fs q <;> simp [run,h,ih]

theorem first_failure (multi fs qs q tail bad)
    (previous : ∀ a ∈ qs, ∃ row, assign multi fs a = .ok row)
    (failure : assign multi fs q = .error bad) :
    let trace := run multi fs (qs ++ q::tail)
    trace.failure = some bad ∧ trace.completed.length = qs.length := by
  induction qs with
  | nil => simp [run,failure]
  | cons a qs ih =>
    obtain ⟨row,ok⟩ := previous a (by simp)
    have prior := ih (fun x mem => previous x (by simp [mem]))
    simp [run,ok,prior]

private def literal? : Advanced.Expr → Option (Option String)
  | .null => some none
  | .literal (.text s) => do
    guard (s.utf8ByteSize ≤ 4096 && !s.contains '\u0000')
    return some s
  | .literal (.bool b) => some (some (toString b))
  | .literal (.int n) => do
    guard (n < 2^63)
    return some (toString n)
  | .unary .neg (.literal (.int n)) => do
    guard (n ≤ 2^63)
    return some (toString (-(n:Int)))
  | _ => none

private def matchesRow? : Option Advanced.Expr → Option Bool
  | none => some true
  | some .null => some false
  | some (.literal (.bool b)) => some b
  | _ => none

private def statements? (name : Name) : Nat → PLProgram → Option (List Query)
  | 0,_ => none
  | _+1,.done => some []
  | fuel+1,.raiseMessage .notice message [] rest => do
    guard (!message.contains '%' && !message.contains '\u0000')
    statements? name fuel rest
  | fuel+1,.selectInto values strict [target] predicate rest => do
    guard (target == name && !values.isEmpty && values.length ≤ 128)
    let q : Query := ⟨← values.mapM literal?,strict,← matchesRow? predicate⟩
    return q :: (← statements? name fuel rest)
  | _,_ => none

structure Target where
  schema : Option Name
  name : Name

def program? (block : PLProgram) : Option (Target × List Query) := do
  let .declared [decl] body .done := block | none
  let (n,ns,t) ← match decl with
    | .scalar ⟨n,⟨.named ns t,[]⟩,false,false,none⟩ | .rowType n ns t => some (n,ns,t)
    | _ => none
  guard (TableNamespace.idOK n && n != "found" && !n.startsWith "$" &&
    TableNamespace.idOK t && ns.all TableNamespace.idOK &&
    InitialCatalog.hasType? none t == some false)
  let queries ← statements? n 33 body
  guard (!queries.isEmpty)
  return (⟨ns,t⟩,queries)

private def kind? : Nat → Int → Option Kind
  | 16,-1 => some .boolean
  | 20,-1 => some (.integer 64)
  | 21,-1 => some (.integer 16)
  | 23,-1 => some (.integer 32)
  | 25,-1 | 1042,-1 | 1043,-1 => some .string
  | oid,mod => do
    guard ((oid == 1042 || oid == 1043) && mod ≥ 5 && mod ≤ 4100)
    return .bounded (oid == 1042) (mod.toNat - 4)

structure Layout where
  physical : Bool
  strict : Bool
  fields : List Field

def live (slots : List (Option Field)) := slots.filterMap id

/-- Deleting a dropped position leaves both assignments and failure
locations unchanged when the live fields retain their original numbers. -/
theorem skip_dropped (before after : List (Option Field)) (multi : Bool) (qs : List Query) :
    run multi (live (before ++ none::after)) qs =
      run multi (live (before ++ after)) qs := by
  simp [live]

/-- Dropped slots require explicit attisdropped metadata and the actual
zero OID. Reject truncated, contradictory or incomplete descriptors. -/
def physical? (source : String) (target : Target) : Option Layout := do
  guard (target.schema.all (· == "public"))
  let doc ← (Json.parse source).toOption
  let binding ← (doc.getObjVal? "plpgsqlLocalBinding").toOption
  let oids ← (binding.getObjValAs? (List Nat) "attributeOids").toOption
  let mods ← (binding.getObjValAs? (List Int) "typmods").toOption
  let strict ← (binding.getObjValAs? Bool "strictMultiAssignment").toOption
  guard (oids.length == mods.length && oids.length ≤ 1600)
  let dropped := oids.map (· == 0)
  let extra := if dropped.contains true then [("dropped",toJson dropped)] else []
  let exactBinding := Json.mkObj ([("schema",Json.str "public"),("name",toJson target.name),
    ("attributeOids",toJson oids),("typmods",toJson mods),("strictMultiAssignment",toJson strict)] ++ extra)
  guard (doc == Json.mkObj [("tables",Json.arr #[]),("plpgsqlLocalBinding",exactBinding)])
  let mut slots : Array (Option Field) := #[]
  for ((oid,mod),i) in (oids.zip mods).zipIdx do
    if oid == 0 then
      -- DROP clears atttypid but can retain a previous type modifier.
      guard (mod ≥ -2147483648 && mod ≤ 2147483647)
      slots := slots.push none
    else slots := slots.push (some (Field.mk (i+1) (← kind? oid mod)))
  let fields := live slots.toList
  guard (!fields.isEmpty)
  return ⟨true,strict,fields⟩

private def logicalKind? : ScalarType → Option Kind
  | .bool => some .boolean
  | .int64 => some (.integer 64)
  | .smallInt => some (.integer 16)
  | .int32 => some (.integer 32)
  | .text | .varchar [] => some .string
  | .char [n] => if n > 0 && n ≤ 4096 then some (.bounded true n) else none
  | .varchar [n] => if n > 0 && n ≤ 4096 then some (.bounded false n) else none
  | _ => none

/-- Catalogs omit dropped fields. Resolve the same unambiguous descriptor
as the declaration checker and report positions among its live attributes. -/
def logical? (source : String) (ctx : Context) (target : Target) : Option Layout := do
  let obj ← (Json.parse source >>= Json.getObj?).toOption
  guard (obj.toList.all (fun (k,_) =>
    ["tables","plpgsqlCompositeTypes","plpgsqlStrictMultiAssignment"].contains k))
  let cols ← ctx.compositeRow? target.schema target.name
  guard (!cols.isEmpty && cols.length ≤ 1600 && (cols.map (·.name)).Nodup)
  let fields ← cols.zipIdx.mapM fun (col,i) => do
    return Field.mk (i+1) (← logicalKind? col.type.base)
  return ⟨false,ctx.strictMultiAssignment,fields⟩

def layout? (source : String) (ctx : Context) (target : Target) :=
  if ctx.catalog.isEmpty && ctx.compositeTypes.isEmpty then physical? source target
  else logical? source ctx target

structure Certificate (source : String) (ctx : Context) (block : PLProgram) where
  target : Target
  queries : List Query
  read : program? block = some (target,queries)
  layout : Layout
  bound : layout? source ctx target = some layout

def check? (source : String) (ctx : Context) (block : PLProgram) :
    Option (Certificate source ctx block) := do
  let ⟨⟨target,qs⟩,read⟩ ← (program? block).attach
  let ⟨layout,bound⟩ ← (layout? source ctx target).attach
  return ⟨target,qs,read,layout,bound⟩

def Certificate.trace (c : Certificate source ctx block) := run c.layout.strict c.layout.fields c.queries

def Certificate.issue (c : Certificate source ctx block) : Option Diagnostic := do
  let bad ← c.trace.failure
  let message := match bad.state with
    | "P0002" => "INTO STRICT requires a row"
    | "42804" => "The query width differs from the number of live target attributes"
    | _ => "Conversion into the supplied composite attribute failed"
  return ⟨"postgresql." ++ bad.state,message⟩

def Certificate.report (c : Certificate source ctx block) : Json :=
  let t := c.trace
  Json.mkObj [("type",toJson c.target.name),("strictMultiAssignment",toJson c.layout.strict),
    ("numbering",toJson (if c.layout.physical then "physical" else "live")),
    ("liveAttributes",toJson (c.layout.fields.map Field.number)),
    ("assignments",toJson (t.completed.map fun (found,row) =>
      Json.mkObj [("found",toJson found),("values",toJson row)])),
    ("failedWrite",toJson (t.failure.map fun _ => t.completed.length+1)),
    ("failedAttribute",toJson (t.failure.bind Failure.slot)),("sqlstate",toJson (t.failure.map Failure.state))]

def conditions := [
  "The inline block compiled with the supplied visible composite and strict_multi_assignment error setting. Catalogs list the live fields in order. A physical binding describes a public composite and marks every dropped slot with a zero OID. Fields use built-in types without domain checks.",
  "PostgreSQL 16.15 uses UTF-8 and stock input functions, assignment casts and PL/pgSQL settings. No interfering hooks, privilege or resource errors. Notice delivery succeeds."]

end SQLean.PLpgSQL.CompositeInto
