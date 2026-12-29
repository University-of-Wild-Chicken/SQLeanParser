import SQLean.InitialCatalog.Creation
import SQLean.LanguageRoutineContract.Json

/-! Independent registration of INTERNAL functions after initdb. The SQL
name can differ from the internal link name. In particular, a declaration
with the same name and input types as a pinned pg_catalog function creates
a new public overload under the default search path. -/
namespace SQLean.InitialCatalog.InternalCreation
open Advanced LanguageRoutineContract

structure Builtin where
  name : Name
  symbol : Name
  inputs : List Nat
  result : Nat
  setResult : Bool
  layout : Option ParameterLayout

private def builtin (name : Name) (inputs : List Nat) (result : Nat) (setResult : Bool := false)
    (layout : Option ParameterLayout := none) (symbol : Name := name) : Builtin :=
  ⟨name,symbol,inputs,result,setResult,layout⟩

private def slotChanges (name : Name) (data : Nat) : Builtin :=
  builtin name [19,3220,23,1009] 2249 true
    (some ⟨[19,3220,23,1009,3220,28,data],["i","i","i","v","o","o","o"],25⟩)

private def jsonPath (suffix : String) : List Builtin :=
  let path := fun name => "jsonb_path_" ++ name ++ suffix
  let inputs := [3802,4072,3802,16]
  [builtin (path "exists") inputs 16, builtin (path "match") inputs 16,
   builtin (path "query") inputs 3802 true, builtin (path "query_array") inputs 3802,
   builtin (path "query_first") inputs 3802]

/-- Complete pg_catalog overloads of these SQL names. The layout preserves
all input and output OIDs, parameter modes and the variadic element OID. -/
def stock : List Builtin :=
  [builtin "random_normal" [701,701] 701 (symbol := "drandom_normal"),
   builtin "pg_backup_start" [25,16] 3220,
   builtin "pg_backup_stop" [16] 2249 false (some ⟨[16,3220,25,25],["i","o","o","o"],0⟩),
   builtin "pg_promote" [16,23] 16,
   builtin "pg_terminate_backend" [23,20] 16,
   builtin "json_populate_record" [2283,114,16] 2283,
   builtin "json_populate_recordset" [2283,114,16] 2283 true,
   slotChanges "pg_logical_slot_get_changes" 25,
   slotChanges "pg_logical_slot_peek_changes" 25,
   slotChanges "pg_logical_slot_get_binary_changes" 17,
   slotChanges "pg_logical_slot_peek_binary_changes" 17,
   builtin "pg_create_physical_replication_slot" [19,16,16] 2249 false
     (some ⟨[19,16,16,19,3220],["i","i","i","o","o"],0⟩),
   builtin "pg_create_logical_replication_slot" [19,19,16,16] 2249 false
     (some ⟨[19,19,16,16,19,3220],["i","i","i","i","o","o"],0⟩),
   builtin "make_interval" [23,23,23,23,23,23,701] 1186,
   builtin "jsonb_set" [3802,1009,3802,16] 3802,
   builtin "jsonb_set_lax" [3802,1009,3802,16,25] 3802,
   builtin "parse_ident" [25,16] 1009,
   builtin "jsonb_insert" [3802,1009,3802,16] 3802,
   builtin "normalize" [25,25] 25 (symbol := "unicode_normalize_func"),
   builtin "is_normalized" [25,25] 16 (symbol := "unicode_is_normalized")] ++
  jsonPath "" ++ jsonPath "_tz"

private def inventory? (d : RoutineDeclaration) : Option State := do
  guard (d.languages == ["internal"] && d.schema.all (· == "public") &&
    (d.result matches .scalar _ | .setOf _ | .inferredOutput))
  guard (ConversionContract.nameOk d.name && !d.name.startsWith "_pg_" &&
    (!routineNames.contains d.name || stock.any (·.name == d.name)))
  guard (d.clauses.all fun
    | .language _ | .source _ | .property (.volatility _) | .property (.strict _)
    | .property (.parallelSafety _) | .property (.cost _) | .property (.rows _) => true
    | _ => false)
  let state ← initialRoutineState [d.name]
  return {state with
    languages := ⟨"internal",12,false,true,2246,0⟩ :: state.languages
    existing := stock.map fun b => ⟨"pg_catalog",b.name,b.inputs⟩
    internalSymbols := stock.map Builtin.symbol
    freshShellTypes := true}

/-- The internal validator looks up the link alone. This profile additionally
requires exactly the stock input, result, set and parameter layout. -/
def matchesBuiltin (row : ProcRow) : Bool :=
  row.language == 12 && row.binary.isNone && row.kind == "f" && stock.any fun b =>
    row.source == b.symbol && row.args == b.inputs && row.result == b.result &&
      row.setResult == b.setResult && row.parameterLayout == b.layout

structure Certificate (d : RoutineDeclaration) where
  state : State
  inventory : inventory? d = some state
  registration : Registered (some state) d
  checked : check (some state) d [] 1024 = .ok registration
  freshSchema : registration.certificate.row.schema = "public"
  linked : matchesBuiltin registration.certificate.row = true
  inputs : List InputDefault
  defaultsChecked : internalDefaults? state d = some inputs

def check? (d : RoutineDeclaration) : Option (Certificate d) := do
  let ⟨s,bound⟩ ← (inventory? d).attach
  let ⟨values,typed⟩ ← (internalDefaults? s d).attach
  match ok : check (some s) d [] 1024 with
  | .error _ => none
  | .ok r =>
    if fresh : r.certificate.row.schema = "public" then
      if linked : matchesBuiltin r.certificate.row = true then
        return ⟨s,bound,r,ok,fresh,linked,values,typed⟩
    none

def Certificate.row (c : Certificate d) := c.registration.certificate.row

theorem Certificate.unique (a b : Certificate d) : a.row = b.row ∧ a.inputs = b.inputs := by
  rcases a with ⟨s,x,r,h,_,_,ds,p⟩
  rcases b with ⟨s',y,r',h',_,_,ds',p'⟩
  have same : s = s' := Option.some.inj (x.symm.trans y)
  subst s'
  have equal : r = r' := Except.ok.inj (h.symm.trans h')
  subst r'
  exact ⟨rfl,Option.some.inj (p.symm.trans p')⟩

theorem Certificate.freshPublic (c : Certificate d) :
    c.row.schema = "public" ∧ c.state.existing.contains c.row.toIdentity = false := by
  refine ⟨c.freshSchema,?_⟩
  rw [show c.state = c.registration.before from Option.some.inj c.registration.supplied]
  exact c.registration.certificate.fresh

def Certificate.json (c : Certificate d) : Lean.Json := c.row.reportJson

def Certificate.defaults (c : Certificate d) : Lean.Json :=
  .arr (c.inputs.toArray.map fun item => Lean.Json.mkObj [
    ("position",Lean.toJson item.position),("typeOid",Lean.toJson item.typeOid),
    ("value",Lean.toJson item.value)])

def Certificate.conditions (_ : Certificate d) : List String :=
  creationConditions ++ [
    "Independent creation in public. The stock internal functions, validator 2246, assignment casts and input functions match PostgreSQL 16.15. No hooks or concurrent DDL intervene.",
    "Default positions count all declared arguments from one. Values show the literals before coercion. Registration and the declared layout are covered. Calling the internal function is outside this check."]

end SQLean.InitialCatalog.InternalCreation
