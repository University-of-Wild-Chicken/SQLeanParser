import SQLean.InitialCatalog.Creation
import SQLean.PostgresScript.PLDefinition

/-! A missing type in the first declaration stops the inline handler before
any initializer or statement can run. The body may have a separate contract
in a catalog in which the type is present. -/
namespace SQLean.PLpgSQL.InitialInlineType
open Advanced LanguageRoutineContract PostgresScript.PLDefinition
open Lean (Json toJson)

structure Site where
  localName : Name
  typeName : Name
  hasInitializer : Bool
  deriving DecidableEq

def Site.written (x : Site) : DataType := ⟨.named none x.typeName,[]⟩

/-- No preceding declarations, directives, aliases or modifier lookups. -/
def first? : PLProgram → Option Site
  | .declared (.scalar ⟨n,⟨.named none t,[]⟩,false,false,init⟩ :: _) _ .done =>
    some ⟨n,t,init.isSome⟩
  | _ => none

structure Refusal (source : String) (p : PLProgram) where
  stored : String
  extracted : inlinePLSource? source = some stored
  block : PLProgram
  parsed : parsePLBlock stored = .ok block
  site : Site
  outer : first? p = some site
  inner : first? block = some site
  state : State
  initial : InitialCatalog.initialRoutineState [] = some state
  access : InlineAccess (some state)
  path : state.searchPath = ["pg_catalog","public"]
  closed : state.closedTypes = true
  inventory : state.types.map (·.name) = InitialCatalog.catalogNames
  spelling : ConversionContract.nameOk site.typeName = true
  absent : site.typeName ∉ InitialCatalog.catalogNames
  compiler : typeOid state site.written [2249,2278,2287] = .error (.sql "42704")
  parts : SourceBlock
  operands : sourceBlock? stored = some parts
  unbound : bindLocals? stored (inlineContext (some state)) (peel block).1 parts.declarations = none

/-- The stock name inventory rules out every binding for this name,
independently of OIDs, type categories or per-type privileges. -/
theorem Refusal.noBinding (r : Refusal source p) (t : TypeBinding) (h : t ∈ r.state.types) :
    t.name ≠ r.site.typeName := by
  intro eq
  have member : r.site.typeName ∈ r.state.types.map (·.name) := List.mem_map.mpr ⟨t,h,eq⟩
  exact r.absent (r.inventory ▸ member)

/-- Ordinary lookup and the declaration compiler (which permits additional
pseudo-types) agree. The former follows from closed name absence alone. -/
theorem Refusal.lookup (r : Refusal source p) :
    typeOid r.state r.site.written = .error (.sql "42704") := by
  apply typeOid_absent (ns := none) (n := r.site.typeName) rfl rfl r.closed r.spelling
  have clear (ns : Name) :
      r.state.types.find? (fun t => t.schema == ns && t.name == r.site.typeName) = none := by
    rw [List.find?_eq_none]
    intro t member
    simp [r.noBinding t member]
  simp [r.path,List.findSome?,clear]

/-- A successful inline derivation must bind the very same stored declarations.
This is an exclusion of the positive compilation relation, independent of
the diagnostic produced by the command-line checker. -/
theorem Refusal.noCompilation (r : Refusal source p) :
    ¬ Nonempty (CompiledBlock r.stored p (inlineContext (some r.state))) := by
  rintro ⟨c⟩
  have h := c.scope
  rw [Except.ok.inj (c.parsed.symm.trans r.parsed),
      Option.some.inj (c.operands.symm.trans r.operands),r.unbound] at h
  contradiction

private def requireProof (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

def certify? (source : String) (p : PLProgram) : Option (Refusal source p) := do
  let ⟨site,outer⟩ ← (first? p).attach
  let ⟨spelling⟩ ← requireProof (ConversionContract.nameOk site.typeName = true)
  let ⟨absent⟩ ← requireProof (site.typeName ∉ InitialCatalog.catalogNames)
  let ⟨stored,extracted⟩ ← (inlinePLSource? source).attach
  let ⟨state,initial⟩ ← (InitialCatalog.initialRoutineState []).attach
  let ⟨path⟩ ← requireProof (state.searchPath = ["pg_catalog","public"])
  let ⟨closed⟩ ← requireProof (state.closedTypes = true)
  let ⟨inventory⟩ ← requireProof (state.types.map (·.name) = InitialCatalog.catalogNames)
  let .ok ⟨access⟩ := checkPLAccess (some state) | none
  match parsed : parsePLBlock stored, operands : sourceBlock? stored with
  | .ok block, some parts =>
    let ⟨inner⟩ ← requireProof (first? block = some site)
    match compiler : typeOid state site.written [2249,2278,2287],
        scope : bindLocals? stored (inlineContext (some state)) (peel block).1 parts.declarations with
    | .error (.sql "42704"), none =>
      return ⟨stored,extracted,block,parsed,site,outer,inner,state,initial,access,
        path,closed,inventory,spelling,absent,compiler,parts,operands,scope⟩
    | _, _ => none
  | _, _ => none

def Refusal.report (r : Refusal source p) : Json :=
  Json.mkObj [("kind","missing-local-type"),("stage","plpgsql-inline-compilation"),
    ("sqlstate","42704"),("position",toJson 1),("variable",toJson r.site.localName),
    ("type",toJson r.site.typeName),("initializer",toJson r.site.hasInitializer),
    ("searchPath",toJson r.state.searchPath),("entry","unreachable")]

end SQLean.PLpgSQL.InitialInlineType
