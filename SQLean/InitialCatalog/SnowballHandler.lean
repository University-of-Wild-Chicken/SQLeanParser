import SQLean.InitialCatalog.Creation
import SQLean.LanguageRoutineContract.Json

/-! The stock Snowball entry points already have rows in pg_catalog.
With the default search path an independent CREATE FUNCTION writes a
different identity in public. The C validator checks the link, while the
profile also requires the stock argument and result OIDs for that symbol. -/
namespace SQLean.InitialCatalog.SnowballHandler

open Advanced LanguageRoutineContract

inductive Handler where
  | init
  | lexize

def Handler.symbol : Handler → String
  | .init => "dsnowball_init"
  | .lexize => "dsnowball_lexize"

def Handler.inputs : Handler → List Nat
  | .init => [2281]
  | .lexize => [2281,2281,2281,2281]

private def library : Library :=
  ⟨"$libdir/dict_snowball",[Handler.init.symbol,Handler.lexize.symbol],[]⟩

private def stock : List Identity :=
  [Handler.init, Handler.lexize].map fun h => ⟨"pg_catalog",h.symbol,h.inputs⟩

def Handler.projection (h : Handler) (name : Name) : ProcRow :=
  {schema := "public", name, args := h.inputs, owner := "sqlean_test", kind := "f",
   language := 13, result := 2281, setResult := false, strict := true,
   source := h.symbol, binary := some library.spelling}

/-- Close only names with known overloads. Renaming the SQL function
does not rename its C entry point. -/
private def inventory? (name : Name) : Option State := do
  guard (ConversionContract.nameOk name && !name.startsWith "_pg_" &&
    (!routineNames.contains name || stock.any (·.name == name)))
  let s ← initialRoutineState [name]
  return {s with languages := ⟨"c",13,false,true,2247,0⟩ :: s.languages
                 existing := stock.filter (·.name == name)
                 libraries := [library], freshShellTypes := true}

private def internalType : DataType → Bool
  | ⟨.named ns "internal",[]⟩ => ns.all (· == "pg_catalog")
  | _ => false

/-- Require an explicit two-string AS clause. Only its second operand
selects the handler, independently of the target name and quoting. -/
private def handler? (d : RoutineDeclaration) : Option Handler := do
  let [⟨file,some symbol⟩] := d.sources | none
  guard (file == library.spelling && d.schema.all (· == "public") && !d.replace &&
    d.clauses.length == 3 && d.languages == ["c"] && d.properties == [.strict true] &&
    d.typeColumns.isEmpty && d.writtenTypes.isEmpty && d.defaults.isEmpty && d.parsedBody.isNone)
  let .scalar result := d.result | none
  guard (internalType result && d.arguments.all fun a =>
    a.mode == .input && a.name.isNone && internalType a.type)
  [Handler.init, Handler.lexize].find? fun h =>
    h.symbol == symbol && h.inputs.length == d.arguments.length

structure Certificate (d : RoutineDeclaration) where
  handler : Handler
  shape : handler? d = some handler
  state : State
  inventory : inventory? d.name = some state
  registration : Registered (some state) d
  exactRow : registration.certificate.row = handler.projection d.name

def check? (d : RoutineDeclaration) : Option (Certificate d) := do
  let ⟨h,shape⟩ ← (handler? d).attach
  let ⟨s,inventory⟩ ← (inventory? d.name).attach
  let registration ← (LanguageRoutineContract.check (some s) d [] 1024).toOption
  if exactRow : registration.certificate.row = h.projection d.name then
    return ⟨h,shape,s,inventory,registration,exactRow⟩
  none

def Certificate.row (c : Certificate d) := c.registration.certificate.row

theorem Certificate.unique (a b : Certificate d) : a.row = b.row := by
  have same : a.handler = b.handler := Option.some.inj (a.shape.symm.trans b.shape)
  unfold row
  rw [a.exactRow,b.exactRow,same]

theorem Certificate.freshPublic (c : Certificate d) :
    c.row.schema = "public" ∧ c.state.existing.contains c.row.toIdentity = false := by
  constructor
  · rw [row,c.exactRow]
    rfl
  · rw [show c.state = c.registration.before from Option.some.inj c.registration.supplied]
    exact c.registration.certificate.fresh

def Certificate.issue (_ : Certificate d) : Option String := none

def Certificate.json (c : Certificate d) : Lean.Json := c.row.reportJson

def Certificate.conditions (_ : Certificate d) : List String :=
  creationConditions ++ [
    "Create the function independently in public. The two original Snowball functions remain in pg_catalog. No concurrent DDL or hooks interfere.",
    "PostgreSQL 16.15 provides language C (OID 13), validator 2247 and its compatible $libdir/dict_snowball library with both stock V1 entry points and their dependencies. The certificate covers registration only."]

end SQLean.InitialCatalog.SnowballHandler
