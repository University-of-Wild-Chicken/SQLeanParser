import SQLean.InitialCatalog.Creation

/-! Resolution of a DROP signature on the initial search path. Resolve the
input types, including typmods, before looking up the target namespace.
An unknown name in a partial inventory cannot discharge this judgment. -/
namespace SQLean.InitialCatalog.RoutineLookup
open Advanced
open ConversionContract (Lookup)

def inputOid (arg : RoutineTargetArg) : Lookup Nat := do
  let (ref,mods) ← match arg.type with
    | .named ref => pure (ref, ConversionContract.modifierExprs ref.base)
    | .modified ref ms [] => pure (ref, ms)
    | _ => throw .outside
  let t := ref.lookupType
  let some (ns,n) := ConversionContract.typeName t.name.scalarBase | throw .outside
  unless TableNamespace.idOK n && ns.all TableNamespace.idOK do throw .outside
  if ns.any (fun s => unknownSchema s || s == "pg_temp") then throw (.sql "3F000")
  unless ns.all (fun s => s == "public" || s == "pg_catalog") do throw .outside
  if ns == some "public" then throw (.sql "42704")
  let some ty := creationTypes.find? (·.name == n) | throw (.sql "42704")
  ConversionContract.checkTypeModifiers (some "pg_catalog") n "b" mods
  if !t.name.isArray then return ty.oid
  let some oid := ty.arrayOid | throw (.sql "42704")
  return oid

/-- In a fresh database there is no backend-local temporary schema yet.
A routine in public or pg_catalog cannot be found by an unrelated qualifier. -/
def namespaceOf (path : List Name) : Lookup (Option Name × Name) := do
  unless path.all TableNamespace.idOK do throw .outside
  match path with
  | [name] => return (none,name)
  | [s,name] =>
    if unknownSchema s || s == "pg_temp" then throw (.sql "3F000")
    unless s == "public" || s == "pg_catalog" do throw .outside
    return (some s,name)
  | _ => throw .outside

/-- All pg_catalog.abs overloads. Object addresses use exactly the
stored input OID, independently of expression-context implicit casts. -/
def absOid : List Nat → Option Nat
  | [oid] => [(700,1394),(701,1395),(20,1396),(23,1397),(21,1398),(1700,1705)].lookup oid
  | _ => none

theorem abs_unary {ids : List Nat} {id : Nat} (found : absOid ids = some id) :
    ids.length = 1 := by
  unfold absOid at found
  split at found <;> simp_all

/-- SQL identity ignores OUT-only arguments. A written empty signature
is distinct from an omitted signature, which admits all arities. -/
def missing (target : RoutineTarget) : Lookup Unit := do
  unless target.indirection.isEmpty do throw .outside
  let inputs := (target.arguments.getD []).filter (·.mode != .output)
  if inputs.length > 100 then throw (.sql "54023")
  let ids ← inputs.mapM inputOid
  let (ns,name) ← namespaceOf target.path
  if ns == some "public" || !routineNames.contains name then return
  -- The sole concat entry is VARIADIC "any". DROP uses stored OIDs,
  -- without the variadic expansion that an expression call can request.
  if name == "concat" && target.arguments.isSome && ids != [2276] then return
  if name == "abs" && target.arguments.isSome && (absOid ids).isNone &&
      inputs.all (fun a => a.mode == .input || a.mode == .unspecified) then return
  throw .outside

def failure (target : RoutineTarget) : Option String :=
  match missing target with
  | .ok () => some "42883"
  | .error (.sql code) => some code
  | .error .outside => none

def skippable (target : RoutineTarget) : Bool :=
  (failure target).any (fun state => ["42883","42704","3F000"].contains state)

theorem no_skip_of_unresolved (t : RoutineTarget) (h : missing t = .error .outside) :
    skippable t = false := by simp [skippable, failure, h]

end SQLean.InitialCatalog.RoutineLookup
