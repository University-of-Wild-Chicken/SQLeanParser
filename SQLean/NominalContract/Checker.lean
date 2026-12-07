import SQLean.NominalContract.Spec
import SQLean.SelectContract.ExpressionChecker
import Lean.Data.Json

namespace SQLean.NominalContract
open Advanced SelectContract

/-- Without quotes, whitespace separating two non-dot chunks of a regclass
name is invalid to SplitIdentifierString. PostgreSQL does not treat text in
an input literal as SQL comments. Numeric OIDs and other names stay open. -/
private def separatedChunks (value : String) : Bool :=
  if value.contains '"' then false else
    let tokens := (value.toList.map (fun c => if c.isWhitespace then ' ' else c) |> String.ofList).splitOn " "
    let chunks := tokens.filter (!·.isEmpty)
    (chunks.zip (chunks.drop 1)).any (fun (a,b) => !a.endsWith "." && !b.startsWith ".")

private def literalFailure (base : Base) (value : String) : Failure :=
  match base with
  | .enumeration _ => invalid "enum_label" "The literal is absent from the enum's declared labels"
  | .regclass => if separatedChunks value then invalid "regclass_name" "Malformed unquoted relation identifier"
    else unsupported "regclass_lookup" "This relation name or OID requires additional catalog or input rules"

private def checkAtom (s : Snapshot) (params : SelectContract.ParameterEnv) : (t : Target) → (e : Advanced.Expr) →
    Except Failure {nullable // AtomValid s params t e nullable}
  | ⟨base,false⟩, .literal (.text v) => do
    if h : literalOK s base v then return ⟨false, .literal h⟩
    else throw (literalFailure base v)
  | _, .null => do return ⟨true, .null⟩
  | t, .parameter (.numbered i) => do
    if positive : 0 < i then
      match h : params.find? (·.index == i) with
      | some b =>
        if fits : bindingFits s b.type t then return ⟨_, .parameter positive h fits⟩
        else throw (unsupported "catalog_cast_input" "The parameter type needs another cast rule")
      | none => throw (invalid "parameter_binding" "Missing declared parameter")
    else throw (invalid "parameter_binding" "Parameter numbers start at one")
  | _, _ => throw (unsupported "catalog_cast_input" "The cast input needs another scalar or array rule")

private def checkElements (s : Snapshot) (params : SelectContract.ParameterEnv) (base : Base) :
    (es : List Advanced.Expr) → Except Failure (PLift (∀ e ∈ es, ∃ n, AtomValid s params ⟨base,false⟩ e n))
  | [] => pure ⟨by simp⟩
  | e :: es => do
    let val ← checkAtom s params ⟨base,false⟩ e
    let tail ← checkElements s params base es
    return ⟨by
      intro x mem
      cases List.mem_cons.mp mem with
      | inl same => exact same ▸ ⟨val.val, val.property⟩
      | inr later => exact tail.down x later⟩

private def checkInput (s : Snapshot) (params : SelectContract.ParameterEnv) : (t : Target) → (e : Advanced.Expr) →
    Except Failure {nullable // InputValid s params t e nullable}
  | ⟨base,true⟩, .array es => do return ⟨false, .array (← checkElements s params base es).down⟩
  | t, e => do
    let atom ← checkAtom s params t e
    return ⟨atom.val, .atom atom.property⟩

private def checkItems (s : Snapshot) (params : SelectContract.ParameterEnv) :
    (items : List Advanced.SelectItem) → Except Failure {out // ItemsValid s params items out}
  | [] => pure ⟨[], .nil⟩
  | .expression (.cast e t) _ :: more => do
    match resolved : resolve s t with
    | none => throw (unsupported "catalog_type" "The supplied catalog does not resolve this type reference")
    | some target =>
      let checked ← checkInput s params target e
      let tail ← checkItems s params more
      return ⟨_, .cons resolved checked.property tail.property⟩
  | _ => throw (unsupported "catalog_projection" "This projection needs additional catalog-aware expression rules")

def check (s : Snapshot) (params : SelectContract.ParameterEnv) (q : Advanced.Query) (fuel : Nat := 1024) :
    Except Failure (Certificate s params q) := do
  if fuel == 0 then throw exhausted
  if env : WellFormed s then
    if bindings : ParametersWellFormed params then
      match shape : projection? q with
      | some (first :: rest) =>
        let result ← checkItems s params (first :: rest)
        return ⟨result.val, env, bindings, _, shape, by simp, result.property⟩
      | _ => throw (unsupported "catalog_projection" "Expected a nonempty source-free projection")
    else throw (invalid "parameter_environment" "Invalid parameter declaration")
  else throw (invalid "type_catalog" "Invalid type catalog, search path, or labels")

private def readIdentity (j : Lean.Json) : Except String Identity := do
  return ⟨← (← j.getObjVal? "schema").getStr?, ← (← j.getObjVal? "name").getStr?⟩

def decode? (source : String) : Except String (Option Snapshot) := do
  let json ← Lean.Json.parse source
  let obj ← json.getObj?
  let some j := obj.get? "typeCatalog" | return none
  let path ← (← j.getObjVal? "searchPath").getArr?
  let enums ← (← j.getObjVal? "enums").getArr?
  let relations ← (← j.getObjVal? "relations").getArr?
  let names ← path.toList.mapM (·.getStr?)
  let defs ← enums.toList.mapM fun e => do
    let labels ← (← e.getObjVal? "labels").getArr?
    return (⟨← readIdentity e, ← labels.toList.mapM (·.getStr?)⟩ : EnumType)
  let others ← match (← j.getObj?).get? "otherTypes" with
    | some values => (← values.getArr?).toList.mapM readIdentity
    | none => pure []
  let closed ← match (← j.getObj?).get? "closedNamespaces" with
    | some values => (← values.getArr?).toList.mapM (·.getStr?)
    | none => pure []
  let creation ← ((← j.getObj?).get? "creationSchema").mapM (·.getStr?)
  let db ← ((← j.getObj?).get? "database").mapM (·.getStr?)
  return some ⟨names, defs, ← relations.toList.mapM readIdentity, others, closed, creation, db⟩

def Column.toJson (column : Column) : Lean.Json :=
  let id := column.type.base.identity
  let quoteId := fun (n : String) => "\"" ++ n.replace "\"" "\"\"" ++ "\""
  let typeName := quoteId id.schema ++ "." ++ quoteId id.name ++ (if column.type.array then "[]" else "")
  Lean.Json.mkObj [("name", Lean.toJson column.name), ("type", Lean.toJson typeName), ("nullable", Lean.toJson column.nullable),
    ("typeIdentity", Lean.Json.mkObj [("schema", Lean.toJson id.schema), ("name", Lean.toJson id.name),
      ("array", Lean.toJson column.type.array)])]

def reportConditions := ["The snapshot gives the effective PostgreSQL type and relation lookup path, complete labels for registered enums, and all type and relation objects that could shadow a referenced name. Dynamic parameter contents and execution-time input conversions are external."]

end SQLean.NominalContract
