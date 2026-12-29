import SQLean.CallContract.Signature
import SQLean.SelectContract.Checker

namespace SQLean.CallContract
open Advanced SelectContract

private def rankedCall (reg : Registry) (cmd : ProcedureCall) (inputs : List ScalarInput)
    (fallback : Failure) : Except Failure { r // Binding reg cmd inputs r } := do
  match h : rank reg cmd inputs with
  | .selected r => return ⟨r,.ranked h⟩
  | .absent => throw (invalid "postgresql.42883" "No procedure accepts the given argument types")
  | .ambiguous => throw (invalid "postgresql.42725" "More than one procedure remains after overload ranking")
  | .badInput code => throw (invalid ("postgresql." ++ code) "An unknown string failed its selected input conversion")
  | .outside =>
    -- A procedure-only ranking cannot decide a function-only registry.
    -- When all visible scalar signatures were checked against stock
    -- implicit casts and none matched, lookup fails before the kind check.
    match rankScalar reg cmd inputs with
    | .absent => throw (invalid "postgresql.42883" "No routine accepts the given argument types")
    | _ => throw fallback

private def bindCall (reg : Registry) (cmd : ProcedureCall) (inputs : List ScalarInput) :
    Except Failure { r // Binding reg cmd inputs r } := do
  if hasNames : cmd.namedArguments ≠ [] then
    let .isTrue ordered := (inferInstance : Decidable (namesInOrder cmd = true)) |
      throw (invalid "postgresql.42601" "Named arguments must be unique and follow positional arguments")
    match visible : visibleNamed reg cmd with
    | [] => throw (invalid "postgresql.42883" "No visible routine has this name")
    | [r] =>
      if plain : cmd.variadic = false ∧ r.arguments.any (·.mode == .variadic) = false then
        match positions : namedPositions? r cmd with
        | none => throw (invalid "postgresql.42883" "No routine matches the supplied parameter names and positions")
        | some slots =>
          if coerce : namedCoercions r slots inputs then return ⟨r,.named hasNames ordered visible plain positions coerce⟩
          return ← rankedCall reg cmd inputs (unsupported "call_coercion" "Named arguments require additional input conversion rules")
      else return ← rankedCall reg cmd inputs (unsupported "call_named_variadic" "Named variadic calls require array argument binding")
    | _ => return ← rankedCall reg cmd inputs (unsupported "call_named_overload" "Multiple visible routines need named-argument overload ranking")
  if fixed : fixedCall reg cmd then
    match hit : (candidates reg cmd).filter (exact inputs) with
    | [r] => return ⟨r, .exactMatch fixed hit⟩
    | _ =>
      match found : candidates reg cmd with
      | [] => throw (invalid "call_missing" "No visible routine has the requested name and arity")
      | [r] =>
        if cast : accepts inputs r = true then return ⟨r, .sole fixed found cast⟩
        else rankedCall reg cmd inputs (unsupported "call_coercion" "This argument needs another implicit cast or literal input conversion")
      | _ => rankedCall reg cmd inputs (unsupported "call_overload" "Non-exact selection among multiple visible overloads needs further ranking rules")
  else
    match named : visibleNamed reg cmd with
    | [r] =>
      if binding : defaultCall r cmd inputs then return ⟨r, .defaulted named binding⟩
      if binding : variadicCall r cmd inputs then return ⟨r, .variadic named binding⟩
      else rankedCall reg cmd inputs (unsupported "call_variadic" "This call needs further variadic coercion or signature rules")
    | _ => rankedCall reg cmd inputs (unsupported "call_variadic_overload" "Variadic overload resolution requires an unambiguous visible name")


def resolve (reg : Registry) (cmd : ProcedureCall) (inputs : List ScalarInput) :
    Except Failure { r // Resolved reg cmd inputs r } := do
  let ⟨r,binding⟩ ← bindCall reg cmd inputs
  if h : ordinaryCall cmd then return ⟨r,⟨binding,h⟩⟩
  throw (invalid "postgresql.42809" "A procedure cannot use DISTINCT, star or aggregate ORDER BY")

def resolveFunction (reg : Registry) (names : List Name) (args : List Advanced.Expr) (inputs : List ScalarInput) :
    Except Failure { r // FunctionBinding reg names args inputs r } := do
  if concrete : reg.concrete then
    match shape : functionCall? reg names args with
    | none => throw (unsupported "function_signature" "Supply all visible monomorphic IN signatures for this function")
    | some call =>
      let ⟨r,bound⟩ ← resolve reg call inputs
      if coll : args.length ≤ 1 ∨ uniformDefaultExprs args = true then
        return ⟨r,concrete,⟨call,shape,bound⟩,coll⟩
      throw (unsupported "function_collation" "Function inputs require an explicit common collation")
  else throw (unsupported "function_signature" "Registered functions require a complete concrete signature inventory")

end SQLean.CallContract
