import SQLean.TypeModifierContract.Checker
import SQLean.PostgresGrammar.TypedModes.Spec
import SQLean.MutationContract.Checker

namespace SQLean.PostgresGrammar.TypedModes
open Advanced SelectContract

private def missing (item : String) := unsupported "typed_mode.environment" ("Supply the " ++ item)
private def outside (item : String) := unsupported "typed_mode.coverage" item

def constantRefutation? (p : Profile) (ctx : Context) : {mode : RawParseMode} → (value : Fragment mode) →
    Option (PLift (¬ ∃ out, Valid p ctx value out))
  | _,.assignment mode stmt => do
    let vars ← ctx.variables.attach
    if h : vars.val.isEmpty then
      have empty : ctx.variables = some [] := vars.property.trans (congrArg some (List.isEmpty_iff.mp h))
      return ⟨empty_has_no_assignment empty⟩
    let dest ← (destination vars.val mode stmt).attach
    if fixed : dest.val.binding.writable = false then
      return ⟨constant_has_no_assignment vars.property dest.property fixed⟩
    else none
  | _,_ => none

def check (p : Profile) (ctx : Context) (fuel : Nat) : {mode : RawParseMode} → (v : Fragment mode) →
    Except SelectContract.Failure (Certificate p ctx v)
  | _,.typeName t => do
    let ⟨registry⟩ ← TypeModifierContract.checkCatalog ctx.typeCatalog
    match form : resolvedDeclaration ctx.typeCatalog t with
    | .error .outside => throw (outside "The type modifiers or anchored column require catalog resolution")
    | .error (.sql code) => throw (invalid ("postgresql." ++ code) "The PostgreSQL type modifier input function rejected its arguments")
    | .ok (d,_setOf) =>
      if wf : DataTypeWellFormed d then
        match resolved : concreteType d with
        | none => throw (missing "type name and modifier input catalog")
        | some _scalar => return ⟨_,.typeName registry form wf resolved⟩
      else throw (outside "Type modifier validation requires its catalog input procedure")
  | _,.expression q => do
    match catalog : ctx.catalog, scope : scopedQuery ctx q with
    | some c,some bound =>
      let cert ← SelectContract.checkQuery p c (bindings ctx) bound fuel
      return ⟨_,.expression catalog scope cert.valid⟩
    | none,_ => throw (missing "visible SQL relation catalog")
    | _,_ => throw (missing "PL variable scope and SQL name-resolution rules")
  | _,.assignment m stmt => do
    match catalog : ctx.catalog, vars : ctx.variables with
    | some c,some vs =>
      if vs.isEmpty then throw (invalid "typed_mode.unbound_target"
        "An explicitly empty PL/pgSQL declaration list has no assignment target")
      match dest : destination vs m stmt, scope : scopedQuery ctx stmt.value with
      | some d,some q =>
        if writable : d.binding.writable then
          match base : concreteType d.declared with
          | none => throw (missing "assignment type and subscripting catalog")
          | some ty =>
            let ⟨boundIndices,indicesEq⟩ ← (match h : PLpgSQL.bindExprIndices (leaf ctx vs) d.subscripts with
              | .ok value => pure (⟨value,h⟩ : {value // PLpgSQL.bindExprIndices (leaf ctx vs) d.subscripts = .ok value})
              | .error _ => throw (missing "procedural array subscript bindings"))
            let idx ← MutationContract.checkArrayWriteType p c (bindings ctx) [] .empty
              ⟨"target",⟨ty,true⟩,ty.defaultCollation⟩ fuel boundIndices
            let typed ← SelectContract.checkQuery p c (bindings ctx) q fuel
            match shape : typed.output with
            | [col] =>
              if same : col.type.base = idx.1 then
                return ⟨_,.assignment catalog vars dest writable scope (shape ▸ typed.valid) base indicesEq idx.2.property same⟩
              else throw (outside "Assignment needs the PL/pgSQL assignment conversion or input/output procedure")
            | _ => throw (outside "A row or record assignment needs its result descriptor")
        else throw (invalid "postgresql.22005" "A constant variable cannot receive an assignment")
      | none,_ => throw (missing "matching block-qualified assignment target and field descriptors")
      | _,none => throw (missing "PL expression bindings")
    | _,_ => throw (missing "visible SQL catalog and PL variable declarations")

end SQLean.PostgresGrammar.TypedModes
