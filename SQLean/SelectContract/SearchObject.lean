import SQLean.SelectContract.ExpressionSpec

/-! A bare query against an unextended PostgreSQL 16 installation has a
closed text-search namespace. This negative rule is separate from ordinary
literal checking, whose catalog can contain user-created dictionaries. -/
namespace SQLean.SelectContract.SearchObject
open Advanced

/-- Unquoted, unqualified identifiers only. In particular, decimal OIDs,
the special "-" input, escaped strings and names requiring truncation
cannot be refuted by this lookup. -/
def simpleName (value : String) : Bool :=
  value.utf8ByteSize ≤ 63 && value.toList.head?.any (fun c => c.isAlpha || c == '_') &&
  value.toList.all (fun c => c.isAlphanum || c == '_')

def stockNames (dictionary : Bool) : List String :=
  "simple" :: LiteralInput.stockSearchLanguages.map fun name =>
    if dictionary then name ++ "_stem" else name

def inputType (dictionary : Bool) : ScalarType :=
  .catalogAtom (if dictionary then .regdictionary else .regconfig)

/-- The first unknown literal is converted by regdictionaryin or
regconfigin after resolving the function overload. The inner call of a headline expression is transformed before resolution
of the outer overload. Require literal siblings to exclude earlier errors. -/
inductive Missing : Advanced.Query → Bool → String → Prop where
  /-- The two-argument stock range functions have one (regconfig,text)
  signature each. Transforming this FROM item precedes result projection. -/
  | fromCall (function : builtinName path = some "ts_debug" ∨ builtinName path = some "to_tsquery")
      (simple : simpleName value = true)
      (absent : value.toLower ∉ stockNames false) :
      Missing ⟨.select ⟨items,some (.rangeFunction
        (.call path [.literal (.text value),.literal (.text arg)]) alias columns lateral ordinality),
        none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ false value
  | direct (function : builtinName path = some name)
      (binding : scalarCallOverload name [.unknown false,.unknown false] =
        some ⟨[inputType dictionary, .text],result⟩)
      (simple : simpleName value = true)
      (absent : value.toLower ∉ stockNames dictionary) :
      Missing ⟨.select ⟨[.expression (.call path [.literal (.text value),.literal (.text arg)]) alias],
        none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ dictionary value
  | headline (outer : builtinName path = some "ts_headline")
      (function : builtinName child = some name)
      (binding : scalarCallOverload name [.unknown false,.unknown false] =
        some ⟨[inputType false, .text],result⟩)
      (simple : simpleName value = true)
      (absent : value.toLower ∉ stockNames false) :
      Missing ⟨.select ⟨[.expression (.call path [.literal (.text config), .literal (.text doc),
        .call child [.literal (.text value), .literal (.text arg)]]) alias],
        none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ false value

def refute? (q : Advanced.Query) : Option ((d : Bool) × {v // Missing q d v}) := do
  match shape : q with
  | ⟨.select ⟨_,some (.rangeFunction (.call path [.literal (.text value),.literal (.text _)]) ..),
        none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    if function : builtinName path = some "ts_debug" ∨ builtinName path = some "to_tsquery" then
      if simple : simpleName value then
        if absent : value.toLower ∉ stockNames false then
          return ⟨false,value,shape.symm ▸ Missing.fromCall function simple absent⟩
    none
  | ⟨.select ⟨[.expression (.call path [.literal (.text value),.literal (.text _)]) _],
      none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    match function : builtinName path with
    | none => none
    | some name =>
      match binding : scalarCallOverload name [.unknown false,.unknown false] with
      | some ⟨[.catalogAtom .regdictionary, .text],_⟩ =>
        if simple : simpleName value then
          if absent : value.toLower ∉ stockNames true then
            return ⟨true,value,shape.symm ▸ Missing.direct (dictionary := true) function binding simple absent⟩
        none
      | some ⟨[.catalogAtom .regconfig, .text],_⟩ =>
        if simple : simpleName value then
          if absent : value.toLower ∉ stockNames false then
            return ⟨false,value,shape.symm ▸ Missing.direct (dictionary := false) function binding simple absent⟩
        none
      | _ => none
  | ⟨.select ⟨[.expression (.call path [.literal (.text _), .literal (.text _),
        .call child [.literal (.text value), .literal (.text _)]]) _],
      none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    if outer : builtinName path = some "ts_headline" then
      match function : builtinName child with
      | some name =>
        match binding : scalarCallOverload name [.unknown false,.unknown false] with
        | some ⟨[.catalogAtom .regconfig, .text],_⟩ =>
          if simple : simpleName value then
            if absent : value.toLower ∉ stockNames false then
              return ⟨false,value,shape.symm ▸ Missing.headline outer function binding simple absent⟩
          none
        | _ => none
      | none => none
    else none
  | _ => none

end SQLean.SelectContract.SearchObject
