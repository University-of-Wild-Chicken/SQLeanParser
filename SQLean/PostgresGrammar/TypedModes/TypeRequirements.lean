import SQLean.PostgresGrammar.TypedModes.SuppliedTypes

/-! A type-name fragment with an open catalog preserves the ordered
lookup that a later supplied snapshot must perform. A DEFAULT modifier
is impossible even if the name ultimately resolves. -/
namespace SQLean.PostgresGrammar.TypedModes.TypeRequirements
open Advanced SelectContract

structure Plan where
  target : ObjectTypeName
  leading : List Name
  args : List Advanced.Expr

def extract : RoutineTargetType → Option Plan
  | .named t => some ⟨t,[],[]⟩
  | .modified t args ns => some ⟨t,ns,args⟩
  | _ => none

def Plan.resolve (p : Plan) (s : NominalContract.Snapshot) (schemas : Option (List Name)) :=
  SuppliedTypes.named s schemas p.target p.leading p.args

theorem specializes {t p} (h : extract t = some p) (s : NominalContract.Snapshot)
    (schemas : Option (List Name)) :
    p.resolve s schemas = SuppliedTypes.lookup s schemas t := by
  cases t <;> simp [extract] at h <;> subst p <;> rfl

theorem resolved {t p s} {ctx : Context} {out} (h : extract t = some p)
    (catalog : ctx.typeCatalog = some s) (tables : ctx.catalog.any List.isEmpty = true)
    (explicit : ctx.initialTypes = false) (valid : NominalContract.WellFormed s)
    (schemas : SuppliedTypes.consistent s ctx.typeNamespaces = true)
    (result : p.resolve s ctx.typeNamespaces = some out) : SuppliedTypes.Resolution ctx t out :=
  .supplied catalog tables explicit valid schemas ((specializes h s ctx.typeNamespaces).symm.trans result)

def Plan.impossible (p : Plan) : Bool := p.args.head? matches some .setToDefault

private def declarationNeeded (ctx : Context) : {m : RawParseMode} → Fragment m → Prop
  | _,.typeName t => ∃ d many, resolvedDeclaration ctx.typeCatalog t = .ok (d,many)
  | _,_ => True

private theorem necessary (v : Valid profile ctx fragment out) : declarationNeeded ctx fragment := by
  cases v with
  | typeName _ h _ _ => exact ⟨_,_,h⟩
  | expression | assignment => trivial

theorem default_no_output (profile : Profile) (ctx : Context) {t p}
    (h : extract t = some p) (bad : p.impossible = true) :
    ¬ ∃ out, Valid profile ctx (.typeName t) out := by
  intro ⟨out,proof⟩
  cases t <;> simp [extract] at h <;> subst p
  · contradiction
  case modified target args ns =>
    cases args with
    | nil => contradiction
    | cons a rest =>
      cases a <;> try contradiction
      obtain ⟨_,_,declaration⟩ := necessary proof
      cases ns with
      | cons => contradiction
      | nil =>
        cases visible : stockVisible ctx.typeCatalog target.base.name with
        | false => simp [resolvedDeclaration,visible,bind,Except.bind] at declaration
        | true =>
          cases e : TypeModifierContract.declaration ctx.typeCatalog target (.setToDefault :: rest) with
          | error => simp [resolvedDeclaration,visible,e,bind,Except.bind] at declaration
          | ok d => exact TypeModifierContract.default_no_declaration _ _ _ _ e

def refutation? (ctx : Context) (t : RoutineTargetType) :
    Option (PLift (¬ ∃ out, Valid Profile.basicV37 ctx (.typeName t) out)) := do
  let ⟨plan,h⟩ ← (extract t).attach
  if bad : plan.impossible = true then return ⟨default_no_output _ _ h bad⟩ else none

end SQLean.PostgresGrammar.TypedModes.TypeRequirements

