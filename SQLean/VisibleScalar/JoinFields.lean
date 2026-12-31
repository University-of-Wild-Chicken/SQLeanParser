import SQLean.VisibleScalar.Join

/-! Mixed physical and ordinary projections. Bare system attributes keep
their native OIDs and null-extension bits, including cid which has no
scalar substitute. No physical column is added to the joined row. -/
namespace SQLean.VisibleScalar.Join
open Advanced SelectContract
open SystemAttributeContract (Field hiddenField?)

structure Split where
  query : Q
  positions : List (Option Field)

/-- With no grouping, distinctness or outer sort, no other expression
can refer to a projected position. Remove only proven physical fields.
The remaining SELECT keeps the original FROM and predicates. -/
def split? (scope : SelectContract.Scope) (q : Q) : Option Split := do
  let .select sel := q.body | none
  guard (q.orderBy.isEmpty && sel.items.length ≤ 1664 && !sel.distinct &&
    sel.distinctOn.isEmpty && sel.groupBy.isEmpty && sel.having.isNone)
  let fields := sel.items.map (hiddenField? scope)
  guard (fields.any Option.isSome)
  let rest := (sel.items.zip fields).filterMap fun (item,f) =>
    if f.isNone then some item else none
  guard (!rest.isEmpty)
  return ⟨{q with body := .select {sel with items := rest}},fields⟩

def restore? : List (Option Field) → List OutputColumn → Option (List Field)
  | [],[] => some []
  | some f :: fs,cols => return f :: (← restore? fs cols)
  | none :: fs,c :: cs => return .regular c :: (← restore? fs cs)
  | _,_ => none

theorem restore_length {fs cols out} (h : restore? fs cols = some out) :
    out.length = fs.length := by
  induction fs generalizing cols out with
  | nil => cases cols <;> simp [restore?] at h; simp [← h]
  | cons f fs ih =>
    cases f with
    | none =>
      cases cols with
      | nil => contradiction
      | cons c cs =>
        cases e : restore? fs cs <;> simp [restore?,e] at h
        simp [← h,ih e]
    | some field =>
      cases e : restore? fs cols <;> simp [restore?,e] at h
      simp [← h,ih e]

/-- A removed physical field is an ungrouped input reference. Resolve
the other targets and filters first, since a missing column or routine
there is diagnosed before PostgreSQL checks grouping. -/
inductive FieldResult (split : Split) (aggregate : Bool) :
    Decision → Composition.Answer (List Field) → Prop where
  | rejected : FieldResult split aggregate (.reject code) (.error code)
  | grouped (found : aggregate = true) :
      FieldResult split aggregate (.project cols) (.error "42803")
  | restored (plain : aggregate = false) (complete : restore? split.positions cols = some fields) :
      FieldResult split aggregate (.project cols) (.ok fields)

structure Fields (schema : String) (q : Q) where
  plan : Plan
  shape : plan? q = some plan
  scope : SelectContract.Scope
  split : Split
  positions : split? scope q = some split
  scalar : Certificate schema split.query
  source : SourceValid .basicV37 scalar.catalog [] [] (some plan.source.relation) scope []
  bounded : SystemAttributeContract.namesBounded scope = true
  result : Composition.Answer (List Field)
  valid : FieldResult split (scalar.calls.any CallSite.aggregate) scalar.decision result

def fields? (schema : String) (q : Q) : Option (Fields schema q) := do
  match shape : plan? q, tables : Advanced.decodeCatalogJson schema with
  | some p,.ok catalog =>
    let source ← (checkSource 1024 .basicV37 catalog [] [] (some p.source.relation)).toOption
    if ok : source.uses = [] ∧ SystemAttributeContract.namesBounded source.scope = true then
      match positions : split? source.scope q with
      | none => none
      | some split =>
        let cert ← check? schema split.query
        have same : cert.catalog = catalog := by
          have h := cert.tables
          rw [tables] at h
          exact (Except.ok.inj h).symm
        have valid : SourceValid .basicV37 cert.catalog [] [] (some p.source.relation) source.scope [] :=
          by rw [same]; exact ok.1 ▸ source.valid
        match typed : cert.decision with
        | .reject _ =>
          return ⟨p,shape,source.scope,split,positions,cert,valid,ok.2,_,typed.symm ▸ FieldResult.rejected⟩
        | .project columns =>
          if grouped : cert.calls.any CallSite.aggregate then
            return ⟨p,shape,source.scope,split,positions,cert,valid,ok.2,_,typed.symm ▸ FieldResult.grouped grouped⟩
          else
            match complete : restore? split.positions columns with
            | none => none
            | some fields =>
              return ⟨p,shape,source.scope,split,positions,cert,valid,ok.2,_,
                typed.symm ▸ FieldResult.restored (by simpa using grouped) complete⟩
    none
  | _,_ => none

end SQLean.VisibleScalar.Join
