import SQLean.PLpgSQL.PolymorphicEntry

/-! PL/pgSQL constructors after successful polymorphic argument binding.
The element carriers are arbitrary. Only newly built arrays have a fixed
rank. No input array rank check, user cast or arithmetic is needed. -/
namespace SQLean.PLpgSQL.PolymorphicConstruction
open Advanced RoutineContract OutputShape ContainerBody
open Lean (Json toJson)

variable {r : Routine} {p : PLProgram} {σ : Bool → Type}

/-- A family determined by elements or ranges alone. In particular,
anyarray cannot bind the output to an input vector type or supply
an array whose rank, lower bound or length would affect the operation. -/
private def elementSource (arg : RoutineArgument) : Bool :=
  match shape? arg.type with
  | some (.elem _) | some (.range _) => true
  | _ => false

/-- The paired form emits the first OUT slot and a nonempty ARRAY
in the very same family. The straight-line proof substitutes the first
assigned expression at reads of this slot in the second assignment. -/
inductive Fresh : List (Column r) → Prop where
  | vector (x : Scalar r b) (xs : List (Scalar r b)) :
      Fresh [⟨.array b,.vector (.make x xs)⟩]
  | pair (value : Target r (.elem b)) (x : Scalar r b) (xs : List (Scalar r b)) :
      Fresh [⟨.elem b,value⟩,⟨.array b,.vector (.make x xs)⟩]
  /-- PostgreSQL 16.15's validator chooses int4multirange only for
  anymultirange. Its compatible counterpart can reuse an int4 return
  slot when the input is int4range (pl_comp.c, do_compile). -/
  | embed (x : Ref r (.range false)) : Fresh [⟨.multi false,.embed x⟩]

def fresh? : (xs : List (Column r)) → Option (PLift (Fresh xs))
  | [⟨.array _,.vector (.make x xs)⟩] => some ⟨.vector x xs⟩
  | [⟨.elem b,v⟩,⟨.array c,.vector (.make x xs)⟩] => do
    if h : b = c then return ⟨by subst c; exact .pair v x xs⟩
    none
  | [⟨.multi false,.embed x⟩] => some ⟨.embed x⟩
  | _ => none

/-- Indexing the resulting array recovers each original typed cell,
including NULL cells. The count includes NULLs, even on all-NULL input. -/
structure Packed (f : Frame r σ) (cells : List (Scalar r b)) (a : Vector (σ b)) : Prop where
  start : a.lower = 1
  count : a.cells.length = cells.length
  atIndex : ∀ i : Nat, a.index (1 + (i : Int)) = cells[i]?.bind (Scalar.run f)

theorem pack (f : Frame r σ) (x : Scalar r b) (xs : List (Scalar r b)) :
    Packed f (x::xs) ⟨1,(x::xs).map (Scalar.run f)⟩ :=
  ⟨rfl,List.length_map _,fun i => ArrayExpr.construct f x xs i⟩

/-- Each result records its source operations. Embedding a range
preserves the NULL, empty and nonempty cases separately. -/
inductive Produced (f : Frame r σ) : List (Column r) → List (Result σ) → Prop where
  | vector (proof : Packed (b := b) f (x::xs) a) :
      Produced f [⟨.array b,.vector (.make x xs)⟩] [⟨.array b,some a⟩]
  | pair (v : Target r (.elem b)) (proof : Packed (b := b) f (x::xs) a) :
      Produced f [⟨.elem b,v⟩,⟨.array b,.vector (.make x xs)⟩]
        [⟨.elem b,v.run f⟩,⟨.array b,some a⟩]
  | embed (x : Ref r (.range b)) {parts : Option (Parts (σ b))}
      (created : parts = (f.read x).map Option.toList) (lossless : parts.map hull = f.read x) :
      Produced f [⟨.multi b,.embed x⟩] [⟨.multi b,parts⟩]

theorem Fresh.produces (h : Fresh xs) (f : Frame r σ) : Produced f xs (execute f xs) := by
  cases h with
  | vector x tail => exact .vector (pack f x tail)
  | pair v x tail => exact .pair v (pack f x tail)
  | embed x => exact .embed x rfl (merge_embed (f.read x))

structure Builder (r : Routine) (p : PLProgram) where
  inputs : (inputArgs r).all elementSource = true
  frame : PolymorphicEntry.Straight r p
  fresh : Fresh frame.program.program

/-- A row obtained by executing the constructors is uniquely determined
by the original block. It has exactly the declared types, even without a
chosen SQL descriptor. Neither a representative OID nor a sample argument
is used to justify the output. -/
theorem Builder.total (w : Builder r p) (f : Frame r σ) :
    ∃ row, PolymorphicEntry.Returns f p row ∧
      (∀ other, PolymorphicEntry.Returns f p other → row = other) ∧
      Produced (w.frame.plan.arguments f) w.frame.program.program row ∧
      (outputTypes r).mapM shape? = some (row.map Sigma.fst) ∧
      ∀ v : Binding r, Targets (w.frame.plan.rebind v) w.frame.program.shape.items
        ((row.map Sigma.fst).map v.resolve) := by
  let s := w.frame
  let args := s.plan.arguments f
  let row := execute args s.program.program
  have fit : row.map Sigma.fst = s.program.shape.shapes := by
    simpa [row,execute,List.map_map,Function.comp_def] using s.program.fit
  refine ⟨row,.row s.source s.program.shape.source
    ((row_iff _ _ _).mpr (by rw [s.program.extracted]; rfl)),?_,w.fresh.produces _,?_,?_⟩
  · intro other derivation
    cases derivation with
    | row lowered targets values =>
      cases Option.some.inj (s.source.symm.trans lowered)
      cases Option.some.inj (s.program.shape.source.symm.trans targets)
      have eq := (row_iff _ _ _).mp values
      rw [s.program.extracted] at eq
      exact Option.some.inj eq
  · rw [fit]; exact s.program.shape.declared
  · rw [fit]; exact fun v => s.program.shape.typed (s.plan.rebind v)

structure EnumSuffix (r : Routine) (p : PLProgram) where
  entry : PolymorphicEntry.Selected r p
  suffix : String
  mode : entry.operation = .enumText suffix

/-- The only text conversion admitted here is the stock enum label.
The suffix is appended to a present label, never to SQL NULL. -/
theorem EnumSuffix.total (w : EnumSuffix r p) (x : PolymorphicEntry.EnumValue) :
    (outputTypes r).mapM shape? = some [.text] ∧
    PolymorphicEntry.Operation.run Unit (.enumText w.suffix) x =
      .ok (x.value.map (· ++ w.suffix)) ∧
    ∀ label, x.value = some label → label ∈ x.labels := by
  have h := w.entry.agrees
  rw [w.mode] at h
  exact ⟨h,rfl,x.known⟩

inductive Construction (r : Routine) (p : PLProgram) where
  | container (build : Builder r p)
  | enumeration (build : EnumSuffix r p)

structure Certificate (r : Routine) where
  family : PolymorphicEntry.Witness r
  scalar : (r.result != .procedure) = true
  build : Construction r family.program

def certify (r : Routine) : Option (Certificate r) := do
  let w ← PolymorphicEntry.certify r
  if fn : (r.result != .procedure) = true then
    match w.body with
    | .straight s =>
      if inputs : (inputArgs r).all elementSource = true then
        return ⟨w,fn,.container ⟨inputs,s,(← fresh? s.program.program).down⟩⟩
      none
    | .selected s =>
      match h : s.operation with
      | .enumText suffix => return ⟨w,fn,.enumeration ⟨s,suffix,h⟩⟩
      | _ => none
  else none

theorem Certificate.action (c : Certificate r) (flags : List Bool)
    (count : flags.length = (inputArgs r).length) :
    nullInputAction? r flags = some (if c.family.behavior.strict && flags.contains true then
      .returnNull else .enterBody) := by
  simp [nullInputAction?,guard,c.scalar,count,c.family.properties,Except.toOption]
  split <;> simp_all
  have single := c.family.single
  cases h : effectiveResult r <;> simp [h] at *

/-- Calls use the nullness of the actual datum, not SQL IS NULL
on row contents. A composite with all fields NULL is still a value. -/
structure Arguments (r : Routine) (σ : Bool → Type) where
  frame : Frame r σ
  flags : List Bool
  width : flags.length = (inputArgs r).length
  actual : ∀ {t : Shape} (ref : Ref r t), flags[ref.index]? = some (frame.read ref).isNone

/-- A strict bypass has no constructed row. On entry, even when every
expression yields NULL, the array is a present, one-based vector. -/
inductive Invocation (c : Certificate r) (w : Builder r c.family.program) (a : Arguments r σ) :
    Option (List (Result σ)) → Prop where
  | bypass (action : nullInputAction? r a.flags = some .returnNull) : Invocation c w a none
  | entered (action : nullInputAction? r a.flags = some .enterBody)
      (row : PolymorphicEntry.Returns a.frame c.family.program xs)
      (built : Produced (w.frame.plan.arguments a.frame) w.frame.program.program xs)
      (exactShape : (outputTypes r).mapM shape? = some (xs.map Sigma.fst)) :
      Invocation c w a (some xs)

theorem Certificate.determined (c : Certificate r) (w : Builder r c.family.program)
    (a : Arguments r σ) :
    ∃ result, Invocation c w a result ∧ ∀ other, Invocation c w a other → result = other := by
  have action := c.action _ a.width
  split at action
  · refine ⟨none,.bypass action,?_⟩
    intro other h
    cases h with
    | bypass => rfl
    | entered entered => rw [action] at entered; contradiction
  · obtain ⟨xs,row,unique,built,shape,_⟩ := w.total a.frame
    refine ⟨some xs,.entered action row built shape,?_⟩
    intro other h
    cases h with
    | bypass skipped => rw [action] at skipped; contradiction
    | entered _ actual => exact congrArg some (unique _ actual)

def conditions := [
  "An installed PostgreSQL 16.15 PL/pgSQL function after successful signature resolution, compatible coercions, argument evaluation and PL/pgSQL compilation of the input, OUT and result types. No particular registration or call is asserted.",
  "Use stock unshadowed operators, functions, casts, type bindings and compatible collations. A resolved array result uses the selected element's associated array type. Ranges are normalized and linked to their subtype and multirange. The enum cast uses the stock visible label.",
  "Inputs are ordinary typed values, with sufficient resources and representable result sizes. Strict functions bypass the body on a NULL argument."]

private def declared? (ty : DataType) : Option String :=
  match ty with
  | ⟨.named _ n,[]⟩ => if (polyType? ty).isSome then some n else (shape? ty).map label
  | _ => (shape? ty).map label

def Certificate.report (c : Certificate r) : Json :=
  let inputs := (inputArgs r).filterMap (fun a => declared? a.type)
  let outputs := (outputTypes r).filterMap declared?
  let operations := match c.build with
    | .container w => w.frame.tokens
    | .enumeration w => [w.entry.operation.token]
  let fields := match outputs,operations with
    | [o],[expr] => [("result",toJson o),("operation",expr)]
    | _,_ => [("outputs",toJson outputs),("operations",toJson operations)]
  Json.mkObj (fields ++ [("stage",toJson "function-invocation"),("scope",toJson "all-resolved-calls"),
    ("strict",toJson c.family.behavior.strict),("inputs",toJson inputs)])

end SQLean.PLpgSQL.PolymorphicConstruction
