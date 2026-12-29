import SQLean.ForeignContract.Named
import SQLean.ObjectPrerequisites

namespace SQLean.ForeignContract
open Advanced

/-- A single option name can only be added when absent and set or
removed when present. The order matters, including across other names. -/
def optionKey : ForeignOption → Name
  | .add k _ | .explicitAdd k _ | .set k _ | .drop k => k

def expects : ForeignOption → Bool
  | .set .. | .drop .. => true
  | _ => false

def retained : ForeignOption → Bool
  | .drop .. => false
  | _ => true

def acceptsKey (k : Name) : Bool → List ForeignOption → Bool
  | _, [] => true
  | present, op :: rest =>
    if optionKey op == k then
      present == expects op && acceptsKey k (retained op) rest
    else acceptsKey k present rest

def possibleOptions (ops : List ForeignOption) : Bool :=
  ops.all fun op => acceptsKey (optionKey op) false ops || acceptsKey (optionKey op) true ops

private def containsKey (key : Name) (options : Options) := options.any (·.1 == key)

private theorem edits_preserve (key : Name) (next : Options)
    (ok : edit opts op = .ok next) (tail : acceptsKey key (containsKey key next) rest = true) :
    acceptsKey key (containsKey key opts) (op :: rest) = true := by
  have before : containsKey (optionKey op) opts = expects op := by
    cases op <;> simp only [edit] at ok <;> split at ok <;> try contradiction
    all_goals simp only [containsKey, optionKey, expects]; simp_all only [Bool.not_eq_true]
  have after : containsKey key next =
      (if optionKey op == key then retained op else containsKey key opts) := by
    cases op with
    | add n v | explicitAdd n v =>
      simp only [edit] at ok
      split at ok <;> try contradiction
      obtain rfl := Except.ok.inj ok
      simp only [optionKey, retained, containsKey, List.any_append, List.any_cons, List.any_nil]
      by_cases he : n = key <;> simp [he]
    | set n v =>
      simp only [edit] at ok
      split at ok <;> try contradiction
      obtain rfl := Except.ok.inj ok
      have same : containsKey key (opts.map fun x => if x.1 == n then (n,v) else x) = containsKey key opts := by
        simp only [containsKey, List.any_map]
        congr 1
        funext x
        simp only [Function.comp_apply]
        split <;> simp_all
      rw [same]
      by_cases he : n = key
      · subst n; exact (by simpa [optionKey, retained, expects] using before)
      · simp [optionKey, he]
    | drop n =>
      simp only [edit] at ok
      split at ok <;> try contradiction
      obtain rfl := Except.ok.inj ok
      simp only [optionKey, retained, containsKey, List.any_filter]
      by_cases he : n = key
      · subst n; simp [List.any_eq_false]
      · simp only [beq_eq_false_iff_ne.mpr he, Bool.false_eq_true, ite_false]
        congr 1
        funext x
        by_cases a : x.1 = key
        · simp [a,Ne.symm he]
        · simp [a]
  rw [after] at tail
  rw [acceptsKey]
  split
  next eq =>
    simp only [eq, ↓reduceIte] at tail
    rw [← beq_iff_eq.mp eq, before, beq_self_eq_true, Bool.true_and]
    rwa [beq_iff_eq.mp eq]
  next ne => simpa [ne] using tail

private theorem trace_ok (key : Name) (ops : List ForeignOption)
    (ok : ops.foldlM edit opts = .ok out) : acceptsKey key (containsKey key opts) ops = true := by
  induction ops generalizing opts with
  | nil => rfl
  | cons op rest ih =>
    cases step : edit opts op with
    | error e => simp [List.foldlM_cons, step, Bind.bind, Except.bind] at ok
    | ok next =>
      apply edits_preserve key next step
      apply ih
      simpa only [List.foldlM_cons, step, Bind.bind, Except.bind] using ok

theorem options_ok (ok : applyOptions validated opts ops = .ok out) : possibleOptions ops = true := by
  cases h : ops.foldlM edit opts with
  | error _ => simp [applyOptions, h, Bind.bind, Except.bind] at ok
  | ok next =>
    apply List.all_eq_true.mpr
    intro op _
    have works := trace_ok (optionKey op) ops h
    cases init : containsKey (optionKey op) opts <;> rw [init] at works <;> simp [works]

/-- Each wrapper has at most one handler and one validator clause.
NO HANDLER and NO VALIDATOR use the same slots as named clauses. -/
def uniqueFunctions : List Bool → List ForeignFunction → Bool
  | _, [] => true
  | seen, f :: rest => !seen.contains f.validator && uniqueFunctions (f.validator :: seen) rest

private theorem unnamed_ok (h : unnamed seen fs = .ok ()) : uniqueFunctions seen fs = true := by
  induction fs generalizing seen with
  | nil => rfl
  | cons f fs ih =>
    simp only [unnamed] at h
    split at h
    · contradiction
    next fresh =>
      split at h
      · contradiction
      simp at fresh; simp [uniqueFunctions, fresh, ih h]

private theorem named_ok (h : Named.bind ns c seen pair fs = .ok bound) :
    uniqueFunctions seen fs = true := by
  induction fs generalizing seen pair with
  | nil => rfl
  | cons f fs ih =>
    simp only [Named.bind, Bind.bind, Except.bind] at h
    split at h
    · contradiction
    next fresh =>
      split at h
      · contradiction
      · simp at fresh; simp [uniqueFunctions, fresh, ih h]

private theorem installation_ok (ok : installWrapper s create w h v changed ops = .ok out) :
    possibleOptions ops = true := by
  by_cases empty : ops = []
  · subst ops; rfl
  have nonempty : ops.isEmpty = false := by simpa using empty
  simp only [installWrapper, nonempty, Bool.not_false, Bool.or_true, Bool.true_or,
    ↓reduceIte, Bind.bind, Except.bind] at ok
  split at ok
  · contradiction
  next step => exact options_ok step

/-- Guarded creation may skip the options entirely on an existing object. -/
def feasible : ForeignDDL → Bool
  | .wrapper _ _ fs ops => uniqueFunctions [] fs && possibleOptions ops
  | .serverCreate _ skip _ _ _ ops | .mappingCreate _ _ skip ops => skip || possibleOptions ops
  | .serverAlter _ _ ops | .mappingAlter _ _ ops => possibleOptions ops
  | .mappingDrop .. => true

private theorem plain_ok (ok : transition s cmd = .ok out) : feasible cmd = true := by
  cases cmd with
  | wrapper create n fs ops =>
    simp only [transition, wrapper, Bind.bind, Except.bind] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    next u checked =>
      cases u
      exact Bool.and_eq_true_iff.mpr ⟨unnamed_ok checked,installation_ok ok⟩
  | serverCreate n skip k v fdw ops | mappingCreate _ n skip ops =>
    cases skip
    · simp only [transition, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at ok
      repeat' first | contradiction | split at ok
      all_goals
        have good : possibleOptions ops = true := options_ok (by assumption)
        simp [feasible,good]
    · rfl
  | serverAlter n ver ops =>
    by_cases empty : ops = []
    · subst ops; rfl
    have nonempty : ops.isEmpty = false := by simpa using empty
    simp only [transition, nonempty, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at ok
    repeat' first | contradiction | split at ok
    all_goals exact options_ok (by assumption)
  | mappingAlter =>
    simp only [transition, Bind.bind, Except.bind] at ok
    repeat' first | contradiction | split at ok
    all_goals exact options_ok (by assumption)
  | mappingDrop => rfl

private theorem bound_ok (ok : Named.transition s ns catalog cmd = .ok out) : feasible cmd = true := by
  cases cmd <;> simp only [Named.transition, Bind.bind, Except.bind] at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  next pair bound =>
    have unmap {x : Except Error State} (h : x.mapError Named.Issue.wrapper = .ok out) : x = .ok out := by
      cases x <;> simp_all only [Except.mapError, reduceCtorEq, Except.ok.injEq]
    have step := unmap ok
    exact Bool.and_eq_true_iff.mpr ⟨named_ok bound, installation_ok step⟩

theorem excludes (blocked : feasible cmd = false) :
    ¬ Nonempty (Named.Decision source snapshot cmd) := by
  rintro ⟨cert⟩
  cases cert with
  | plain p => exact Bool.noConfusion (blocked.symm.trans (plain_ok p.step))
  | named p => exact Bool.noConfusion (blocked.symm.trans (bound_ok p.step))


/-- An open catalog supplies neither the installed validator nor the
effective USAGE privilege. Only named wrapper functions need pg_proc. -/
def conditions := [
  "Stable PostgreSQL 16.15 foreign catalog, roles, ownership and effective USAGE. No event triggers.",
  "Installed option validators run outside this judgment. Lookup and permission errors may precede clause errors."]

private def describe : ForeignDDL → String × Name × Bool × List ForeignFunction × List ForeignOption
  | .wrapper create n fs ops => (if create then "create-wrapper" else "alter-wrapper",n,false,fs,ops)
  | .serverCreate n skip _ _ _ ops => ("create-server",n,skip,[],ops)
  | .serverAlter n _ ops => ("alter-server",n,false,[],ops)
  | .mappingCreate _ n skip ops => ("create-mapping",n,skip,[],ops)
  | .mappingAlter _ n ops => ("alter-mapping",n,false,[],ops)
  | .mappingDrop _ n skip => ("drop-mapping",n,skip,[],[])

open Lean (Json toJson)

/- A single encoding of the ordered option slots for server and mapping edits. -/
theorem options_legal (ho : applyOptions checked old ops = .ok opts) :
    optionsOK opts = true := by
  simp only [applyOptions,Bind.bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ho
  repeat' first | contradiction | split at ho
  all_goals simp_all

def optionOK (op : ForeignOption) : Bool :=
  idOK (optionKey op) && !(optionKey op).toList.contains '=' && match op with
    | .drop .. => true
    | .add _ v | .explicitAdd _ v | .set _ v => clean v

def editJson (op : ForeignOption) (i : Nat) : Json :=
  let mode := match op with
    | .set .. => "set"
    | .drop .. => "drop"
    | _ => "add"
  Json.mkObj ([("key",toJson (optionKey op)), ("edit",toJson mode),
    ("requiresPresent",toJson (expects op))] ++
    if retained op then [("valueFrom",toJson i)] else [])

structure Inspection (source : String) (cmd : ForeignDDL) where
  context : ObjectPrerequisites.Compact source
  possible : Bool
  checked : feasible cmd = possible

def inspect? (source : String) (cmd : ForeignDDL) : Option (Inspection source cmd) := do
  return ⟨← ObjectPrerequisites.compact? source,_,rfl⟩

theorem Inspection.refutes (r : Inspection source cmd) (bad : r.possible = false) :
    ¬ Nonempty (Named.Decision text state cmd) :=
  excludes (r.checked.trans bad)

def Inspection.json (r : Inspection source cmd) : Json :=
  let (action,n,guarded,fs,ops) := describe cmd
  let named := fs.any (·.function.isSome)
  let risk := if !uniqueFunctions [] fs then "duplicate-function-clause"
    else if !r.possible then "option-conflict" else "lookup"
  let need (key kind : String) := Json.mkObj [("field",toJson key), ("type",toJson kind)]
  let entries := [need "foreignState" "ForeignContract.State"] ++
    (if named then [need "schemaState" "SchemaContract.Context",
      need "conversionState" "ConversionContract.State"] else [])
  Json.mkObj [("kind",toJson "foreign-prerequisites"), ("stage",toJson "catalog-check"),
    ("action",toJson action), ("name",toJson n), ("guarded",toJson guarded),
    ("options",toJson (ops.map optionKey)), ("namedFunctions",toJson named),
    ("resolution",toJson risk), ("status",toJson (if r.possible then "unsupported" else "invalid")),
    ("conditions",toJson conditions), ("obligations",toJson entries)]

end SQLean.ForeignContract
