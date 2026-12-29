import SQLean.PLpgSQL.RowCalls

/-! Backend-local sequence reservations in integer FOR loops. One nextval
may reserve an entire block. Only the first value of a block can wrap.
A warm call changes the pending suffix without writing the sequence. -/
namespace SQLean.PLpgSQL.SequenceCache
open Advanced SelectContract SequenceContract
open Lean (Json toJson)

structure State where
  physical : Parameters
  pending : List Int
  deriving Repr, BEq

def linear (p : Parameters) : Parameters := {p with cycle := false}

/-- A reservation shorter than CACHE can only end at a sequence limit.
Otherwise its first value must be in bounds, including the consumed prefix. -/
def possible (p : Parameters) : Bool :=
  (RowSequence.next? (linear p)).isNone ||
  (RowSequence.save p (p.last - Int.ofNat (p.cache.toNat - 1) * p.increment)).legal

/-- Nonempty reservations must be a suffix of one non-wrapping run,
starting just after a legal value already returned to this backend.
The backend holds the most recently reserved block. -/
structure Valid (s : State) : Prop where
  legal : s.physical.legal = true
  size : s.pending.length < s.physical.cache.toNat
  allocated : s.pending ≠ [] → possible s.physical = true
  block : s.pending ≠ [] → ∃ q n limit,
    q.legal = true ∧ q.called = true ∧ q.cycle = false ∧
    RowSequence.Calls n q ⟨linear s.physical,s.pending,limit⟩

private theorem constants {p : Parameters} {t : RowSequence.Trace}
    (h : RowSequence.Calls n p t) :
    t.after.cycle = p.cycle ∧ t.after.cache = p.cache := by
  induction h with
  | nil | stop => exact ⟨rfl,rfl⟩
  | more _ _ ih => exact ih

private theorem unchanged {p : Parameters} {t : RowSequence.Trace}
    (h : RowSequence.Calls n p t) (x : Int) :
    RowSequence.save t.after x = RowSequence.save p x := by
  induction h with
  | nil | stop => rfl
  | more _ _ ih => exact ih

private theorem extent {q : Parameters} {t : RowSequence.Trace}
    (h : RowSequence.Calls n q t) (called : q.called = true) (lin : q.cycle = false) :
    RowSequence.next? t.after = none ∨
      t.after.last = q.last + Int.ofNat n * q.increment := by
  induction h with
  | nil => right; simp
  | stop limit => exact Or.inl limit
  | @more q v n t step _ ih =>
    simp [RowSequence.next?,called,lin] at step
    rcases ih rfl lin with limit|last
    · exact Or.inl limit
    · right
      change t.after.last = _
      change t.after.last = v + Int.ofNat n * q.increment at last
      rw [last,show Int.ofNat (n + 1) = Int.ofNat n + 1 from rfl,Int.add_mul,Int.one_mul]
      omega

private theorem possible_end {q : Parameters} {t : RowSequence.Trace}
    (h : RowSequence.Calls (q.cache.toNat - 1) q t)
    (legal : q.legal = true) (called : q.called = true) (lin : q.cycle = false) :
    possible t.after = true := by
  obtain ⟨cycle,cache⟩ := constants h
  have e : linear t.after = t.after := by simp [linear,← cycle.trans lin]
  unfold possible
  rw [e,cache]
  rcases extent h called lin with limit|last
  · simp [limit]
  · have inc : t.after.increment = q.increment := by
      have keep := congrArg Parameters.increment (unchanged h 0)
      exact keep
    rw [inc,last,Int.add_sub_cancel,unchanged h]
    have same : RowSequence.save q q.last = q := by simp [RowSequence.save,← called]
    simp [same,legal]

def reserve (p : Parameters) (t : RowSequence.Trace) : State :=
  ⟨{t.after with cycle := p.cycle},t.values⟩

inductive Next : State → Int → State → Prop where
  | warm : Next ⟨p,v::vs⟩ v ⟨p,vs⟩
  | refill (first : RowSequence.next? p = some v)
      (block : RowSequence.Calls (p.cache.toNat - 1) (linear (RowSequence.save p v)) t) :
      Next ⟨p,[]⟩ v (reserve p t)

def next? : State → Option (Int × State)
  | ⟨p,v::vs⟩ => some (v,⟨p,vs⟩)
  | ⟨p,[]⟩ => do
    let v ← RowSequence.next? p
    let block := RowSequence.take (p.cache.toNat - 1) (linear (RowSequence.save p v))
    return (v,reserve p block)

theorem next_iff : Next s v s' ↔ next? s = some (v,s') := by
  constructor
  · intro h
    cases h with
    | warm => rfl
    | refill first block => simp [next?,first,RowSequence.takes_iff.mp block]
  · obtain ⟨p,_|⟨x,xs⟩⟩ := s
    · cases step : RowSequence.next? p with
      | none => simp [next?,step]
      | some x =>
        simp only [next?,step,Option.bind_eq_bind,Option.bind]
        intro eq
        cases eq
        exact .refill step (RowSequence.takes_iff.mpr rfl)
    · intro eq
      cases eq
      exact .warm

theorem Next.preserves (h : Next s v s') (good : Valid s) : Valid s' := by
  cases h with
  | @warm p v vs =>
    have size := good.size
    simp only [List.length_cons] at size
    refine ⟨good.legal, Nat.lt_trans (Nat.lt_succ_self _) size, fun _ => good.allocated (by simp), ?_⟩
    intro _
    obtain ⟨q,n,e,legal,_,acyclic,block⟩ := good.block (by simp)
    generalize ht : linear (State.mk p (v::vs)).physical = endState at block ⊢
    cases block with
    | more step rest =>
      exact ⟨_,_,_,RowSequence.legal_after legal step,rfl,acyclic,rest⟩
  | @refill p v t first block =>
    have start : (linear (RowSequence.save p v)).legal = true :=
      RowSequence.legal_after (p := p) good.legal first
    have pos : 0 < p.cache.toNat := good.size
    obtain ⟨nocycle,cache⟩ := constants block
    refine ⟨block.preserves start,?_,?_,?_⟩
    · change t.values.length < t.after.cache.toNat
      rw [cache]
      change t.values.length < p.cache.toNat
      have len := block.length
      split at len <;> omega
    · intro _
      exact possible_end block start rfl rfl
    · intro _
      have eq : linear (reserve p t).physical = t.after := by
        have e : t.after.cycle = false := nocycle
        simp [linear,reserve,← e]
      rw [eq]
      exact ⟨_,_,_,start,rfl,rfl,block⟩

theorem blocked_iff :
    next? s = none ↔ s.pending = [] ∧ RowSequence.next? s.physical = none := by
  obtain ⟨p,_|⟨x,xs⟩⟩ := s
  · cases h : RowSequence.next? p <;> simp [next?,h]
  · simp [next?]

/-- Check the claimed suffix by replaying it from the preceding value.
An empty cache must still be supplied explicitly by the caller. -/
def validate? (p : Parameters) (vs : List Int) : Option {s : State // Valid s} := do
  if legal : p.legal = true then
    if size : vs.length < p.cache.toNat then
      match hx : vs with
      | [] => return ⟨⟨p,[]⟩,legal,hx ▸ size,
          fun h => False.elim (h rfl),fun h => False.elim (h rfl)⟩
      | v::rest =>
        let q := linear (RowSequence.save p (v - p.increment))
        let n := (v::rest).length
        if start : q.legal = true ∧ possible p = true then
          let t := RowSequence.take n q
          if exactBlock : t.after = linear p ∧ t.values = v::rest then
            have calls : RowSequence.Calls n q ⟨linear p,v::rest,t.exhausted⟩ :=
              RowSequence.takes_iff.mpr (by rw [← exactBlock.1,← exactBlock.2])
            return ⟨⟨p,v::rest⟩,legal,hx ▸ size,
              fun _ => start.2,fun _ => ⟨q,n,_,start.1,rfl,rfl,calls⟩⟩
          else none
        else none
    else none
  else none

private theorem replay {p : Parameters} {t : RowSequence.Trace} (h : RowSequence.Calls n p t) :
    RowSequence.take t.values.length p = ⟨t.after,t.values,false⟩ := by
  induction h with
  | nil | stop => rfl
  | more step _ ih =>
    simp [RowSequence.cons,RowSequence.take,step,ih]

private theorem origin {p q : Parameters} {v : Int} {vs : List Int}
    (called : q.called = true) (linearRun : q.cycle = false)
    (block : RowSequence.Calls n q ⟨linear p,v::vs,e⟩) :
    linear (RowSequence.save p (v - p.increment)) = q := by
  have keep : RowSequence.save (linear p) (v - p.increment) = RowSequence.save q (v - p.increment) :=
    unchanged block _
  have inc : p.increment = q.increment := by
    have unchangedIncrement := congrArg Parameters.increment keep
    exact unchangedIncrement
  generalize ht : linear p = finalState at block
  cases block with
  | more step _ =>
    have first : v = q.last + q.increment := by
      simp [RowSequence.next?,called,linearRun] at step
      exact step.2.2.symm
    change RowSequence.save (linear p) (v - p.increment) = q
    rw [keep,inc,first,Int.add_sub_cancel]
    simp [RowSequence.save,← called]

/-- The reservation decoder accepts every state satisfying the invariant,
including a partially consumed last block at a sequence limit. -/
theorem Valid.replay (h : Valid s) :
    validate? s.physical s.pending = some ⟨s,h⟩ := by
  obtain ⟨p,_|⟨v,vs⟩⟩ := s
  · have legal : p.legal = true := h.legal
    have pos : 0 < p.cache.toNat := h.size
    simp [validate?,legal,pos]
  · obtain ⟨q,n,e,start,called,lin,block⟩ := h.block (by simp)
    have legal : p.legal = true := h.legal
    have size : (v::vs).length < p.cache.toNat := h.size
    have orig := origin called lin block
    have ok := SequenceCache.replay block
    simp only [List.length_cons] at ok size
    have room : possible p = true := h.allocated (by simp)
    simp [validate?,legal,size,orig,start,room,ok]

structure Result where
  outcome : StreamTransfer.Outcome
  after : State
  consumed : List Int

def record (i v : Int) (out : Result) : Result :=
  {out with outcome := out.outcome.map ([toJson i,toJson v] :: ·), consumed := v::out.consumed}

/-- SQL errors discard partial result rows. A failed transfer retains
the successful nextval which preceded the tuple check. -/
def loop (fits : Bool) : List Int → State → Result
  | [], s => ⟨.ok [],s,[]⟩
  | i::is, s =>
    match next? s with
    | none => ⟨.error "2200H",s,[]⟩
    | some (v,s') =>
      if fits then record i v (loop fits is s')
      else ⟨.error "42804",s',[v]⟩

inductive Loop : Bool → List Int → State → Result → Prop where
  | empty : Loop fits [] s ⟨.ok [],s,[]⟩
  | exhausted (limit : RowSequence.next? p = none) :
      Loop fits (i::is) ⟨p,[]⟩ ⟨.error "2200H",⟨p,[]⟩,[]⟩
  | mismatch (step : Next s v s') :
      Loop false (i::is) s ⟨.error "42804",s',[v]⟩
  | emit (step : Next s v s') (rest : Loop true is s' ⟨.ok rows,finalState,calls⟩) :
      Loop true (i::is) s ⟨.ok ([toJson i,toJson v]::rows),finalState,v::calls⟩
  | fail (step : Next s v s') (rest : Loop true is s' ⟨.error code,finalState,calls⟩) :
      Loop true (i::is) s ⟨.error code,finalState,v::calls⟩

theorem loop_iff : Loop fits indices s result ↔ loop fits indices s = result := by
  constructor
  · intro h
    induction h with
    | empty => rfl
    | exhausted limit => simp [loop,next?,limit]
    | mismatch step => simp [loop,next_iff.mp step]
    | emit step _ ih | fail step _ ih => rw [loop,next_iff.mp step]; simp only [↓reduceIte,ih]; rfl
  · rintro rfl
    induction indices generalizing s with
    | nil => exact .empty
    | cons i is ih =>
      cases step : next? s with
      | none =>
        obtain ⟨p,vs⟩ := s
        obtain ⟨rfl,limit⟩ := blocked_iff.mp step
        rw [loop,step]
        exact .exhausted limit
      | some pair =>
        obtain ⟨v,s'⟩ := pair
        rw [loop,step]
        cases fits with
        | false => exact .mismatch (next_iff.mpr step)
        | true =>
          simp only [↓reduceIte]
          have rest := ih (s := s')
          generalize loop true is s' = out at rest ⊢
          obtain ⟨_ | _,_,_⟩ := out
          · exact .fail (next_iff.mpr step) rest
          · exact .emit (next_iff.mpr step) rest

theorem Loop.preserves (h : Loop fits indices s result) : Valid s → Valid result.after := by
  induction h with
  | empty | exhausted => exact id
  | mismatch step => exact step.preserves
  | emit step _ ih | fail step _ ih => exact fun good => ih (step.preserves good)

theorem Loop.success (h : Loop fits indices s ⟨.ok rows,finalState,calls⟩) :
    rows = StreamTransfer.pairs indices calls ∧ calls.length = indices.length := by
  induction indices generalizing s rows calls with
  | nil => cases h; exact ⟨rfl,rfl⟩
  | cons i is ih =>
    cases h with
    | emit _ rest =>
      obtain ⟨rfl,len⟩ := ih rest
      exact ⟨rfl,congrArg Nat.succ len⟩

/-- Draining any part of a warm reservation leaves the physical sequence
unchanged, even when no further blocks can be allocated. -/
theorem drain (eq : xs.length = vs.length) :
    loop true xs ⟨p,vs ++ rest⟩ = ⟨.ok (StreamTransfer.pairs xs vs),⟨p,rest⟩,vs⟩ := by
  induction xs generalizing vs with
  | nil => cases vs <;> simp_all [loop,StreamTransfer.pairs]
  | cons i xs ih =>
    cases vs with
    | nil => simp at eq
    | cons v vs =>
      have same := Nat.succ.inj eq
      simp [loop,next?,ih same,record,StreamTransfer.pairs,Except.map]

private theorem uncached {p : Parameters} (one : p.cache = 1) (h : RowSequence.next? p = some v) :
    Next ⟨p,[]⟩ v ⟨RowSequence.save p v,[]⟩ := by
  apply next_iff.mpr
  simp [next?,h,one,RowSequence.take,reserve,linear,RowSequence.save]

/-- At CACHE 1 the old nextval derivations embed exactly. Both row
transfer failures and errors after a successful prefix preserve effects. -/
theorem cache_one {p : Parameters} (one : p.cache = 1) :
    StreamTransfer.Loop fits xs p out t ↔
      Loop fits xs ⟨p,[]⟩ ⟨out,⟨t.after,[]⟩,t.values⟩ ∧
      t.exhausted = (match out with | .error code => code == "2200H" | _ => false) := by
  have forward : ∀ {p : Parameters} {xs : List Int} {fits out t}, p.cache = 1 →
      StreamTransfer.Loop fits xs p out t →
      Loop fits xs ⟨p,[]⟩ ⟨out,⟨t.after,[]⟩,t.values⟩ ∧
      t.exhausted = (match out with | .error code => code == "2200H" | _ => false) := by
    intro p xs fits out t unit h
    induction h with
    | empty => exact ⟨.empty,rfl⟩
    | exhausted limit => exact ⟨.exhausted limit,rfl⟩
    | mismatch step => exact ⟨.mismatch (uncached unit step),rfl⟩
    | emit step _ ih => exact ⟨.emit (uncached unit step) (ih unit).1,(ih unit).2⟩
    | fail step _ ih => exact ⟨.fail (uncached unit step) (ih unit).1,(ih unit).2⟩
  constructor
  · exact forward one
  · rintro ⟨run,flag⟩
    obtain ⟨actual,t',e⟩ : ∃ a b, StreamTransfer.run fits xs p = (a,b) := ⟨_,_,rfl⟩
    obtain ⟨old,flag'⟩ := forward one (StreamTransfer.loop_iff.mpr e)
    have eq := (loop_iff.mp old).symm.trans (loop_iff.mp run)
    cases t
    cases t'
    simp only [Result.mk.injEq,State.mk.injEq] at eq
    obtain ⟨rfl,⟨rfl,_⟩,rfl⟩ := eq
    simp only at flag flag'
    rw [StreamTransfer.loop_iff,e,flag,flag']


structure Input where
  entry : {s : State // Valid s}
  indices : Option (List Int)

def Input.eval (i : Input) (columns : List OutputColumn) : Result :=
  match i.indices with
  | none => ⟨.error "22004",i.entry.val,[]⟩
  | some xs => loop (StreamTransfer.acceptsNext columns) xs i.entry.val

def Input.Sound (i : Input) (columns : List OutputColumn) (result : Result) : Prop :=
  match i.indices with
  | none => result = ⟨.error "22004",i.entry.val,[]⟩
  | some xs => Loop (StreamTransfer.acceptsNext columns) xs i.entry.val result

theorem Input.sound_iff {i : Input} : i.Sound columns result ↔ i.eval columns = result := by
  cases h : i.indices <;> simp [Input.Sound,Input.eval,h,loop_iff,eq_comm]

private def bound? (j : Json) : Option (Option Int) := do
  if j == .null then return none
  let n ← j.getInt?.toOption
  guard (toJson n == j && -2147483648 ≤ n && n ≤ 2147483647)
  return some n

def read? (plan : BodyEffects.Stream) (target : Name) (doc : Json) : Option Input := do
  let .sequence t seq := plan | none
  guard (t == target && RuntimeSQL.simpleIdentifier seq)
  let o ← doc.getObj?.toOption
  guard (o.toList.all fun (k,_) =>
    ["tables","plpgsqlCompositeTypes","routineInvocationArguments","routineInvocationNulls",
      "plpgsqlRowSource"].contains k)
  let source ← o.get? "plpgsqlRowSource"
  let p ← (source.getObjValAs? Parameters "params").toOption
  let vs ← (source.getObjValAs? (List Int) "backendCache").toOption
  guard (source == Json.mkObj [("sequence",toJson seq),("params",toJson p),("backendCache",toJson vs)])
  guard (1 < p.cache && p.cache ≤ 256)
  let entry ← validate? p vs
  let [x,y] ← ((← o.get? "routineInvocationArguments").getArr?.toOption.map (·.toList)) | none
  guard ((o.get? "routineInvocationNulls").all (· == toJson [x == .null,y == .null]))
  let lo ← bound? x
  let hi ← bound? y
  let some l := lo | return ⟨entry,none⟩
  let some h := hi | return ⟨entry,none⟩
  let n := (h - l + 1).toNat
  guard (n ≤ 4096)
  return ⟨entry,some ((List.range n).map fun i => l + Int.ofNat i)⟩

structure Certificate (p : RowEntry.Plan r) (catalog types : Catalog) (doc : Json) where
  columns : List OutputColumn
  bound : tableRow? (catalog ++ types) none p.header.target = some columns
  context : ∃ ctx, RoutineContract.plContext? r catalog {compositeTypes := types} = some ctx ∧
    ctx.rowResult = some (.named columns) ∧ ctx.rowSet = p.header.many
  stream : BodyEffects.StreamProof r
  selected : p.use = .stream stream
  nonstrict : p.header.behavior.strict = false
  input : Input
  read : read? stream.plan p.header.target doc = some input
  result : Result
  sound : input.Sound columns result

def check? {r : Routine} (p : RowEntry.Plan r) (catalog types : Catalog) (doc : Json) :
    Option (Certificate p catalog types doc) := do
  guard (r.properties.isEmpty && p.header.many && r.arguments.length == 2)
  match selected : p.use, strict : p.header.behavior.strict,
      bound : tableRow? (catalog ++ types) none p.header.target with
  | .stream stream, false, some columns =>
    match decoded : read? stream.plan p.header.target doc with
    | none => none
    | some i =>
      return ⟨columns,bound,p.header.instantiate catalog {compositeTypes := types} columns bound,
        stream,selected,strict,i,decoded,i.eval columns,Input.sound_iff.mpr rfl⟩
  | _,_,_ => none

theorem Certificate.preserves {p : RowEntry.Plan r} (c : Certificate p catalog types doc) :
    Valid c.result.after := by
  have sound := c.sound
  unfold Input.Sound at sound
  split at sound
  · rw [sound]
    exact c.input.entry.property
  · exact sound.preserves c.input.entry.property

theorem Certificate.unique {p : RowEntry.Plan r} (a b : Certificate p catalog types doc) :
    a.result = b.result := by
  have columns := Option.some.inj (a.bound.symm.trans b.bound)
  have same := RowEntry.Use.stream.inj (a.selected.symm.trans b.selected)
  have input := a.read
  rw [same,b.read] at input
  rw [← Input.sound_iff.mp a.sound,← Input.sound_iff.mp b.sound,columns,Option.some.inj input]

def Certificate.report {p : RowEntry.Plan r} (c : Certificate p catalog types doc) : Json :=
  let fields := match c.result.outcome with
    | .ok rows => [("sqlstate",toJson "00000"),("rows",toJson rows)]
    | .error code => [("sqlstate",toJson code)]
  let s := c.result.after
  let effect := Json.mkObj [("nextval",toJson c.result.consumed),("last",toJson s.physical.last),
    ("called",toJson s.physical.called),("backendCache",toJson s.pending)]
  Json.mkObj ([("type",toJson p.header.target),("operation",toJson "sequence"),
    ("columns",toJson (c.columns.map (·.name))),("sequenceEffect",effect)] ++ fields)

def conditions : List String := [
  "The declaration is installed. The named result has exactly the supplied live fields in FROM order. Standard PL/pgSQL settings, operators, casts and UTF8 apply.",
  "The visible sequence permits stock nextval. The supplied parameters describe its physical state. The invoking backend holds precisely the supplied unconsumed suffix of the latest reservation, or no pending values when empty. No competing sequence activity, hooks or unrelated errors intervene."]

end SQLean.PLpgSQL.SequenceCache
