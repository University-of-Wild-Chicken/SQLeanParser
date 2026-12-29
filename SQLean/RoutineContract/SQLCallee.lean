import SQLean.SuppliedCall

/-! The operand types in an SQL function body come from the declared
input slots. Resolve against a caller-supplied overload registry,
keeping unevaluated defaults separate from final SELECT targets. -/
namespace SQLean.RoutineContract.SQLCallee
open Advanced SelectContract
open Lean (Json toJson)

inductive Site where
  | target | parameterDefault | fromItem | aggregate | heldCursor
  deriving DecidableEq, Repr, BEq

def Site.label : Site → String
  | .target => "projection"
  | .parameterDefault => "parameter-default"
  | .fromItem => "from-function"
  | .aggregate => "array-aggregate"
  | .heldCursor => "held-cursor"

structure Plan where
  site : Site
  command : ProcedureCall
  inputs : List ScalarInput
  expected : Option ScalarType

def input? (r : Routine) : Advanced.Expr → Option ScalarInput
  | .literal (.text _) => some (.unknown false)
  | .parameter (.numbered i) => do
    guard (i > 0)
    let a ← r.arguments[i-1]?
    return .known ⟨← routineType a.type,true⟩
  | .column none n none => do
    let [a] := r.arguments.filter (·.name == some n) | none
    return .known ⟨← routineType a.type,true⟩
  | .binary .add x y => do
    let .known a ← input? r x | none
    let .known b ← input? r y | none
    guard (a.base == .int32 && b.base == .int32)
    return .known ⟨.int32,true⟩
  | .concat (.literal (.text _)) y => do
    let .known b ← input? r y | none
    guard (b.base == .text)
    return .known ⟨.text,true⟩
  | _ => none

private def extract (r : Routine) : Option (Site × List Name × List Advanced.Expr) := do
  if let .quotedCommands [.cursor (.declare c),.ordinary (.query finish)] := r.body then
    let ⟨.select ⟨[.expression (.call path []) none],none,none,[],none,false,[]⟩,
        [],false,[],none,none,[],false⟩ := c.query | none
    let ⟨.select ⟨[.expression (.literal (.bool _)) none],none,none,[],none,false,[]⟩,
        [],false,[],none,none,[],false⟩ := finish | none
    guard (r.arguments.isEmpty && r.defaults.isEmpty && r.properties.isEmpty && exactIdentifier c.name &&
      c.options.isEmpty && c.hold == some true && c.into.isNone)
    return (.heldCursor,path,[])
  let .quoted [.query ⟨.select ⟨[.expression x none],src,none,[],none,false,[]⟩,
      [],false,[],limit,none,[],false⟩] := r.body | none
  guard (limit.all (fun v => v == .literal (.int 1)))
  match r.defaults,src,x with
  | [],some (.rangeFunction (.call ["generate_series"] [.literal (.int a),.literal (.int b)])
      (some alias) [] false false),.cast (.call ["array_agg"]
        [.call path [.cast (.column none arg none) ⟨.text,[]⟩]]) ⟨.text,[]⟩ =>
    guard (r.arguments.isEmpty && r.properties.isEmpty && a ≤ 2147483647 && b ≤ 2147483647 &&
      exactIdentifier alias && alias == arg && !["array_agg","generate_series"].contains (path.getLast?.getD ""))
    return (.aggregate,path,[.cast (.column none arg) ⟨.text,[]⟩])
  | [],none,.call path args => return (.target,path,args)
  | [(0,.call path [])],none,.column none n none =>
    let [a] := r.arguments | none
    guard (a.name == some n && routineType a.type == some .int32)
    return (.parameterDefault,path,[])
  | [],some (.rangeFunction (.call path []) none [] false false),.parameter (.numbered 1) =>
    let [a] := r.arguments | none
    guard (routineType a.type == some .int32)
    return (.fromItem,path,[])
  | _,_,_ => none

/-- The supplied list is the effective application search path, with
stock pg_catalog implicitly first. Temporary namespaces are ineligible
for function lookup, and unexpanded path tokens need a session. -/
private def applicationSchema (n : Name) :=
  exactIdentifier n && !n.startsWith "pg_" && !["information_schema","$user"].contains n

/-- The SQL-standard forms and a single quoted SELECT share a
source-free expression scope. A bare parameter name is resolved in
the caller, independently of the callee's named argument labels. -/
private def projection? : RoutineBody → Option Advanced.Expr
  | .directReturn e | .atomic [] (some e) => some e
  | .quoted [.query q] | .atomic [.query q] none => do
    let .select s := q.body | none
    let [.expression e none] := s.items | none
    guard (q == {body := .select {items := s.items}})
    return e
  | _ => none

private def projectionInput? (r : Routine) : Advanced.Expr → Option ScalarInput
  | .null => some (.unknown true)
  | .literal (.bool _) => some (.known ⟨.bool,false⟩)
  | .literal (.int n) => do
    guard (0 ≤ n && n ≤ 2147483647)
    return .known ⟨.int32,false⟩
  | .cast .null t => do
    guard (signatureType t)
    return .known ⟨← routineType t,true⟩
  | e => input? r e

private def simpleHeader (r : Routine) :=
  headerSupported r && r.arguments.all (·.mode == .input) && !hasPolySignature r &&
    (r.properties.isEmpty || r.properties == [.volatility "immutable"]) && bodyAccessSupported r

private def projectionCall? (r : Routine) : Option ProcedureCall := do
  let expr ← projection? r.body
  let (path,args,names) ← match expr with
    | .call path args => some (path,args,[])
    | .namedCall path written => some (path,written.map (·.expression),written.zipIdx.filterMap fun
        | (.named n _ spelling,i) => some (i,n,spelling)
        | _ => none)
    | _ => none
  guard (r.defaults.isEmpty && path.all exactIdentifier && names.all (fun (_,n,_) => exactIdentifier n))
  let base ← CallContract.expressionCall? path args
  return {base with namedArguments := names}

private def projectionPlan? (r : Routine) : Option Plan := do
  let cmd ← projectionCall? r
  let .scalar target := r.result | none
  guard (cmd.name != r.name && cmd.arguments.length ≤ 100 && CallContract.namesInOrder cmd)
  -- A qualified application namespace must occur on the supplied
  -- effective path. Unqualified names also see the implicit pg_catalog.
  guard (cmd.schema.any applicationSchema ||
    (InitialCatalog.QueryLookup.callFailure (cmd.schema.toList ++ [cmd.name]) cmd.arguments
      (!cmd.namedArguments.isEmpty) matches some (.noRoutine _)))
  return ⟨.target,cmd,← cmd.arguments.mapM (projectionInput? r),some (← routineType target)⟩

def plan? (r : Routine) : Option Plan := do
  guard (simpleHeader r)
  if let some plan := projectionPlan? r then return plan
  let (site,path,args) ← extract r
  let cmd ← CallContract.expressionCall? path args
  guard (cmd.name != r.name && cmd.schema.all (· == "public") && path.all exactIdentifier &&
    args.length ≤ 100 && (InitialCatalog.QueryLookup.callFailure path args false matches some (.noRoutine _)))
  let inputs ← if site == .aggregate then some [.known ⟨.text,false⟩] else args.mapM (input? r)
  let target ← match r.result with
    | .scalar t => some <$> routineType t
    | .voidFunction => some none
    | _ => none
  let outputOk : Bool := match site with
    | .target => true
    | .fromItem | .parameterDefault => target == some .int32
    | .aggregate => target == some .text
    | .heldCursor => target == some .bool
  guard outputOk
  return ⟨site,cmd,inputs,if site == .target || site == .parameterDefault then target else none⟩

private def registry? (schema : String) : Option CallContract.Registry := do
  let doc ← (Json.parse schema >>= Json.getObj?).toOption
  guard (doc.toList.all fun (key,val) => ["tables","routineRegistry"].contains key ||
    (key == "rawModeVariables" && val == Json.arr #[]))
  let some reg ← (CallContract.decodeRegistry schema).toOption | none
  guard (reg.wellFormed && reg.concrete && !reg.searchPath.isEmpty && reg.searchPath.all applicationSchema &&
    reg.definitions.all (fun d => d.schema.any reg.searchPath.contains))
  return reg

/-- Expression transformation precedes the call's size and notation
checks, all of which precede overload lookup. A preceding operand with
unknown semantics prevents any claim about a later error. -/
inductive Problem where
  | missingColumn | missingParameter | defaultValue | tooMany | notationError
  deriving DecidableEq, BEq

def Problem.diagnostic : Problem → Diagnostic
  | .missingColumn => ⟨"postgresql.42703","No column or SQL parameter supplies the argument"⟩
  | .missingParameter => ⟨"postgresql.42P02","The SQL input parameter index is out of range"⟩
  | .defaultValue => ⟨"postgresql.42601","DEFAULT is not allowed in a function argument"⟩
  | .tooMany => ⟨"postgresql.54023","Too many arguments"⟩
  | .notationError => ⟨"postgresql.42601","Named arguments must follow positional arguments and occur once"⟩

private def operandIssue? (r : Routine) : Advanced.Expr → Option Problem
  | .column none n none => do
    guard (exactIdentifier n && !r.arguments.any (·.name == some n))
    return .missingColumn
  | .parameter (.numbered i) => do
    guard (r.arguments.length < i && i ≤ 2147483647)
    return .missingParameter
  | .setToDefault => some .defaultValue
  | _ => none

inductive FirstFailure (r : Routine) : List Advanced.Expr → Problem → Prop where
  | here (blocked : projectionInput? r e = none) (issue : operandIssue? r e = some why) :
      FirstFailure r (e :: rest) why
  | later (passed : projectionInput? r e = some t) (next : FirstFailure r rest why) :
      FirstFailure r (e :: rest) why

theorem FirstFailure.unique {r args i j} (a : FirstFailure r args i)
    (b : FirstFailure r args j) : i = j := by
  induction a generalizing j with
  | here => cases b <;> simp_all
  | later _ _ ih => cases b <;> simp_all <;> exact ih (by assumption)

theorem FirstFailure.noTransform {r args i} (h : FirstFailure r args i) :
    args.mapM (projectionInput? r) = none := by
  induction h with
  | here blocked _ => simp [List.mapM_cons,blocked]
  | later passed _ ih => simp [List.mapM_cons,passed,ih]

private def firstFailure? (r : Routine) :
    (args : List Advanced.Expr) → Option {why // FirstFailure r args why}
  | [] => none
  | e :: rest => do
    match typed : projectionInput? r e with
    | some _ =>
      let tail ← firstFailure? r rest
      return ⟨_,.later typed tail.property⟩
    | none =>
      match h : operandIssue? r e with
      | some _ => return ⟨_,.here typed h⟩
      | none => none

inductive BeforeLookup (r : Routine) (cmd : ProcedureCall) : Problem → Prop where
  | operand (first : FirstFailure r cmd.arguments why) : BeforeLookup r cmd why
  | size (typed : cmd.arguments.mapM (projectionInput? r) = some ts)
      (large : 100 < cmd.arguments.length) : BeforeLookup r cmd .tooMany
  | order (typed : cmd.arguments.mapM (projectionInput? r) = some ts)
      (bound : cmd.arguments.length ≤ 100) (bad : CallContract.namesInOrder cmd = false) :
      BeforeLookup r cmd .notationError

theorem BeforeLookup.unique {r cmd i j} (a : BeforeLookup r cmd i)
    (b : BeforeLookup r cmd j) : i = j := by
  cases a with
  | operand first =>
    have blocked := first.noTransform
    cases b with
    | operand other => exact first.unique other
    | _ => simp_all
  | size typed large =>
    cases b with
    | operand first => exact absurd first.noTransform (by simp [typed])
    | order => omega
    | size => rfl
  | order typed bound _ =>
    cases b with
    | operand first => exact absurd first.noTransform (by simp [typed])
    | order => rfl
    | size => omega

structure Refusal (r : Routine) where
  header : simpleHeader r = true
  cmd : ProcedureCall
  origin : projectionCall? r = some cmd
  issue : Problem
  proof : BeforeLookup r cmd issue

theorem Refusal.unique {r} (a b : Refusal r) : a.issue = b.issue := by
  have cmd := Option.some.inj (a.origin.symm.trans b.origin)
  exact a.proof.unique (cmd.symm ▸ b.proof)

def refuse? (r : Routine) : Option (Refusal r) := do
  let .isTrue header := (inferInstance : Decidable (simpleHeader r = true)) | none
  match origin : projectionCall? r with
  | none => none
  | some cmd =>
    guard (!cmd.namedArguments.isEmpty && (r.result matches .scalar _))
    match typed : cmd.arguments.mapM (projectionInput? r) with
    | none =>
      let first ← firstFailure? r cmd.arguments
      return ⟨header,cmd,origin,_,.operand first.property⟩
    | some _ =>
      if bound : cmd.arguments.length ≤ 100 then
        if bad : CallContract.namesInOrder cmd = false then
          return ⟨header,cmd,origin,_,.order typed bound bad⟩
        none
      else return ⟨header,cmd,origin,_,.size typed (Nat.lt_of_not_ge bound)⟩

def suppliedRegistry (schema : String) := (registry? schema).isSome

/-- Restrict the additional return-check fallback to callers who
actually supplied an application registry beyond the public profile. -/
def additionalPath (schema : String) :=
  (registry? schema).any (fun reg => reg.searchPath != ["public"])

/-- The arity requires at least this many trailing defaults. With
named notation the actual omitted positions are checked separately. -/
def applicable (arity : Nat) (r : Routine) : Bool :=
  r.arguments.all (·.mode == .input) && arity ≤ r.arguments.length &&
    ((List.range r.arguments.length).drop arity).all (fun i => (r.defaults.lookup i).isSome)

/-- An overload competes using its types in *written* order. Two
declarations can therefore compete with different pg_proc identities.
A declaration that lacks a required label cannot shadow anything. -/
def offered (p : Plan) (r : Routine) : Option (List ScalarType) := do
  guard (applicable p.inputs.length r)
  let slots ← CallContract.namedPositions? r p.command
  slots.mapM (fun i => (CallContract.signature r)[i]?)

def omittedSlots (r : Routine) (slots : List Nat) :=
  (List.range r.arguments.length).filter (fun i => !slots.contains i)

/-- Every formal is accounted for exactly once, by a written value
or by a stored default, including gaps inside the named suffix. -/
structure Placement (p : Plan) (r : Routine) (slots : List Nat) : Prop where
  lookup : CallContract.namedPositions? r p.command = some slots
  arity : slots.length = p.inputs.length
  partition : (slots ++ omittedSlots r slots).Perm (List.range r.arguments.length)
  defaults : (omittedSlots r slots).all (fun i => (r.defaults.lookup i).isSome) = true

theorem Placement.once {p r slots} (h : Placement p r slots) :
    (slots ++ omittedSlots r slots).Nodup := h.partition.nodup_iff.mpr List.nodup_range

theorem Placement.omitted {p r slots i} (h : Placement p r slots)
    (bound : i < r.arguments.length) (unused : i ∉ slots) : ∃ value, r.defaults.lookup i = some value := by
  have omitted : i ∈ omittedSlots r slots := by simp [omittedSlots,bound,unused]
  exact Option.isSome_iff_exists.mp (List.all_eq_true.mp h.defaults i omitted)

theorem Placement.unique {p r a b} (h : Placement p r a) (k : Placement p r b) : a = b :=
  Option.some.inj (h.lookup.symm.trans k.lookup)

private def placement? (p : Plan) (r : Routine) : Option {slots // Placement p r slots} := do
  match lookup : CallContract.namedPositions? r p.command with
  | some slots =>
    if count : slots.length = p.inputs.length then
      if all : (slots ++ omittedSlots r slots).Perm (List.range r.arguments.length) then
        if stored : (omittedSlots r slots).all (fun i => (r.defaults.lookup i).isSome) then
          return ⟨slots,lookup,count,all,stored⟩
    none
  | none => none

def search (reg : CallContract.Registry) (p : Plan) :=
  p.command.schema.map List.singleton |>.getD reg.searchPath

/-- Earlier namespaces can hide even declarations of different arity
when their default-expanded argument lists agree at the supplied slots. -/
def competing (reg : CallContract.Registry) (p : Plan) (r : Routine) (ns : Name) :=
  (offered p r).any fun types => reg.definitions.any fun d =>
    d.schema == some ns && d.name == p.command.name && offered p d == some types

def firstSchema (reg : CallContract.Registry) (p : Plan) (r : Routine) : Option Name :=
  (search reg p).find? (competing reg p r)

structure Selected (reg : CallContract.Registry) (p : Plan) (r : Routine) : Prop where
  ranked : CallContract.rankApplication reg p.command p.inputs = .selected r
  arguments : applicable p.inputs.length r = true
  placed : ∃ slots, Placement p r slots
  visible : firstSchema reg p r = r.schema

theorem Selected.defaultCount {reg p r} (s : Selected reg p r) :
    ∃ slots, Placement p r slots ∧ (omittedSlots r slots).length = r.arguments.length - p.inputs.length := by
  obtain ⟨slots,h⟩ := s.placed
  have n := h.partition.length_eq
  rw [List.length_append,List.length_range,h.arity] at n
  exact ⟨slots,h,by omega⟩

theorem Selected.omitted {reg p r} (s : Selected reg p r) :
    p.inputs.length ≤ r.arguments.length ∧
    ∀ i ∈ (List.range r.arguments.length).drop p.inputs.length, (r.defaults.lookup i).isSome = true := by
  have h := s.arguments
  simp [applicable] at h
  exact ⟨h.1.2,by simpa using h.2⟩

theorem Selected.precedence {reg p r ns} (s : Selected reg p r) (schema : r.schema = some ns) :
    ∃ earlier later, search reg p = earlier ++ ns :: later ∧
      (∀ n ∈ earlier, competing reg p r n = false) ∧ competing reg p r ns = true := by
  have h := s.visible.trans schema
  obtain ⟨hit,earlier,later,split,prior⟩ := List.find?_eq_some_iff_append.mp h
  exact ⟨earlier,later,split,by simpa using prior,hit⟩

/-- A void function is still a function. Its result can be discarded
or assigned to text by the stock assignment cast through I/O. The
array_agg projection needs an array type for its element. -/
inductive VoidUse : Site → Option ScalarType → Option String → Prop where
  | discard : VoidUse .target none none
  | text : VoidUse .target (some .text) none
  | cursor : VoidUse .heldCursor none none
  | fromItem : VoidUse .fromItem none none
  | intDefault : VoidUse .parameterDefault (some .int32) (some "42804")
  | incompatible (ty : t = .int32 ∨ t = .bool ∨ t = .doublePrecision) :
      VoidUse .target (some t) (some "42P13")
  | noArray : VoidUse .aggregate none (some "42704")

theorem VoidUse.unique {site target i j} (left : VoidUse site target i)
    (right : VoidUse site target j) : i = j := by
  cases left <;> cases right <;> simp_all

def voidUse? : (site : Site) → (target : Option ScalarType) →
    Option {i // VoidUse site target i}
  | .target, none => some ⟨_,.discard⟩
  | .target, some .text => some ⟨_,.text⟩
  | .target, some .int32 => some ⟨_,.incompatible (.inl rfl)⟩
  | .target, some .bool => some ⟨_,.incompatible (.inr (.inl rfl))⟩
  | .target, some .doublePrecision => some ⟨_,.incompatible (.inr (.inr rfl))⟩
  | .heldCursor, none => some ⟨_,.cursor⟩
  | .fromItem, none => some ⟨_,.fromItem⟩
  | .parameterDefault, some .int32 => some ⟨_,.intDefault⟩
  | .aggregate, none => some ⟨_,.noArray⟩
  | _, _ => none

/-- When binding succeeds we preserve the actual selected definition
even if its result fails the subsequent assignment check. -/
inductive Decision (reg : CallContract.Registry) (p : Plan) : Option String → Option Routine → Prop where
  | missing (absent : CallContract.visibleNamed reg p.command = []) : Decision reg p (some "42883") none
  | mismatch (ranked : CallContract.rankApplication reg p.command p.inputs = .absent) :
      Decision reg p (some "42883") none
  | ambiguous (ranked : CallContract.rankApplication reg p.command p.inputs = .ambiguous) :
      Decision reg p (some "42725") none
  | conversion (ranked : CallContract.rankApplication reg p.command p.inputs = .badInput state) :
      Decision reg p (some state) none
  | procedure (chosen : Selected reg p r) (kind : r.result = .procedure) :
      Decision reg p (some "42809") (some r)
  | voidResult (chosen : Selected reg p r) (kind : r.result = .voidFunction)
      (result : VoidUse p.site p.expected issue) : Decision reg p issue (some r)
  | selected (chosen : Selected reg p r)
      (returns : r.result = .scalar t) (resolved : routineType t = some ty)
      (coercion : (p.expected.map (fieldAssignment? ty) |>.getD (some true)) = some fits) :
      Decision reg p (if fits then none else some (if p.site == .parameterDefault then "42804" else "42P13"))
        (some r)

structure Request (r : Routine) where
  plan : Plan
  origin : plan? r = some plan

def request? (r : Routine) : Option (Request r) := do
  match origin : plan? r with
  | some p => return ⟨p,origin⟩
  | none => none

structure Checked {r} (req : Request r) (schema : String) where
  registry : CallContract.Registry
  supplied : registry? schema = some registry
  issue : Option String
  selected : Option Routine
  decision : Decision registry req.plan issue selected

def specialize? {r} (req : Request r) (schema : String) : Option (Checked req schema) := do
  match supplied : registry? schema with
  | none => none
  | some reg =>
    let p := req.plan
    guard (p.command.schema.all reg.searchPath.contains)
    guard (p.site != .aggregate || !reg.definitions.any (fun d => ["array_agg","generate_series"].contains d.name))
    if absent : CallContract.visibleNamed reg p.command = [] then
      return ⟨reg,supplied,_,_,.missing absent⟩
    match ranked : CallContract.rankApplication reg p.command p.inputs with
    | .absent => return ⟨reg,supplied,_,_,.mismatch ranked⟩
    | .ambiguous => return ⟨reg,supplied,_,_,.ambiguous ranked⟩
    | .badInput _ => return ⟨reg,supplied,_,_,.conversion ranked⟩
    | .selected fn =>
      let .isTrue visible := (inferInstance : Decidable (firstSchema reg p fn = fn.schema)) | none
      let .isTrue args := (inferInstance : Decidable (applicable p.inputs.length fn = true)) | none
      let slots ← placement? p fn
      let chosen : Selected reg p fn := ⟨ranked,args,⟨slots.val,slots.property⟩,visible⟩
      match returns : fn.result with
      | .procedure => return ⟨reg,supplied,_,_,.procedure chosen returns⟩
      | .voidFunction =>
        let result ← voidUse? p.site p.expected
        return ⟨reg,supplied,_,_,.voidResult chosen returns result.property⟩
      | .scalar t =>
        match resolved : routineType t with
        | some ty =>
          guard (p.site != .aggregate || ty == .text || ty == .int32)
          match coercion : (p.expected.map (fieldAssignment? ty) |>.getD (some true)) with
          | some _ => return ⟨reg,supplied,_,_,.selected chosen returns resolved coercion⟩
          | none => none
        | none => none
      | _ => none
    | _ => none

theorem selectedUnique {reg : CallContract.Registry} {p : Plan} {a b}
    (left : CallContract.rankApplication reg p.command p.inputs = .selected a)
    (right : CallContract.rankApplication reg p.command p.inputs = .selected b) : a = b :=
  CallContract.Ranking.selected.inj (left.symm.trans right)

theorem Decision.binding {reg p r issue} (d : Decision reg p issue (some r)) : Selected reg p r := by
  cases d <;> assumption

theorem selectedVisible {reg p r issue} (d : Decision reg p issue (some r)) :
    firstSchema reg p r = r.schema := d.binding.visible

theorem bindingUnique {reg p a b i j}
    (left : Decision reg p i (some a)) (right : Decision reg p j (some b)) : a = b :=
  selectedUnique (reg := reg) (p := p) left.binding.ranked right.binding.ranked

theorem procedureError {reg p r issue} (d : Decision reg p issue (some r))
    (kind : r.result = .procedure) : issue = some "42809" := by
  cases d <;> simp_all

/-- Once a signature has won, its kind and the result context
determine a unique success or diagnostic for the call. -/
theorem resultUnique {reg p a b i j}
    (left : Decision reg p i (some a)) (right : Decision reg p j (some b)) : i = j := by
  have same := bindingUnique left right
  subst b
  cases left <;> cases right <;> first | exact VoidUse.unique (by assumption) (by assumption) | simp_all

def Request.detail {r} (req : Request r) (typeLabel : ScalarType → String) : Json :=
  let p := req.plan
  let names := if p.command.namedArguments.isEmpty then [] else
    [("argumentNames",toJson ((List.range p.inputs.length).map fun i =>
      (p.command.namedArguments.lookup i).map Prod.fst))]
  Json.mkObj (names ++ [("site",toJson p.site.label),("callee",toJson p.command.name),
    ("schema",toJson p.command.schema),("assignment",toJson (p.expected.map typeLabel)),
    ("arguments",toJson (p.inputs.map fun a => (a.base.map typeLabel).getD "unknown"))])

def Checked.detail {r schema} {req : Request r} (cert : Checked req schema)
    (typeLabel : ScalarType → String) : Json :=
  let info := req.detail typeLabel
  let info := info.setObjVal! "searchPath" (toJson cert.registry.searchPath)
  let info := info.setObjVal! "selectedSchema" (toJson (cert.selected.bind (·.schema)))
  let info := match cert.selected with
    | some fn =>
      let info := if req.plan.command.namedArguments.isEmpty then info else
        match CallContract.namedPositions? fn req.plan.command with
        | some slots => (info.setObjVal! "positions" (toJson slots)).setObjVal! "defaults" (toJson (omittedSlots fn slots))
        | none => info
      let count := fn.arguments.length - req.plan.inputs.length
      if fn.defaults.isEmpty && (fn.result matches .scalar _) then info else
        (info.setObjVal! "omittedDefaults" (toJson count)).setObjVal! "selectedKind"
          (if fn.result == RoutineResult.procedure then "procedure"
           else if fn.result == RoutineResult.voidFunction then "void-function" else "function")
    | none => info
  info.setObjVal! "selectedInputs" (toJson (cert.selected.map fun fn =>
    (CallContract.signature fn).map typeLabel))

def conditions := [
  "The registry closes ordinary overloads on the listed usable application schemas in order, after stock pg_catalog. An explicit qualifier restricts lookup to that schema. No additional type, cast or operator competes.",
  "Creation namespace, overload identity, EXECUTE privilege and execution are external. This is SQL body and default-expression typing only."]

def Request.report {r} (req : Request r) (typeLabel : ScalarType → String) : Json :=
  Json.mkObj [("kind","sql-callee"),("stage","conditional-sql-body"),
    ("lookup",req.detail typeLabel),("conditions",toJson conditions),
    ("obligations",toJson ["routineRegistry","resolve-input-overload","assign-selected-result"])]

end SQLean.RoutineContract.SQLCallee
