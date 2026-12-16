import SQLean.RoutineContract.Spec
import SQLean.WindowContract.Spec
import SQLean.LanguageRoutineContract.Spec

/-! Additional rules of the built-in SQL validator. Routine options are
checked by the separate declaration judgment. The body calculus uses the
stock scalar catalog. Missing objects need closed inventories. -/
namespace SQLean.RoutineContract.SQLDefinition
open Advanced

def safeSettings (r : Routine) : Bool :=
  r.properties.all fun
    | .config (.set n _) => ["work_mem","client_min_messages"].contains n.toLower || constantBody r
    | .config _ => constantBody r
    | _ => true

def analysisProperties (r : Routine) :=
  r.properties.filter fun | .leakproof _ | .config _ => false | _ => true

def bodyForAnalysis (r : Routine) := {r with properties := analysisProperties r}

/-- A NULL default or a value of concrete type can occupy an anyelement
slot. Default expressions are still analyzed during declaration, independently
of the deferral of the body. Retain a narrow literal-only fragment here. -/
def polyDefaults (r : Routine) : Bool :=
  defaultOrder r && r.defaults.all fun (i,e) => Id.run do
    let some a := r.arguments[i]? | return false
    unless a.mode == .input do return false
    if let some p := polyType? a.type then
      return p.shape == .element && match e with
        | .null | .cast (.literal (.text _)) ⟨.text,[]⟩ => true
        | _ => false
    return routineType a.type == some .bool && (e matches .literal (.bool _))

/-- Multiple OUT parameters give the routine the record result OID. At
definition a single record-valued field can supply this OID. The eventual
call independently checks the tuple descriptor. Analyze every ROW field
under the same scalar environment and with no FROM or aggregate scope. -/
def recordProjection (r : Routine) : Option Routine := do
  let q ← outputRowQuery? r
  return {bodyForAnalysis r with
    arguments := [], result := .voidFunction,
    body := .quoted [.query q]}

def seriesAlias : Option Advanced.From → Option Name
  | some (.rangeFunction (.call ["generate_series"] [.literal (.int lo), .literal (.int hi)]) (some alias) [] false false) =>
    if lo ≥ 0 && lo ≤ 2147483647 && hi ≥ 0 && hi ≤ 2147483647 && ConversionContract.nameOk alias then
      some alias
    else none
  | _ => none

/-- In the stock catalog array_agg(int4) gives int4[], including at a
window call. Check the underlying element in the original input scope and
the entire referenced window with its frame, separately. This projection
asserts the type at definition time only. -/
def arrayWindowProjection (r : Routine) : Option Routine := do
  let .setOf ty := r.result | none
  guard (routineType ty == some (.array .int32) && r.arguments.all (·.mode == .input))
  let .quoted [.query ⟨.namedWindows sel [d] keys,[],false,[],none,none,[],false⟩] := r.body | none
  let ⟨[.expression (.pgScalar (.appliedWindow (.reference window)) [.call ["array_agg"] [.column none col none]]) alias],
        src,none,[],none,false,[]⟩ := sel | none
  guard (seriesAlias src == some col && d.name == window)
  let projected := {sel with items := [.expression (.array [.column none col none]) alias]}
  let .ok (arrayQuery,[probe]) := WindowContract.resolvedQueries {body := .namedWindows projected [d] keys} | none
  return {bodyForAnalysis r with body := .quoted [.query probe,.query arrayQuery]}

private def intArg (r : Routine) : Advanced.Expr → Bool
  | .column none n none => (inputArgs r).any (fun a => a.name == some n && routineType a.type == some .int32)
  | .parameter (.numbered n) =>
    n > 0 && (inputArgs r)[n-1]?.any (fun a => routineType a.type == some .int32)
  | .literal (.int i) => i ≥ 0 && i ≤ 2147483647
  | _ => false

def intSum (r : Routine) : Advanced.Expr → Bool
  | .binary .add x y => intArg r x && intArg r y
  | _ => false

def incompatibleResult (r : Routine) : Bool := Id.run do
  let .quoted [.query ⟨.select ⟨[.expression e _],none,none,[],none,false,[]⟩,
                       [],false,[],none,none,[],false⟩] := r.body | return false
  -- A bare SELECT string has already become text at the result boundary.
  -- The casts between int4 and bool are explicit-only in pg_cast.
  if let .scalar t := r.result then
    if (outputArgs r).isEmpty then
      match routineType t, e with
      | some .int32, .literal (.text _) | some .int32, .literal (.bool _) => return true
      | some .bool, .literal (.int i) => return 0 ≤ i && i ≤ 2147483647
      | _, _ => return false
  -- One scalar field cannot fill a record of several OUT arguments.
  return (outputArgs r).length > 1 && intSum r e

def dateIntComparison (r : Routine) : Bool := Id.run do
  let .directReturn (.binary op (.column none n none) (.literal (.int v))) := r.body | return false
  return (op matches .gt | .lt | .ge | .le | .eq | .ne) && v ≥ 0 && v ≤ 2147483647 &&
    (inputArgs r).any (fun a => a.name == some n && routineType a.type == some .date)

/-- Prove only negative lookups for a simple, first call with bound arguments.
A single-argument invocation can also be a type coercion. A same-name call
can resolve against the routine that is being installed. -/
def absentFirstCallWith (missing : Name → Bool) (r : Advanced.Routine) : Bool := Id.run do
  let bound := fun (e : Advanced.Expr) => match e with
    | .literal (.text _) => true
    | .concat (.literal (.text _)) (.parameter (.numbered i)) =>
      i > 0 && (RoutineContract.inputArgs r)[i-1]?.any (fun a => RoutineContract.routineType a.type == some .text)
    | .parameter (.numbered i) => i > 0 && i ≤ (RoutineContract.inputArgs r).length
    | .column none n none => (RoutineContract.inputArgs r).any (fun a => a.name == some n)
    | _ => false
  let query := fun (q : Advanced.Query) => do
    guard q.ctes.isEmpty
    let .select sel := q.body | none
    match sel.source,sel.items with
    | none, .expression (.call [n] args) _ :: _ => some (n,args)
    | some src, .expression (.cast (.call _ [.call [n] [.cast (.column none col none) ⟨.text,[]⟩]]) _) _ :: _ =>
      -- PostgreSQL transforms operands before the enclosing call. The sole
      -- operand here is the range alias already bound by the FROM clause.
      guard (seriesAlias (some src) == some col)
      return (n,[])
    | some (.functionTable _ [.call [n] args]),_ =>
      -- The callee must be found before its result definition is checked.
      -- No prior range or sibling call can hide a failure in the arguments.
      let values := args.map (bindPagination r .empty)
      return (n,values)
    | some (.rangeFunction (.call [n] args) ..),_ => some (n,args)
    | _,_ => none
  let some (n,args) := (match r.defaults with
    | (_, .call [n] []) :: _ => some (n,[])
    | [] =>
      match r.body with
      | .quoted (.query q :: _) | .atomic (.query q :: _) _ => query q
      | .quotedCommands (.cursor (.declare c) :: _) => query c.query
      | .quotedCommands (.procedureCall c :: _) =>
        if c.schema.isNone && c.namedArguments.isEmpty && !c.variadic && c.modifier == Advanced.CallModifier.ordinary &&
          c.orderBy.isEmpty then some (c.name,c.arguments) else none
      | _ => none
    | _ => none) | return false
  -- ParseFuncOrColumn rejects over-limit calls before looking up candidates.
  return args.length ≤ 100 && n != r.name && ConversionContract.nameOk n &&
    args.all (fun e => bound e || intArg r e || intSum r e) && missing n

def firstDefaultCast? (r : Routine) : Option (Option Name × Name) := do
  let (_, .fieldSelect (.cast (.literal (.text _)) ⟨.named ns name,[]⟩) _) :: _ := r.defaults | none
  return (ns,name)

def missingCastType (s : LanguageRoutineContract.State) (r : Routine) : Bool := Id.run do
  let some (ns,name) := firstDefaultCast? r | return false
  return s.closedTypes && ns.all s.searchPath.contains && ConversionContract.nameOk name &&
    !s.types.any (fun t => t.name == name && ns.all (· == t.schema))

/-- Resolve an unambiguous call to pg_catalog.nextval(regclass). The unknown
literal is converted by regclassin during analysis, before invoking nextval.
Restrict the name to a single unquoted lower-case relation identifier. -/
def firstNextvalInput? (r : Routine) : Option Name := do
  let expr := match r.defaults, r.body with
    | (_, e) :: _, _ | [], .directReturn e => some e
    | _, _ => none
  let some (.call ["nextval"] [.literal (.text n)]) := expr | none
  guard (r.name != "nextval" && n.toList.head?.any Char.isAlpha &&
    n.toList.all (fun c => c.isAlphanum || c == '_') && n == n.toLower && ConversionContract.nameOk n)
  return n

def missingSequence (s : LanguageRoutineContract.State) (r : Routine) : Bool := Id.run do
  let some names := s.visibleRelations | return false
  let some n := firstNextvalInput? r | return false
  let candidates := s.existing.filter fun p => p.name == "nextval" && s.searchPath.contains p.schema
  let [f] := candidates | return false
  return s.closedRoutines.contains "nextval" && f.schema == "pg_catalog" &&
    f.args == [2205] && !names.any (·.2 == n)

end SQLean.RoutineContract.SQLDefinition
