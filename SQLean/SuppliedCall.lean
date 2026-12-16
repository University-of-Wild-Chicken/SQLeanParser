import SQLean.SuppliedBoundary
import SQLean.RoutineContract.Spec

/-! Scalar lookup under a supplied routine inventory. A registry closes the
visible overload set. Only a separate namespace inventory can rule out an
explicitly named schema. Neither follows from a list of tables. -/
namespace SQLean.SuppliedCall
open Advanced SelectContract
open Lean (Json)

def profileName := "sqlean-pg16-supplied-scalar-calls-v0.1"
abbrev E := Advanced.Expr
abbrev Q := Advanced.Query

structure Snapshot where
  routines : CallContract.Registry
  namespaces : Option CallContract.CreationContext

private def decode (schema : String) : Option Snapshot := do
  let obj ← (Json.parse schema >>= Json.getObj?).toOption
  guard (obj.toList.all fun (k,_) => ["tables","routineRegistry","routineCreation"].contains k)
  let some reg ← (CallContract.decodeRegistry schema).toOption | none
  let ns ← (CallContract.decodeCreation schema).toOption
  guard (reg.wellFormed && reg.concrete && reg.searchPath == ["public"] &&
    reg.definitions.all (·.schema == some "public") &&
    ns.all (fun c => c.wellFormed && c.namespaces.contains "public"))
  return ⟨reg,ns⟩

/-- Retain named positions, including the original notation, in the
ordinary overload resolver shared by SELECT applications and CALL. -/
private def application (e : E) : Option ProcedureCall := do
  let (path,args,names) ← match e with
    | .call path args => some (path,args,[])
    | .namedCall path written => some (path,written.map (·.expression),written.zipIdx.filterMap fun
        | (.named n _ notationKind,i) => some (i,n,notationKind)
        | _ => none)
    | _ => none
  let call ← CallContract.expressionCall? path args
  let cmd := {call with namedArguments := names}
  guard (path.all TableNamespace.idOK && args.length ≤ 100 &&
    names.all (fun (_,n,_) => TableNamespace.idOK n) && CallContract.namesInOrder cmd)
  return cmd

private def atom : E → Bool
  | .literal _ | .null | .decimal _ | .unary .neg (.literal (.int _)) => true
  | .cast (.literal _) _ | .cast .null _ => true
  | _ => false

private def simple : E → Bool
  | .array xs => xs.all atom
  | e => atom e

/-- Exactly one subexpression is replaced, after lookup. The remaining
operands contain no parameter, relation, or call to a user function. -/
structure Site where
  term : E
  plug : E → E

private def site (e : E) : Option Site := do
  match e with
  | .isNull a n => return ⟨a,fun x => .isNull x n⟩
  | .extract f a => return ⟨a,fun x => .extract f x⟩
  | .substring f (a::xs) =>
    guard (xs.all simple)
    return ⟨a,fun x => .substring f (x::xs)⟩
  | .concat a b => guard (simple b); return ⟨a,fun x => .concat x b⟩
  | .containment a b rev => guard (simple b); return ⟨a,fun x => .containment x b rev⟩
  | .overlap a b => guard (simple b); return ⟨a,fun x => .overlap x b⟩
  | .jsonAccess op a b => guard (simple b); return ⟨a,fun x => .jsonAccess op x b⟩
  | .jsonExistence op a b => guard (simple b); return ⟨a,fun x => .jsonExistence op x b⟩
  | .pattern a b i => guard (simple b); return ⟨a,fun x => .pattern x b i⟩
  | .call ["left"] (a::xs) =>
    guard (xs.all simple)
    return ⟨a,fun x => .call ["left"] (x::xs)⟩
  | .namedCall ["make_interval"] [.named n a kind] =>
    return ⟨a,fun x => .namedCall ["make_interval"] [.named n x kind]⟩
  | _ => return ⟨e,id⟩

private def select (e : E) (alias : Option Name) : Q :=
  {body := .select {items := [.expression e alias]}}

private def lifted (s : Site) (alias : Option Name) : Q :=
  select (s.plug (.parameter (.numbered 1))) (some (alias.getD (outputLabel (s.plug s.term)).2))

private def outsideStock (cmd : ProcedureCall) : Bool :=
  (cmd.schema.isNone || cmd.schema == some "public") &&
    (InitialCatalog.QueryLookup.callFailure (cmd.schema.toList ++ [cmd.name]) cmd.arguments
      (!cmd.namedArguments.isEmpty) matches some (.noRoutine _))

private def missingSchema (inv : CallContract.CreationContext) (cmd : ProcedureCall) : Bool :=
  cmd.schema.any fun n => InitialCatalog.unknownSchema n && !inv.namespaces.contains n

structure Inputs (cmd : ProcedureCall) (types : List SelectContract.ExprType) : Prop where
  expressions : ExprListValidCore (QueryValid .basicV37 [] []) [] [] .empty cmd.arguments types []
  collations : ∃ ds, ExprCollationListValidCore (QueryValid .basicV37 [] []) .basicV37 [] []
    .empty cmd.arguments types ds

abbrev Decision := SuppliedBoundary.Decision

private def rank (snap : Snapshot) (cmd : ProcedureCall) (types : List SelectContract.ExprType) :=
  CallContract.rankScalar snap.routines cmd (scalarInputs cmd.arguments types)

inductive Miss : CallContract.Ranking → String → Prop where
  | absent : Miss .absent "42883"
  | ambiguous : Miss .ambiguous "42725"
  | literal (input : code = "22P02" ∨ code = "22003" ∨ code = "22001") :
      Miss (.badInput code) code

inductive Lookup (snap : Snapshot) (focus : Site) (alias : Option Name)
    (cmd : ProcedureCall) (types : List SelectContract.ExprType) : Decision → Prop where
  | absentSchema (inventory : snap.namespaces = some ns) (absent : missingSchema ns cmd = true) :
      Lookup snap focus alias cmd types (.reject "3F000")
  | missing (ordinary : outsideStock cmd = true) (empty : CallContract.visibleNamed snap.routines cmd = []) :
      Lookup snap focus alias cmd types (.reject "42883")
  | failure (ordinary : outsideStock cmd = true) (miss : Miss (rank snap cmd types) state) :
      Lookup snap focus alias cmd types (.reject state)
  | selected (ordinary : outsideStock cmd = true)
      (bound : rank snap cmd types = .selected routine)
      (returns : routine.result = .scalar t)
      (output : SelectContract.SelectValid .basicV37 [] [⟨1,t,true⟩] (lifted focus alias) cols) :
      Lookup snap focus alias cmd types (.project cols)
  | procedure (ordinary : outsideStock cmd = true)
      (plain : (CallContract.visibleNamed snap.routines cmd).all
        (fun r => r.arguments.all (·.mode == .input) && r.defaults.isEmpty) = true)
      (bound : CallContract.Resolved snap.routines cmd (scalarInputs cmd.arguments types) routine)
      (kind : routine.result = .procedure) :
      Lookup snap focus alias cmd types (.reject "42809")

private theorem Miss.noSchema {r state} (h : Miss r state) : state ≠ "3F000" := by
  cases h with
  | literal input => rcases input with rfl | rfl | rfl <;> decide
  | _ => decide

theorem Lookup.requiresNamespace {snap focus alias cmd types}
    (proof : Lookup snap focus alias cmd types (.reject "3F000")) :
    ∃ ns, snap.namespaces = some ns ∧ missingSchema ns cmd = true := by
  generalize eq : SuppliedBoundary.Decision.reject "3F000" = d at proof
  cases proof with
  | absentSchema inv absent => exact ⟨_,inv,absent⟩
  | failure _ miss => exact False.elim (miss.noSchema (SuppliedBoundary.Decision.reject.inj eq.symm))
  | missing | procedure => injection eq with bad; exact False.elim (absurd bad (by decide))
  | selected => contradiction

theorem Lookup.uniqueOverload {snap cmd types a b}
    (one : rank snap cmd types = .selected a) (two : rank snap cmd types = .selected b) :
    a = b := CallContract.Ranking.selected.inj (one.symm.trans two)

private def lookup? (snap : Snapshot) (focus : Site) (alias : Option Name)
    (cmd : ProcedureCall) (types : List SelectContract.ExprType) :
    Option {out // Lookup snap focus alias cmd types out} := do
  match inv : snap.namespaces with
  | some ns => if absent : missingSchema ns cmd = true then return ⟨_,.absentSchema inv absent⟩
  | none => pure ()
  if stock : outsideStock cmd = true then
    if empty : CallContract.visibleNamed snap.routines cmd = [] then return ⟨_,.missing stock empty⟩
    match ranked : rank snap cmd types with
    | .selected r =>
      match h : r.result with
      | .scalar t =>
        let .ok checked := SelectContract.checkQuery .basicV37 [] [⟨1,t,true⟩] (lifted focus alias) | none
        return ⟨_,.selected stock ranked h checked.valid⟩
      | _ => none
    | .absent => return ⟨_,.failure stock (ranked.symm ▸ Miss.absent)⟩
    | .ambiguous => return ⟨_,.failure stock (ranked.symm ▸ Miss.ambiguous)⟩
    | .badInput code =>
      if input : code = "22P02" ∨ code = "22003" ∨ code = "22001" then
        return ⟨_,.failure stock (ranked.symm ▸ Miss.literal input)⟩
      none
    | .outside =>
      if plain : (CallContract.visibleNamed snap.routines cmd).all
          (fun r => r.arguments.all (·.mode == .input) && r.defaults.isEmpty) = true then
        let .ok chosen := CallContract.resolve snap.routines cmd (scalarInputs cmd.arguments types) | none
        match h : chosen.val.result with
        | .procedure => return ⟨_,.procedure stock plain chosen.property h⟩
        | _ => none
  none

structure Certificate (schema : String) (q : Q) where
  snapshot : Snapshot
  supplied : decode schema = some snapshot
  relations : Advanced.decodeCatalogJson schema = .ok []
  alias : Option Name
  focused : Site
  shape : q = select (focused.plug focused.term) alias
  first : site (focused.plug focused.term) = some focused
  command : ProcedureCall
  syntaxTree : application focused.term = some command
  types : List SelectContract.ExprType
  arguments : Inputs command types
  decision : Decision
  proof : Lookup snapshot focused alias command types decision

def check? (schema : String) (q : Q) : Option (Certificate schema q) := do
  let ⟨.select ⟨[.expression e alias],none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
  guard (alias.all TableNamespace.idOK)
  let .ok _ := RenderContract.inspectQuery q | none
  match supplied : decode schema, cat : Advanced.decodeCatalogJson schema, first : site e with
  | some snap,.ok [],some focus =>
    -- A visible function on the outside of a nested application could
    -- beat a stock overload at its exact argument types.
    match e with
    | .call ["left"] _ | .namedCall ["make_interval"] _ =>
      guard (!CallContract.hasVisibleFunctionName snap.routines [(outputLabel e).2])
    | _ => pure ()
    match shape : application focus.term with
    | some cmd =>
      guard (cmd.arguments.all simple)
      let child := checkExpressionSubquery 1024 .basicV37 [] []
      let typed ← (checkExprListCore _ [] child 1024 [] .empty cmd.arguments).toOption
      let effects ← (checkCollationListCore _ [] child 1024 .basicV37 [] .empty cmd.arguments).toOption
      if same : effects.types = typed.types then
        if bound : typed.uses = [] then
          let result ← lookup? snap focus alias cmd typed.types
          if restored : focus.plug focus.term = e then
            if original : q = select e alias then
              return ⟨snap,supplied,cat,alias,focus,by rw [restored,original],
                by rw [restored]; exact first,cmd,shape,typed.types,
                ⟨bound ▸ typed.valid,⟨_,same ▸ effects.valid⟩⟩,result.val,result.property⟩
      none
    | none => none
  | _,_,_ => none

def conditions (snap : Snapshot) : List String :=
  ["The supplied routineRegistry contains all callable public signatures. The stock pg_catalog precedes public. No additional types, operators or casts participate in lookup."] ++
    if snap.namespaces.isSome then ["routineCreation.namespaces lists all user schemas."] else []

def message : String → String
  | "3F000" => "The supplied schema inventory excludes the named namespace"
  | "42809" => "The selected declaration is a procedure and requires CALL"
  | "42P13" => "The selected function result cannot be assigned to the declared SQL return type"
  | "42725" => "No unique best overload remains"
  | "42883" => "No visible routine matches the supplied arguments"
  | _ => "Input conversion to the selected parameter type failed"

/-- A single source-free query, including the SQL-standard RETURN spellings.
The empty argument list keeps routine parameters out of the expression
scope. The new routine cannot shadow its own callee. -/
private def bodyQuery : RoutineBody → Option Q
  | .quoted [.query q] | .atomic [.query q] none => some q
  | .directReturn e | .atomic [] (some e) => some (select e none)
  | _ => none

private def header (r : Routine) : Bool :=
  RoutineContract.headerSupported r && r.arguments.isEmpty && r.properties.isEmpty &&
  r.schema.all (· == "public") && !r.replace &&
  match r.result with
  | .scalar t => (RoutineContract.routineType t).isSome
  | _ => false

private def bodyError (r : Routine) : Decision → Option String
  | .reject state => some state
  | .project cols => if RoutineContract.bodyOutputFits r (some cols) then none else some "42P13"

structure BodyCertificate (schema : String) (r : Routine) where
  declaration : header r = true
  query : Q
  statement : bodyQuery r.body = some query
  analysis : Certificate schema query
  separate : analysis.command.name ≠ r.name
  fresh : CallContract.hasVisibleFunctionName analysis.snapshot.routines [r.name] = false

def body? (schema : String) (r : Routine) : Option (BodyCertificate schema r) := do
  if supported : header r = true then
    match stmt : bodyQuery r.body with
    | none => none
    | some q =>
      let proof ← check? schema q
      if separate : proof.command.name ≠ r.name then
        if fresh : CallContract.hasVisibleFunctionName proof.snapshot.routines [r.name] = false then
          return ⟨supported,q,stmt,proof,separate,fresh⟩
      none
  none

def BodyCertificate.error (proof : BodyCertificate schema r) : Option String :=
  bodyError r proof.analysis.decision

theorem BodyCertificate.returns {schema r} (proof : BodyCertificate schema r)
    (passed : proof.error = none) :
    ∃ cols, proof.analysis.decision = .project cols ∧ RoutineContract.bodyOutputFits r (some cols) = true := by
  unfold error at passed
  cases h : proof.analysis.decision with
  | reject code => simp [h,bodyError] at passed
  | project cols => exact ⟨cols,rfl,by simpa [h,bodyError] using passed⟩

end SQLean.SuppliedCall
