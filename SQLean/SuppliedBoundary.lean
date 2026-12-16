import SQLean.BoundaryContract
import SQLean.CallContract.Json
import SQLean.CallContract.Resolve
import SQLean.CallContract.Spec
import SQLean.SchemaJson

/-! Source-free expression judgments under supplied metadata. No missing
function is inferred from a table list. A registered zero-argument call
requires a complete visible signature set as well as the stock inventory.
SQL arrays and JSONB use different subscript transformation rules. -/
namespace SQLean.SuppliedBoundary
open Advanced SelectContract
open Lean (Json toJson)

def profileName := "sqlean-pg16-supplied-expression-boundaries-v0.1"

inductive Decision where
  | project (columns : List OutputColumn)
  | reject (state : String)

def message : String → String
  | "54000" => "An array reference exceeds six dimensions"
  | "42804" => "Invalid container or bound type for this subscript handler"
  | "42883" => "No matching function in the supplied visible routine inventory"
  | "42703" => "No column is bound in this source-free expression"
  | "22003" => "Literal is out of range for the required type"
  | _ => "Invalid input syntax for the selected type"

private abbrev E := Advanced.Expr
private abbrev Q := Advanced.Query
private abbrev Reg := Option CallContract.Registry

private def atom : E → Bool
  | .literal _ | .null | .decimal _ => true
  | .unary .neg (.literal (.int _)) | .unary .neg (.decimal _) => true
  | .cast (.literal _) _ | .cast (.decimal _) _ | .cast .null _ => true
  | _ => false

private def closed : E → Bool
  | .array xs => xs.all atom
  | e => atom e

/-- In pg_cast these object identifiers have assignment-only casts
to int4. They therefore work for SQL arrays but not for JSONB. -/
private def oidAssignment : ScalarType → Bool
  | .catalogAtom a =>
    match a with
    | .oid | .regproc | .regprocedure | .regoper | .regoperator | .regclass
    | .regcollation | .regtype | .regconfig | .regdictionary | .regrole | .regnamespace => true
    | _ => false
  | _ => false

private def textKey (t : ScalarType) : Bool :=
  implicitCast t .text || (t matches .catalogAtom .pgNdistinct | .catalogAtom .pgDependencies |
    .catalogAtom .pgMcvList)

/-- Array indexes take assignment coercion to int4. A numeric expression
can be well-typed even when evaluating an integer conversion would fail.
JSONB accepts integer or text, with an unknown input taken as text. -/
def bound (doc : Bool) (e : E) (t : SelectContract.ExprType) : LiteralInput.Outcome :=
  if doc then
    match scalarInput e t with
    | .unknown _ => .accepted
    | .known ty =>
      if implicitCast ty.base .int32 != textKey ty.base then .accepted
      else .refused "42804"
  else if subscriptBoundSignature (scalarInput e t) then
    commonLiteralInputs .int32 [functionStringLiteral e]
  else if t.any (fun ty => oidAssignment ty.base) then .accepted
  else .refused "42804"

/-- A stock name guard alone cannot decide this lookup. Require both an
ordinary concrete registry in public and absence of a built-in interpretation.
The second case chooses the exact registered declaration, including its result. -/
inductive Endpoint (reg : Reg) (doc : Bool) : E → LiteralInput.Outcome → Prop where
  | typed (simple : atom e = true) (value : ExprValid [] .empty e t [])
      (collations : ExprCollationValid .basicV37 [] .empty e t c) : Endpoint reg doc e (bound doc e t)
  | input (declaration : DataTypeWellFormed target) (typed : concreteType target = some ty)
      (invalid : LiteralInput.classify ty raw = .refused code) :
      Endpoint reg doc (.cast (.literal (.text raw)) target) (.refused code)
  | column : Endpoint reg doc (.column none n none) (.refused "42703")
  | missing (supplied : reg = some registry)
      (stock : InitialCatalog.QueryLookup.callFailure [n] [] false = some (.noRoutine name))
      (path : registry.searchPath = ["public"]) (concrete : registry.concrete = true)
      (absent : CallContract.hasVisibleFunctionName registry [n] = false) :
      Endpoint reg doc (.call [n] []) (.refused "42883")
  | registered (supplied : reg = some registry)
      (stock : InitialCatalog.QueryLookup.callFailure [n] [] false = some (.noRoutine name))
      (path : registry.searchPath = ["public"]) (resolved : CallContract.FunctionBinding registry [n] [] [] r)
      (returns : r.result = .scalar target) (typed : RoutineContract.routineType target = some ty) :
      Endpoint reg doc (.call [n] []) (bound doc (.call [n] []) (some ⟨ty.unmodified,true⟩))

/-- No table-only metadata can certify the result or absence of a
zero-argument function. A preceding failure can still stop before it. -/
theorem Endpoint.requiresRegistry {reg doc n result}
    (proof : Endpoint reg doc (.call [n] []) result) : reg.isSome = true := by
  cases proof with
  | typed simple _ _ => simp [atom] at simple
  | missing supplied _ _ _ _ | registered supplied _ _ _ _ _ => simp [supplied]

private def endpoint? (reg : Reg) (doc : Bool) (e : E) : Option {x // Endpoint reg doc e x} := do
  match h : e with
  | .column none _ none => return ⟨_,h.symm ▸ Endpoint.column⟩
  | .call [n] [] =>
    match supplied : reg, stock : InitialCatalog.QueryLookup.callFailure [n] [] false with
    | some registry,some (.noRoutine _) =>
      if path : registry.searchPath = ["public"] then
        if visible : CallContract.hasVisibleFunctionName registry [n] = false then
          if concrete : registry.concrete = true then
            return ⟨_,h.symm ▸ Endpoint.missing supplied stock path concrete visible⟩
        let .ok chosen := CallContract.resolveFunction registry [n] [] [] | none
        match result : chosen.val.result with
        | .scalar target =>
          match type : RoutineContract.routineType target with
          | some _ => return ⟨_,h.symm ▸ Endpoint.registered supplied stock path chosen.property result type⟩
          | _ => none
        | _ => none
      none
    | _,_ => none
  | .cast (.literal (.text raw)) t =>
    if decl : DataTypeWellFormed t then
      match ty : concreteType t with
      | some target =>
        match failure : LiteralInput.classify target raw with
        | .refused _ => return ⟨_,h.symm ▸ Endpoint.input decl ty failure⟩
        | _ => pure ()
      | _ => pure ()
  | _ => pure ()
  if simple : atom e = true then
    let .ok a := checkCompleteExpr 1024 .basicV37 [] .empty e | none
    if free : a.uses = [] then
      return ⟨_,.typed simple (free ▸ a.valid) a.collationValid⟩
  none

inductive Part where
  | value (e : E)
  | slice

/-- Slice endpoints transform from lower to upper. The JSONB handler
refuses the slice itself before transforming either bound. -/
def parts (doc : Bool) (xs : List Advanced.Subscript) : List Part :=
  xs.flatMap fun
    | .index e => [.value e]
    | .slice a b => if doc then [.slice] else (a.toList ++ b.toList).map Part.value

inductive Trace (reg : Reg) (doc : Bool) : List Part → Option String → Prop where
  | done : Trace reg doc [] none
  | slice (document : doc = true) : Trace reg doc (.slice :: xs) (some "42804")
  | fail (issue : Endpoint reg doc e (.refused state)) : Trace reg doc (.value e :: xs) (some state)
  | next (first : Endpoint reg doc e .accepted) (rest : Trace reg doc xs state) :
      Trace reg doc (.value e :: xs) state

private def trace? (reg : Reg) (doc : Bool) : (xs : List Part) → Option {s // Trace reg doc xs s}
  | [] => some ⟨_,.done⟩
  | .slice :: _ => if h : doc = true then some ⟨_,.slice h⟩ else none
  | .value e :: xs => do
    match ← endpoint? reg doc e with
    | ⟨.refused _,issue⟩ => return ⟨_,.fail issue⟩
    | ⟨.accepted,valid⟩ => return ⟨_,.next valid (← trace? reg doc xs).property⟩
    | ⟨.outside,_⟩ => none

theorem Trace.pass {reg doc xs} (p : Trace reg doc xs none) {ys s} (q : Trace reg doc ys s) :
    Trace reg doc (xs ++ ys) s := by
  generalize done : (none : Option String) = result at p
  induction p with
  | done => exact q
  | fail | slice => contradiction
  | next good _ ih => exact .next good (ih done)

theorem Trace.stop {reg doc xs code} (p : Trace reg doc xs (some code)) (suffix : List Part) :
    Trace reg doc (xs ++ suffix) (some code) := by
  generalize bad : some code = result at p
  induction p with
  | done => contradiction
  | fail issue => cases bad; exact .fail issue
  | slice h => cases bad; exact .slice h
  | next good _ ih => exact .next good (ih bad)

theorem Trace.blocksUnbound {doc n tail result} :
    ¬ Trace none doc (.value (.call [n] []) :: tail) result := by
  intro proof
  cases proof with
  | fail issue | next issue _ => cases issue.requiresRegistry

private def afterBounds (doc : Bool) (base : E) (label : Option Name) : Option String → Decision
  | some code => .reject code
  | none => if doc then .project [⟨label.getD (outputLabel base).2,⟨.jsonb,true⟩,none⟩] else .reject "54000"

inductive Excess (reg : Reg) (label : Option Name) : E → Decision → Prop where
  | input {xs : List Advanced.Subscript} (declaration : DataTypeWellFormed t) (typed : concreteType t = some ty)
      (invalid : LiteralInput.classify ty raw = .refused code) (many : xs.length > 6) :
      Excess reg label (.subscript (.cast (.literal (.text raw)) t) xs) (.reject code)
  | array {xs : List Advanced.Subscript} (simple : closed base = true) (typed : ExprValid [] .empty base (some ⟨.array ty,n⟩) [])
      (collation : ExprCollationValid .basicV37 [] .empty base (some ⟨.array ty,n⟩) c)
      (many : xs.length > 6) (trace : Trace reg false (parts false xs) state) :
      Excess reg label (.subscript base xs) (afterBounds false base label state)
  | document {xs : List Advanced.Subscript} (simple : closed base = true) (typed : ExprValid [] .empty base (some ⟨.jsonb,n⟩) [])
      (collation : ExprCollationValid .basicV37 [] .empty base (some ⟨.jsonb,n⟩) c)
      (many : xs.length > 6) (trace : Trace reg true (parts true xs) state) :
      Excess reg label (.subscript base xs) (afterBounds true base label state)
  | integer {xs : List Advanced.Subscript} (fits : k ≤ 2147483647) (many : xs.length > 6) :
      Excess reg label (.subscript (.literal (.int k)) xs) (.reject "42804")

private def excess? (reg : Reg) (e : E) (label : Option Name) : Option {out // Excess reg label e out} := do
  match eq : e with
  | .subscript base xs =>
    if many : xs.length > 6 then
      match shape : base with
      | .cast (.literal (.text raw)) t =>
        if decl : DataTypeWellFormed t then
          match ty : concreteType t with
          | some target =>
            match failure : LiteralInput.classify target raw with
            | .refused _ =>
              return ⟨_,eq.symm ▸ shape.symm ▸ Excess.input decl ty failure many⟩
            | _ => pure ()
          | _ => pure ()
      | .literal (.int k) =>
        if fits : k ≤ 2147483647 then return ⟨_,eq.symm ▸ shape.symm ▸ Excess.integer fits many⟩
      | _ => pure ()
      if simple : closed base = true then
        let .ok b := checkCompleteExpr 1024 .basicV37 [] .empty base | none
        if free : b.uses = [] then
          match ty : b.type with
          | some ⟨.array _,_⟩ =>
            let trace ← trace? reg false (parts false xs)
            return ⟨_,eq.symm ▸ Excess.array simple (ty ▸ free ▸ b.valid) (ty ▸ b.collationValid) many trace.property⟩
          | some ⟨.jsonb,_⟩ =>
            let trace ← trace? reg true (parts true xs)
            return ⟨_,eq.symm ▸ Excess.document simple (ty ▸ free ▸ b.valid) (ty ▸ b.collationValid) many trace.property⟩
          | _ => none
    none
  | _ => none

/-- For point IN (...), a malformed first box is rejected during
transformation of the right list, before any equality lookup. This is
independent of what operators are installed in other schemas. -/
private def shortBox (raw : String) : Bool := Id.run do
  let s := raw.trimAscii.toString
  if !(s.startsWith "(" && s.endsWith ")") then return false
  let xs := ((s.drop 1).dropEnd 1).toString.splitOn ","
  return xs.length == 3 && xs.all (fun v => v.trimAscii.toString.toInt?.any (fun n => n.natAbs ≤ 2147483647))

inductive Incomplete : E → Prop where
  | box (lhs : BoundaryContract.Geometry e .point)
      (wf : DataTypeWellFormed t) (target : concreteType t = some (.catalogAtom .box))
      (short : shortBox raw = true) : Incomplete (.inList e (.cast (.literal (.text raw)) t :: rest))

private def incomplete? (e : E) : Option (PLift (Incomplete e)) := do
  match eq : e with
  | .inList (.cast (.literal (.text a)) t) (.cast (.literal (.text b)) u :: _) =>
    if ok : DataTypeWellFormed t ∧ DataTypeWellFormed u ∧ concreteType t = some (.catalogAtom .point) ∧
        concreteType u = some (.catalogAtom .box) ∧ pointLiteral a = true ∧ shortBox b = true then
      let left := BoundaryContract.Geometry.literal ok.1 ok.2.2.1 (.inl ⟨rfl,ok.2.2.2.2.1⟩)
      return ⟨eq.symm ▸ Incomplete.box left ok.2.1 ok.2.2.2.1 ok.2.2.2.2.2⟩
    none
  | _ => none

private def mixed : Q → Bool
  | ⟨.select ⟨[],none,some (.inList (.literal (.text _)) _),[],none,false,[]⟩,[],false,[],none,none,[],false⟩
  | ⟨.select ⟨[.expression (.inList (.literal (.text _)) _) _],none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ => true
  | _ => false

private def select (e : E) (label : Option Name) : Q :=
  {body := .select {items := [.expression e label]}}

inductive Valid (reg : Reg) : Q → Decision → Prop where
  | compare (shape : mixed q = true) (typed : BoundaryContract.Decision q (.projected cols)) :
      Valid reg q (.project cols)
  | conversion (shape : mixed q = true) (typed : BoundaryContract.Decision q (.rejected (.integerInput code))) :
      Valid reg q (.reject code)
  | incomplete {alias : Option Name} (label : alias.all TableNamespace.idOK = true) (failed : Incomplete e) :
      Valid reg (select e alias) (.reject "22P02")
  | path {alias : Option Name} (label : alias.all TableNamespace.idOK = true) (typed : Excess reg alias e result) :
      Valid reg (select e alias) result

private def derive? (reg : Reg) (q : Q) : Option {out // Valid reg q out} := do
  if shape : mixed q = true then
    match ← BoundaryContract.check q with
    | ⟨.projected _,typed⟩ => return ⟨_,.compare shape typed⟩
    | ⟨.rejected (.integerInput _),typed⟩ => return ⟨_,.conversion shape typed⟩
    | _ => none
  match eq : q with
  | ⟨.select ⟨[.expression e alias],none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    if label : alias.all TableNamespace.idOK = true then
      if let some issue := incomplete? e then
        return ⟨_,by rw [eq]; exact Valid.incomplete label issue.down⟩
      let typed ← excess? reg e alias
      return ⟨_,by rw [eq]; exact Valid.path label typed.property⟩
    none
  | _ => none

private def registry? (schema : String) : Option Reg := do
  let fields ← (Json.parse schema >>= Json.getObj?).toOption
  guard ((fields.get? "tables").isSome)
  guard (fields.toList.all (fun (k,_) => ["tables","routineRegistry"].contains k))
  let reg ← (CallContract.decodeRegistry schema).toOption
  guard (reg.all (fun r => r.wellFormed && r.concrete && r.searchPath == ["public"] &&
    r.definitions.all (fun d => d.schema == some "public")))
  return reg

structure Certificate (schema : String) (q : Q) where
  catalog : Catalog
  decoded : Advanced.decodeCatalogJson schema = .ok catalog
  standard : EnvironmentEvidence .basicV37 catalog []
  registry : Reg
  supplied : registry? schema = some registry
  decision : Decision
  proof : Valid registry q decision

def check? (schema : String) (q : Q) : Option (Certificate schema q) := do
  let .select core := q.body | none
  guard (core.source.isNone && (mixed q || (core.items matches
    [.expression (.subscript ..) _] | [.expression (.inList ..) _])))
  let .ok _ := RenderContract.inspectQuery q | none
  match decoded : Advanced.decodeCatalogJson schema, supplied : registry? schema with
  | .ok cat,some registry =>
    let .ok env := checkEnvironment .basicV37 cat [] | none
    let result ← derive? registry q
    return ⟨cat,decoded,env.down,registry,supplied,result.val,result.property⟩
  | _,_ => none

def conditions (reg : Reg) : List String :=
  ["Source-free expression with the stock PostgreSQL 16.15 type inputs, casts, comparison operators and subscript handlers. The table catalog supplies no implicit routine bindings."] ++
    if reg.isSome then ["The supplied routineRegistry lists all visible non-system routines on the public search path. The stock pg_catalog precedes public."] else []

end SQLean.SuppliedBoundary
