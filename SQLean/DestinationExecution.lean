import SQLean.DestinationRegistration

/-! CREATE TABLE AS EXECUTE can fail before the first storage lookup.
An explicit, complete registry distinguishes a missing name from an unknown
session. Neither the actor nor a default tablespace is fabricated. -/
namespace SQLean.DestinationExecution
open Advanced SelectContract DestinationPrerequisites DestinationLookup
open Lean (Json)
open PreparedMaterialization (arguments boundDefinition)
open PreparedContract (Registry named)

def remaining? (source : String) : Option String := do
  let fields ← (Json.parse source >>= Json.getObj?).toOption
  guard (fields.contains "preparedState" && fields.get? "tables" == some (.arr #[]))
  return (Json.obj (fields.erase "preparedState")).compress

/-- A SELECT without sources or clauses is unaffected by any completion
of the relation inventory. The empty state is used only for binding it. -/
theorem independent (values : List Advanced.Expr) (items : List Advanced.SelectItem)
    (s t : MaterializationContract.State) :
    boundDefinition s values (.query {body := .select {items}}) =
    boundDefinition t values (.query {body := .select {items}}) := by
  rfl

structure Bound (reg : Registry) (c : ExecuteInto) where
  entry : PreparedContract.Entry
  registered : named reg c.prepared = [entry]
  exec : PreparedContract.Certificate .basicV37 [] reg (.execute c.prepared c.args)
  values : List Advanced.Expr
  evaluated : arguments c entry = .ok values
  query : Advanced.Query
  bound : ∀ s, boundDefinition s values entry.definition.body = .ok query

/-- The EXPLAIN witness lifts to every physical placement when there
are no input stores. The creation privileges are immaterial. -/
theorem Bound.plan (r : Bound reg c) (catalog : MaterializationContract.catalog s = [])
    (vacant : MaterializationContract.occupied s addr = false) :
    Nonempty (PreparedMaterialization.Valid .basicV37 s site reg c addr true false none none) :=
  ⟨.planned vacant r.registered (catalog.symm ▸ r.exec) r.evaluated (r.bound s)⟩

/-- These failures exclude every full physical transition for the
vacant name, including plan-only and INSERT explanations. -/
inductive Obstruction (reg : Registry) (c : ExecuteInto) : String → Prop where
  | absent (missing : named reg c.prepared = []) : Obstruction reg c "26000"
  | value (resolved : named reg c.prepared = [e])
      (error : arguments c e = .error (.sql code)) : Obstruction reg c code

theorem Obstruction.excludes (blocked : Obstruction reg c code)
    (vacant : MaterializationContract.occupied s addr = false) :
    ¬ Nonempty (PreparedMaterialization.Valid p s x reg c addr explained run after placement) := by
  rintro ⟨step⟩
  cases blocked <;> cases step <;> simp_all

/-- A missing or extra consumed argument, or DEFAULT in the first
consumed slot, has a syntax error independently of type coercion. -/
def consumed (e : PreparedContract.Entry) (c : ExecuteInto) :=
  PreparedContract.effectiveOperands e.definition.types c.args

def syntaxError (e : PreparedContract.Entry) (c : ExecuteInto) : Bool :=
  decide ((consumed e c).length ≠ e.definition.types.length) ||
    decide ((consumed e c).head? = some .setToDefault)

private theorem length_eq (args : PreparedContract.ArgumentsValid p cat operands types) :
    operands.length = types.length := by
  induction args <;> simp_all

theorem syntax_excludes {c : ExecuteInto} (found : named reg c.prepared = [e])
    (bad : syntaxError e c = true) :
    ¬ Nonempty (PreparedContract.Certificate p cat reg (.execute c.prepared c.args)) := by
  rintro ⟨⟨_,_,_,step,_⟩⟩
  cases step with
  | execute resolved _ args =>
    have eq := List.cons.inj (found.symm.trans resolved)
    cases eq.1
    have enough := length_eq args
    have no := args.no_default
    unfold syntaxError consumed at bad
    simp only [enough,ne_eq,not_true_eq_false,decide_false,Bool.false_or] at bad
    exact no (List.mem_of_mem_head? (Option.mem_def.mpr (of_decide_eq_true bad)))

theorem syntax_blocks {c : ExecuteInto} (found : named reg c.prepared = [e])
    (bad : syntaxError e c = true) (vacant : MaterializationContract.occupied s addr = false) :
    ¬ Nonempty (PreparedMaterialization.Valid p s x reg c addr explained run after placement) := by
  rintro ⟨step⟩
  have denied := syntax_excludes (p := p) (cat := MaterializationContract.catalog s) found bad
  cases step
  · rename_i occupied _
    exact Bool.noConfusion (vacant.symm.trans occupied)
  all_goals exact denied ⟨by assumption⟩

inductive Answer where
  | lookup (v : Verdict)
  | missing
  | syntaxFailure
  | operand (diag : Diagnostic)
  | evaluation (code : String)

def Answer.code : Answer → Option String
  | .lookup v => v.error.map ("postgresql." ++ ·)
  | .missing => some "postgresql.26000"
  | .syntaxFailure => some "postgresql.42601"
  | .operand diag => some diag.code
  | .evaluation code => some ("postgresql." ++ code)

def Answer.label : Answer → String
  | .lookup v => v.label
  | .missing => "missing-prepared"
  | .syntaxFailure => "parameter-syntax"
  | .operand _ => "parameter-transform"
  | .evaluation _ => "parameter-evaluation"

inductive Step (ctx : Context) (dest : TableNamespace.ObjectName) (reg : Registry)
    (c : ExecuteInto) (mode : QueryMaterialization.Mode) : Answer → Type where
  | missing (bad : Obstruction reg c "26000") : Step ctx dest reg c mode .missing
  | syntaxFailure (registered : named reg c.prepared = [e]) (bad : syntaxError e c = true) :
      Step ctx dest reg c mode .syntaxFailure
  | transform (registered : named reg c.prepared = [e])
      (rejected : PreparedContract.check .basicV37 [] reg (.execute c.prepared c.args) = .error (.invalid diag))
      (sql : diag.code.startsWith "postgresql." = true) : Step ctx dest reg c mode (.operand diag)
  | evaluation (exec : PreparedContract.Certificate .basicV37 [] reg (.execute c.prepared c.args))
      (rejected : Obstruction reg c code) : Step ctx dest reg c mode (.evaluation code)
  | planned (ready : Bound reg c) (explain : mode = .plan) : Step ctx dest reg c mode (.lookup .planned)
  | rejected (ready : Bound reg c) (run : mode ≠ .plan)
      (bad : placementFailure? ctx dest.1 c.destination ready.entry.output.length = some why) :
      Step ctx dest reg c mode (.lookup why)

def step? (ctx : Context) (dest : TableNamespace.ObjectName) (reg : Registry)
    (c : ExecuteInto) (mode : QueryMaterialization.Mode) : Option (Σ v, Step ctx dest reg c mode v) := do
  match regEq : named reg c.prepared with
  | [] => return ⟨_,.missing (.absent regEq)⟩
  | [e] =>
    if bad : syntaxError e c then return ⟨_,.syntaxFailure regEq bad⟩
    match check : PreparedContract.check .basicV37 [] reg (.execute c.prepared c.args) with
    | .error (.invalid diag) =>
      if code : diag.code.startsWith "postgresql." then return ⟨_,.transform regEq check code⟩
      none
    | .ok cert =>
      match evaluated : arguments c e with
      | .error (.sql _) => return ⟨_,.evaluation cert (.value regEq evaluated)⟩
      | .ok args =>
        match body : e.definition.body with
        | .query q =>
          let .select core := q.body | none
          if eq : q = {body := .select {items := core.items}} then
            have shape := body.trans (congrArg PreparedBody.query eq)
            match bound : boundDefinition default args e.definition.body with
            | .ok query =>
              have same : ∀ s, boundDefinition s args e.definition.body = .ok query := by
                intro s
                rw [shape,independent args core.items s default,← shape,bound]
              let ready : Bound reg c := ⟨e,regEq,cert,args,evaluated,query,same⟩
              if plan : mode = .plan then return ⟨_,.planned ready plan⟩
              else
                let ⟨_,bad⟩ ← (placementFailure? ctx dest.1 c.destination e.output.length).attach
                return ⟨_,.rejected ready plan bad⟩
            | _ => none
          none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

inductive Derivation (text : String) (stmt : Advanced.Statement) (reg : Registry) : Answer → Type where
  | early (result : Checked text stmt) : Derivation text stmt reg (.lookup result.verdict)
  | free (inventory : context? text = some ctx) (identified : identify? stmt = some plan)
      (shape : plan.request = .execute c) (options : ExplainContract.OptionsValid (explainOptions stmt))
      (valid : TableNamespace.idOK c.prepared = true) (target : destination? ctx c.destination = some dest)
      (known : ctx.ns.namespaces.contains dest.1 = true) (vacant : ctx.ns.relations.contains dest = false)
      (answer : Step ctx dest reg c plan.mode v) : Derivation text stmt reg v

structure Certificate (source : String) (stmt : Advanced.Statement) (column : OutputColumn → Json) where
  names : String
  projection : remaining? source = some names
  reg : Registry
  registry : DestinationRegistration.registry? source column = some reg
  answer : Answer
  proof : Derivation names stmt reg answer

def check? (source : String) (stmt : Advanced.Statement) (column : OutputColumn → Json) :
    Option (Certificate source stmt column) := do
  let ⟨text,projection⟩ ← (remaining? source).attach
  let ⟨reg,registry⟩ ← (DestinationRegistration.registry? source column).attach
  if let some result := DestinationLookup.inspect? text stmt then return ⟨text,projection,reg,registry,_,.early result⟩
  let ⟨ctx,inventory⟩ ← (context? text).attach
  let ⟨plan,identified⟩ ← (identify? stmt).attach
  let .isTrue opts := (inferInstance : Decidable (ExplainContract.OptionsValid (explainOptions stmt))) | none
  match shape : plan.request with
  | .execute c =>
    let ⟨dest,target⟩ ← (destination? ctx c.destination).attach
    if h : TableNamespace.idOK c.prepared = true ∧ ctx.ns.namespaces.contains dest.1 = true ∧
        ctx.ns.relations.contains dest = false then
      let ⟨_,step⟩ ← step? ctx dest reg c plan.mode
      return ⟨text,projection,reg,registry,_,.free inventory identified shape opts h.1 target h.2.1 h.2.2 step⟩
    none
  | _ => none

def conditions := DestinationLookup.conditions ++ [
  "preparedState lists every session plan. Plans are standalone SELECT projections with validated parameter and output descriptors."]

def lookup? (source : String) (stmt : Advanced.Statement) (column : OutputColumn → Json) :
    Option (String × Option String × List String × String) := do
  if let some c := DestinationLookup.inspect? source stmt then
    return (c.verdict.label,c.verdict.error.map ("postgresql." ++ ·),DestinationLookup.conditions,
      "The supplied namespace rules out this destination")
  let c ← check? source stmt column
  return (c.answer.label,c.answer.code,conditions,
    "The supplied destination or prepared statement facts rule out this operation")

end SQLean.DestinationExecution
