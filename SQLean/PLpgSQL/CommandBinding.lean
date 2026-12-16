import SQLean.InitialCatalog.CatalogAggregate
import SQLean.PLpgSQL.RuntimeSQL
import SQLean.RoutineContract.Checker
import Lean.Data.Json

/-! Bind the text of an initial EXECUTE at first use. The argument binding
is an explicit invocation condition. A local initialized from a text literal
has its initial value because no command precedes the use. Only the command
expression changes. The template, USING list, destination, continuation and
exception arms go through the ordinary routine checker together. -/
namespace SQLean.PLpgSQL.CommandBinding
open Advanced SelectContract

def template (text : String) : Option PLCommand := do
  guard (text.utf8ByteSize ≤ 4096 && !text.contains (Char.ofNat 0))
  if (PostgresGrammar.routineBodyError? text).isSome then return .runtime (.literal (.text text))
  let parsed ← (PostgresGrammar.parse text).toOption
  guard (PostgresGrammar.ReductionErrors.first parsed.lexical.pieces parsed.grammatical.tree).isNone
  if emptyDynamicText text then return .runtime (.literal (.text text))
  if let some parsed := Advanced.dynamicCommands? text then return parsed
  match ← (Advanced.parse text).toOption with
  | .query q => return .template (.query q)
  | .insert i => return .template (.insert i)
  | .update u => return .template (.update u)
  | .delete d => return .template (.delete d)
  | _ => none

private def first (b : PLProgram) : Option Advanced.Expr :=
  match b with
  | .executeSQL (.runtime e) .. | .forExecute _ _ (.runtime e) .. => some e
  | _ => none

private def bind (cmd : PLCommand) : PLProgram → Option PLProgram
  | .executeSQL (.runtime _) args dest next => some (.executeSQL cmd args dest next)
  | .forExecute l targets (.runtime _) args body next => some (.forExecute l targets cmd args body next)
  | _ => none

/-- The sole initialized local is read by the first instruction.
For format(text, integer) only one unadorned %s is allowed. Rendering
a nonnegative int4 in decimal is independent of locale and quoting. -/
private def localText (ds : List PLDeclaration) (e : Advanced.Expr) : Option String := do
  let (n, fmt) ← match e with
    | .column none n none => some (n, none)
    | .call path [.literal (.text fmt), .column none n none] => do
      guard (path == ["format"] || path == ["pg_catalog", "format"])
      let [before,after] := fmt.splitOn "%s" | none
      guard (!before.contains '%' && !after.contains '%')
      pure (n, some (before,after))
    | _ => none
  guard (RuntimeSQL.simpleIdentifier n && n != "found")
  guard (ds.all fun
    | .scalar d => (d.name == n || d.initializer.isNone) && d.name != "found"
    | _ => false)
  let [.scalar decl] := ds.filter (fun d => match d with
    | .scalar x => x.name == n
    | _ => false) | none
  match fmt, decl.type, decl.initializer with
  | none, ⟨.text,[]⟩, some (.literal (.text s)) => return s
  | some (before,after), ⟨.int,[]⟩, some (.literal (.int value)) =>
    guard (value ≤ 2147483647)
    return before ++ toString value ++ after
  | _,_,_ => none

def parameter (r : Routine) (e : Advanced.Expr) : Bool :=
  match r.arguments with
  | [⟨name,⟨.text,[]⟩,.input⟩] =>
    name.all (fun n => RuntimeSQL.simpleIdentifier n && n != "found") &&
      (e == .parameter (.numbered 1) || name.any (fun n => e == .column none n none))
  | _ => false

/-- Only a direct first instruction or an initial declaration block is
eligible. A surrounding PL scope may otherwise shadow the argument. -/
def specialize (r : Routine) (input : Option String) : Option Routine := do
  let .plpgsql raw := r.body | none
  guard (r.properties.isEmpty && r.defaults.isEmpty && r.typeColumns.isEmpty &&
    r.writtenTypes.isEmpty)
  let replace (b : PLProgram) (wrap : PLProgram → PLProgram) (ds : List PLDeclaration) := do
    let e ← first b
    let text ← match input with
      | some s => do guard (ds.isEmpty && parameter r e); pure s
      | none => do guard r.arguments.isEmpty; localText ds e
    let bound ← bind (← template text) b
    pure {r with body := .plpgsql (wrap bound)}
  match raw with
  | .declared ds b .done => replace b (fun t => .declared ds t .done) ds
  | .handled ds b hs .done => replace b (fun t => .handled ds t hs .done) ds
  | .block b .done => replace b (fun t => .block t .done) []
  | b => replace b id []

/-- Substitution into a protected, single-input discard site preserves
the rest of the program, including all exception handlers. -/
theorem specializeHandled {r : Routine} {e : Advanced.Expr} {tail : PLProgram} {hs : PLHandlers}
    {text : String} {cmd : PLCommand}
    (body : r.body = .plpgsql (.handled [] (.executeSQL (.runtime e) [] .discard tail) hs .done))
    (header : (r.properties.isEmpty && r.defaults.isEmpty && r.typeColumns.isEmpty &&
      r.writtenTypes.isEmpty) = true)
    (arg : parameter r e = true) (parsed : template text = some cmd) :
    specialize r (some text) =
      some {r with body := .plpgsql (.handled [] (.executeSQL cmd [] .discard tail) hs .done)} := by
  simp only [specialize, body, header, first, bind]
  simp [arg,parsed]
  rfl

private def ref (k : Name) := Advanced.Expr.column none k none
private def str (v : String) := Advanced.Expr.literal (.text v)

/-- A query row supplies the iteration record. Each record converts to
one JSONB value. Array concatenation preserves the accumulator type on
every iteration, including an empty scan. Both returns build JSONB with
non-null text keys. -/
def captureFrame (r : Routine) : Option Unit := do
  guard (!r.replace && r.properties.isEmpty && r.defaults.isEmpty &&
    r.typeColumns.isEmpty && r.writtenTypes.isEmpty && r.result == .scalar ⟨.jsonb,[]⟩)
  let [⟨some arg,⟨.text,[]⟩,.input⟩] := r.arguments | none
  let .plpgsql (.handled [.recordVar row,.scalar ⟨acc,⟨.jsonb,[]⟩,false,false,some init⟩]
      body handlers .done) := r.body | none
  let names := [arg,row,acc]
  guard (names.eraseDups.length == 3 && names.all (fun n =>
    RuntimeSQL.simpleIdentifier n && !["found","sqlstate","sqlerrm"].contains n))
  guard (init == str "[]" || init == .cast (str "[]") ⟨.jsonb,[]⟩)
  let result := fun code rows => PLProgram.returnValue
    (.call ["jsonb_build_object"] [str "sqlstate",code,str "rows",rows]) .done
  let push := PLProgram.assign acc (.concat (ref acc)
    (.call ["jsonb_build_array"] [.call ["to_jsonb"] [ref row]])) .done
  guard (body == .forExecute none [row] (.runtime (ref arg)) [] push (result (str "00000") (ref acc)) &&
    handlers == .last [.others] (result (ref "sqlstate") .null))
  return ()

def capture (r : Routine) (text : String) : Option Advanced.Query := do
  let _ ← captureFrame r
  let .template (.query q) ← template text | none
  return q

def serializable (output : List OutputColumn) : Bool :=
  !output.isEmpty && output.all fun c => [.bool,.text,.int32,.int64,.jsonb].contains c.type.base

/-- The command in a stock probe must leave the catalog unchanged.
A single positive int4 literal needs no lookup or execution permission.
An unguarded DROP of an absent event trigger raises 42704, caught by
OTHERS. The other block rolls back through an explicitly raised SQLSTATE. -/
def stockInput (text : String) : Option Unit := do
  let .template (.query cmd) ← template text | none
  let .select sel := cmd.body | none
  let [.expression (.literal (.int n)) alias] := sel.items | none
  guard (n ≤ 2147483647 && alias.all TableNamespace.idOK &&
    cmd == {body := .select {items := sel.items}})
  return ()

def stockFrame (r : Routine) : Option String := do
  guard (!r.replace && r.properties.isEmpty && r.defaults.isEmpty &&
    r.typeColumns.isEmpty && r.writtenTypes.isEmpty)
  let [⟨some arg,⟨.text,[]⟩,.input⟩] := r.arguments | none
  guard (RuntimeSQL.simpleIdentifier arg && !["found","sqlstate","sqlerrm"].contains arg)
  let .plpgsql (.handled ds (.executeSQL (.runtime (.column none src none)) [] .discard next)
      handlers .done) := r.body | none
  guard (src == arg)
  match next with
  | .executeSQL (.runtime (.literal (.text sql))) [] .discard after =>
    guard (r.result == .scalar ⟨.text,[]⟩ && ds.isEmpty &&
      after == .returnValue (str "00000") .done &&
      handlers == .last [.others] (.returnValue (ref "sqlstate") .done) &&
      !sql.contains (Char.ofNat 0))
    let raw ← (PostgresGrammar.parse sql).toOption
    guard (PostgresGrammar.ReductionErrors.first raw.lexical.pieces raw.grammatical.tree).isNone
    let .objectRemoval ⟨.named .eventTrigger [[event]],false,false⟩ ←
      (Advanced.parse sql).toOption | none
    guard (TableNamespace.idOK event)
    return "caught-42704"
  | .intoRows query false [dest] after =>
    let [.scalar ⟨acc,⟨.jsonb,[]⟩,false,false,none⟩] := ds | none
    guard (acc == dest && RuntimeSQL.simpleIdentifier acc &&
      ![arg,"found","sqlstate","sqlerrm"].contains acc &&
      r.result == .scalar ⟨.jsonb,[]⟩)
    let result := fun values => PLProgram.returnValue (.call ["jsonb_build_array"] values) .done
    guard (after == .raiseStructured .exception .optionsOnly [(.errcode,str "ZX001")] .done &&
      handlers == .more [.sqlstate "ZX001"] (result [str "00000",ref acc])
        (.last [.others] (result [ref "sqlstate"])))
    let cert ← InitialCatalog.CatalogAggregate.check? query [arg,acc,"found",r.name]
    guard (cert.output.type.base == .jsonb)
    return "catalog-jsonb"
  | _ => none

def stockProbe (r : Routine) (text : String) : Option String := do
  let _ ← stockInput text
  stockFrame r

structure Binding where
  input : Option String
  initial : Bool

def decode (schema : String) : Option Binding := do
  let doc ← (Lean.Json.parse schema).toOption
  let input ← match (doc.getObjVal? "plpgsqlCommandText").toOption with
    | some raw => some <$> raw.getStr?.toOption
    | none => pure none
  let initial ← match (doc.getObjVal? "plpgsqlInitialCatalog").toOption with
    | some raw => raw.getBool?.toOption
    | none => pure false
  if initial then
    let some text := input | none
    guard (doc == Lean.Json.mkObj [("tables",.arr #[]), ("plpgsqlCommandText",.str text),
      ("plpgsqlInitialCatalog",.bool true)])
  return ⟨input,initial⟩

inductive Valid (p : Profile) (catalog : Catalog) (ctx : Caller) (r : Routine) : Binding → Prop where
  | bound (atEntry : specialize r input = some concrete)
      (checked : RoutineContract.Certificate p catalog concrete ctx) :
      Valid p catalog ctx r ⟨input,initial⟩
  | rows (atEntry : capture r text = some q)
      (query : WithContract.BodyValid p catalog [] [] (.query q) output [])
      (columns : serializable output = true) : Valid p catalog ctx r ⟨some text,initial⟩
  | stock (empty : catalog = []) (typed : stockProbe r text = some kind) :
      Valid p catalog ctx r ⟨some text,true⟩

private def checkRows (p : Profile) (catalog : Catalog) (ctx : Caller) (r : Routine)
    (text : String) (initial : Bool) (fuel : Nat) :
    Option (PLift (Valid p catalog ctx r ⟨some text,initial⟩)) := do
  match h : capture r text with
  | none => none
  | some q =>
    let checked ← (WithContract.analyze fuel p catalog [] [] (.query q)).toOption
    if hu : checked.uses = [] then
      if hs : serializable checked.output = true then
        return ⟨.rows h (hu ▸ checked.valid) hs⟩
    none

structure Certificate (p : Profile) (catalog : Catalog) (ctx : Caller) (r : Routine)
    (schema : String) where
  binding : Binding
  supplied : decode schema = some binding
  valid : Valid p catalog ctx r binding

def check? (p : Profile) (catalog : Catalog) (ctx : Caller) (r : Routine)
    (schema : String) (fuel : Nat) : Option (Certificate p catalog ctx r schema) := do
  match supplied : decode schema with
  | none => none
  | some ⟨input,initial⟩ =>
    match inp : input with
    | none => pure ()
    | some text =>
      if init : initial = true then
        if empty : catalog = [] then
          match typed : stockProbe r text with
          | some _ => return ⟨_,supplied,inp.symm ▸ init.symm ▸ Valid.stock empty typed⟩
          | none => pure ()
      if let some proof := checkRows p catalog ctx r text initial fuel then
        return ⟨_,supplied,inp.symm ▸ proof.down⟩
    match h : specialize r input with
    | none => none
    | some concrete =>
      let checked ← (RoutineContract.check p catalog concrete fuel ctx).toOption
      return ⟨_,supplied,.bound h checked.down⟩

/-- No handler surrounds a sole RETURN QUERY. For a statement without
a FROM or USING clause the missing binding is local to this SQL statement.
In particular its $1 cannot refer to the function parameter. -/
private def failureCode (r : Routine) (reason : String) : Option String := do
  guard (r.result == .setOf ⟨.int,[]⟩)
  let .plpgsql (.executeSQL command [] .returnRows .done) := r.body | none
  if let .runtime (.literal (.text text)) := command then
    if let some code := PostgresGrammar.routineBodyError? text then
      guard (reason == "postgresql." ++ code)
      return code
    guard (emptyDynamicText text && reason == "postgresql.42601")
    return "42601"
  let .template (.query q) := command | none
  let .select s := q.body | none
  let [.expression value alias] := s.items | none
  guard (alias.all TableNamespace.idOK && q == {body := .select {items := s.items}})
  match reason, value with
  | "parameter_binding",.parameter (.numbered n) =>
    guard (0 < n && n ≤ 65535)
    return "42P02"
  | "column_binding",.column none n none =>
    guard (RuntimeSQL.simpleIdentifier n)
    return "42703"
  | "plpgsql_dynamic_result",.literal (.bool _)
  | "plpgsql_dynamic_result",.cast .null ⟨.text,[]⟩ => return "42804"
  | "plpgsql_dynamic_result",.cast (.literal (.int n)) ⟨.bigInt,[]⟩ =>
    guard (n ≤ 2147483647)
    return "42804"
  | _,_ => none

structure Refutation (p : Profile) (catalog : Catalog) (ctx : Caller) (r : Routine)
    (schema : String) (fuel : Nat) where
  text : String
  initial : Bool
  supplied : decode schema = some ⟨some text,initial⟩
  concrete : Routine
  atEntry : specialize r (some text) = some concrete
  reason : Diagnostic
  checked : RoutineContract.check p catalog concrete fuel ctx = .error (.invalid reason)
  sqlstate : String
  state : failureCode concrete reason.code = some sqlstate

def refute? (p : Profile) (catalog : Catalog) (ctx : Caller) (r : Routine)
    (schema : String) (fuel : Nat) : Option (Refutation p catalog ctx r schema fuel) := do
  match supplied : decode schema with
  | some ⟨some text,initial⟩ =>
    match e : specialize r (some text) with
    | some concrete =>
      match h : RoutineContract.check p catalog concrete fuel ctx with
      | .error (.invalid d) =>
        match f : failureCode concrete d.code with
        | some code => return ⟨text,initial,supplied,concrete,e,d,h,code,f⟩
        | none => none
      | _ => none
    | none => none
  | _ => none

end SQLean.PLpgSQL.CommandBinding
