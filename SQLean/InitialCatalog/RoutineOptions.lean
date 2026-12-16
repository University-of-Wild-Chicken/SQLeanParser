import SQLean.InitialCatalog.Creation

/-!
First failures in declaration options and inline dispatch against the
stock PostgreSQL 16.15 catalog. Unlike a successful registration, these
judgments require no invocation, routine body execution or row effects.
-/
namespace SQLean.InitialCatalog.RoutineOptions
open Advanced

inductive Issue where
  | noLanguage | absentLanguage | badParallel | support | estimate
  | noInlineHandler | missingBlock | missingFinal

def Issue.code : Issue → String
  | .noLanguage | .missingFinal => "42P13"
  | .absentLanguage => "42704"
  | .support => "42883"
  | .estimate => "22023"
  | .noInlineHandler => "0A000"
  | .badParallel | .missingBlock => "42601"

def Issue.detail : Issue → String
  | .noLanguage => "A function without an SQL-standard body needs an explicit language"
  | .absentLanguage => "The language is absent from the stock language catalog"
  | .badParallel => "PARALLEL requires SAFE, RESTRICTED or UNSAFE"
  | .support => "No visible support function takes an internal argument under this name"
  | .estimate => "COST and ROWS estimates must be positive"
  | .noInlineHandler => "The installed language has no handler for an anonymous block"
  | .missingBlock => "The inline source lacks a PL/pgSQL block"
  | .missingFinal => "An empty SQL-standard body cannot supply the declared table result"

def Issue.stage : Issue → String
  | .noInlineHandler | .missingBlock => "inline-handler"
  | .absentLanguage => "language-lookup"
  | .noLanguage => "language-selection"
  | .missingFinal => "sql-body"
  | _ => "routine-options"

private def absent (name : Name) : Bool :=
  ConversionContract.nameOk name && !["c","internal","sql","plpgsql"].contains name

private def absentRoutine (name : Name) : Bool :=
  ConversionContract.nameOk name && !routineNames.contains name && !name.startsWith "_pg_"

/-- Only options that can be checked before looking up the language.
compute_function_attributes processes estimates before SUPPORT and PARALLEL.
Do not assume that an unrecognized option or a failed numeric conversion
can be skipped on the way to a missing-language error. -/
private def passive : RoutineClause → Bool
  | .window | .property (.security _) | .property (.strict _)
  | .property (.leakproof _) | .property (.config (.configuration (.special .implicit (.names none)))) => true
  | .property (.volatility n) => ["immutable","stable","volatile"].contains n
  | .property (.cost literal) | .property (.rows literal) =>
    (LanguageRoutineContract.estimate literal).isOk
  | .property (.parallelSafety n) => ["safe","restricted","unsafe"].contains n
  | .language n => ConversionContract.nameOk n
  | _ => false

def basic (d : RoutineDeclaration) : Bool :=
  d.schema.all (· == "public") && ConversionContract.nameOk d.name &&
    d.arguments.isEmpty && d.result == .inferredOutput && d.parsedBody.isNone &&
    d.typeColumns.isEmpty && d.writtenTypes.isEmpty && d.defaults.isEmpty &&
    (LanguageRoutineContract.declarationOptions d).isOk

/-- Separately recognize first failures inside compute_function_attributes.
Require all other options to be inert, including any estimate of the
other kind. An unknown support function is checked before looking for
the language or the result type. -/
def optionFailure? (d : RoutineDeclaration) : Option Issue := do
  let [.property opt] := d.clauses.filter (fun c => !passive c) | none
  match opt with
  | .parallelSafety s =>
    guard (ConversionContract.nameOk s && !["safe","restricted","unsafe"].contains s)
    return .badParallel
  | .support ref =>
    guard (ref.schema.isNone && ref.database.isNone && absentRoutine ref.name)
    return .support
  | .cost literal | .rows literal =>
    guard (literal.length ≤ 32)
    let .error (.sql "22023") := LanguageRoutineContract.estimate literal | none
    return .estimate
  | _ => none

/-- ExecuteDoStmt uses PL/pgSQL by default. Resolve the language and its
inline handler before considering even an obviously malformed body. -/
def inlineFailure? (opts : List DoOption) : Option Issue := do
  let [body] := LanguageRoutineContract.doBodies opts | none
  let languages := LanguageRoutineContract.doLanguages opts
  guard (languages.length ≤ 1)
  let n := languages.head?.getD "plpgsql"
  if absent n then return .absentLanguage
  if ["c","internal","sql"].contains n then return .noInlineHandler
  guard (n == "plpgsql" && missingPLBlock body)
  return .missingBlock

/-- check_sql_fn_retval in executor/functions.c needs a final value
statement. The empty list has no such statement. Restrict this case to
ordinary non-void result columns with a fresh, unambiguous header. -/
def emptyTableBody (r : Routine) : Bool :=
  r.schema.all (· == "public") && absentRoutine r.name && r.arguments.isEmpty &&
    r.properties.isEmpty && r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty &&
    (r.body matches .atomic [] none) &&
    match r.result with
    | .table cols =>
      !cols.isEmpty && cols.length ≤ 100 &&
      (cols.map Prod.fst).eraseDups.length == cols.length &&
      cols.all (fun (n,t) => ConversionContract.nameOk n && t.modifiers.isEmpty &&
        (t.name matches .int | .text | .bool))
    | _ => false

inductive Refuted : Advanced.Statement → Issue → Prop where
  | option (header : basic d = true) (failure : optionFailure? d = some issue) :
      Refuted (.routineDeclaration d) issue
  | noLanguage (header : basic d = true) (opts : d.clauses.all passive = true)
      (missing : LanguageRoutineContract.effectiveLanguage d = none) :
      Refuted (.routineDeclaration d) .noLanguage
  | absentLanguage (header : basic d = true) (opts : d.clauses.all passive = true)
      (selected : LanguageRoutineContract.effectiveLanguage d = some n) (missing : absent n = true) :
      Refuted (.routineDeclaration d) .absentLanguage
  | anonymous (failure : inlineFailure? opts = some issue) : Refuted (.doOptions opts) issue
  | sqlResult (missing : emptyTableBody r = true) : Refuted (.routine r) .missingFinal

def refute? (stmt : Advanced.Statement) : Option {issue // Refuted stmt issue} := do
  match h : stmt with
  | .routineDeclaration d =>
    if header : basic d then
      if opts : d.clauses.all passive then
        match lang : LanguageRoutineContract.effectiveLanguage d with
        | none => return ⟨.noLanguage,h.symm ▸ Refuted.noLanguage header opts lang⟩
        | some n =>
          if missing : absent n then
            return ⟨.absentLanguage,h.symm ▸ Refuted.absentLanguage header opts lang missing⟩
          none
      else
        match failure : optionFailure? d with
        | some issue => return ⟨issue,h.symm ▸ Refuted.option header failure⟩
        | none => none
    else none
  | .doOptions opts =>
    match failure : inlineFailure? opts with
    | some issue => return ⟨issue,h.symm ▸ Refuted.anonymous failure⟩
    | none => none
  | .routine r =>
    if missing : emptyTableBody r then return ⟨.missingFinal,h.symm ▸ Refuted.sqlResult missing⟩
    none
  | _ => none

end SQLean.InitialCatalog.RoutineOptions
