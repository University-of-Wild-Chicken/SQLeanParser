import SQLean.SelectContract.PgScalarSignatures
import SQLean.TableNamespace
import SQLean.InitialCatalog.Types
import SQLean.InitialCatalog.Routines
import SQLean.InitialCatalog.Relations
import SQLean.InitialCatalog.Settings

/-! Negative name resolution during PostgreSQL parse analysis. Restrict the
search to the first unresolved expression. Only operands whose transformation
is independent of the catalog may be passed over. These rules never infer
the success of an overload from its name. -/
namespace SQLean.InitialCatalog
open Advanced

def schemas := ["pg_catalog", "public", "information_schema", "pg_toast"]

def unknownSchema (s : Name) :=
  !schemas.contains s && s != "pg_temp" && !s.startsWith "pg_temp_" && !s.startsWith "pg_toast_temp_"

namespace QueryLookup

inductive Error where
  | noSchema (name : Name)
  | noType (name : Name)
  | noRoutine (name : Name)
  | noRelation (name : Name)
  | noRole (name : Name)
  | noOperator (symbol : String)
  | otherDatabase (name : Name)
  deriving Repr, BEq

def Error.code : Error → String
  | .noSchema _ => "3F000"
  | .noType _ => "42704"
  | .noRoutine _ => "42883"
  | .noRelation _ => "42P01"
  | .noRole _ => "42704"
  | .noOperator _ => "42883"
  | .otherDatabase _ => "0A000"

def Error.detail : Error → String
  | .noSchema n => s!"Schema '{n}' does not exist"
  | .noType n => s!"Type '{n}' does not exist"
  | .noRoutine n => s!"No visible routine or type matches '{n}'"
  | .noRelation n => s!"Relation '{n}' does not exist"
  | .noOperator op => s!"No visible operator matches '{op}'"
  | .noRole n => s!"Role '{n}' does not exist"
  | .otherDatabase n => s!"Cross-database reference to '{n}' is not supported"

private def simpleName (n : String) :=
  TableNamespace.idOK n && n.toList.head?.any (fun c => c.isAlpha || c == '_') &&
    n.toList.all (fun c => c.isAlphanum || c == '_')

/-- Unquoted identifiers only. Numeric regclass inputs name OIDs directly. -/
private def regclassFailure (raw : String) : Option Error := do
  let parts := raw.splitOn "."
  guard (parts.all simpleName)
  match parts.map String.toLower with
  | [n] | ["pg_catalog", n] => guard (!relationNames.contains n)
  | [s, _] => guard (s == "public" || unknownSchema s)
  | _ => none
  return .noRelation raw

/-- regproc accepts a bare function name. regprocedure also resolves
argument type names, so only the empty signature is admitted here.
Numeric OIDs, quoted names and special values require separate rules. -/
private def registryFailure (kind raw : String) : Option Error := do
  if kind == "regclass" then return ← regclassFailure raw
  if kind == "regrole" then
    guard (simpleName raw && !roleNames.contains raw.toLower)
    return .noRole raw
  let n ← match kind with
    | "regproc" => some raw
    | "regprocedure" => if raw.endsWith "()" then some (raw.dropEnd 2).toString else none
    | _ => none
  let parts := n.splitOn "."
  guard (parts.all simpleName)
  match parts.map String.toLower with
  | [name] | ["pg_catalog",name] => guard (!routineNames.contains name)
  | ["public",_] => pure ()
  | _ => none
  return .noRoutine raw

private def integer : Advanced.Expr → Bool
  | .literal (.int n) | .unary .neg (.literal (.int n)) | .unary .pos (.literal (.int n)) =>
    n ≤ 9223372036854775807
  | _ => false

private def number (e : Advanced.Expr) : Bool :=
  match e with
  | .decimal s | .unary .neg (.decimal s) | .unary .pos (.decimal s) =>
    s.utf8ByteSize < 256 && s.toList.all (fun c => c.isDigit || c == '.')
  | _ => integer e

private def literal (e : Advanced.Expr) : Bool :=
  number e || (e matches .null | .literal (.text _) | .literal (.bool _))

def bound (e : Advanced.Expr) : Bool :=
  match e with
  | .array xs =>
    !xs.isEmpty && (xs.all number || xs.all (fun a => a matches .null | .literal (.text _)) ||
      xs.all (fun a => a matches .null | .literal (.bool _)))
  | .row xs => xs.length ≤ 1600 && xs.all literal
  | .cast (.literal (.text raw)) t =>
    t.modifiers.isEmpty && (SelectContract.concreteType t).any (fun ty =>
      SelectContract.LiteralInput.classify ty raw == .accepted ||
        (ty == .catalogAtom .point && SelectContract.pointLiteral raw))
  | .cast .null t => t.modifiers.isEmpty && (SelectContract.concreteType t).isSome
  | .cast (.literal (.int n)) ⟨.real,[]⟩ | .cast (.literal (.int n)) ⟨.doublePrecision,[]⟩ =>
    n ≤ 2147483647
  | .cast (.literal (.int n)) ⟨.int,[]⟩ => n ≤ 2147483647
  | .cast (.literal (.int n)) ⟨.bigInt,[]⟩ => n ≤ 9223372036854775807
  | .call ["pi"] [] | .call ["pg_catalog","pi"] [] => true
  | _ => literal e

/-- These pg_catalog overloads have a mandatory first regclass argument.
The initial catalog gate checks the signatures including defaults and
variadic flags. Remaining arguments must admit the indicated coercions. -/
private def regclassTail (n : Name) (tail : List Advanced.Expr) : Bool :=
  match tail with
  | [] => ["currval", "nextval", "pg_relation_size", "pg_partition_root", "pg_partition_tree", "pg_partition_ancestors",
      "pg_relation_filenode", "pg_relation_filepath", "pg_indexes_size", "pg_table_size",
      "pg_total_relation_size", "gin_clean_pending_list", "brin_summarize_new_values"].contains n
  | [.literal (.text _)] => n == "pg_relation_size"
  | [i] => ["setval", "brin_summarize_range", "brin_desummarize_range"].contains n && integer i
  | [i,.literal (.bool _)] => n == "setval" && integer i
  | [.literal (.bool _),.literal (.bool _),.literal (.text _)] =>
    ["table_to_xml", "table_to_xmlschema", "table_to_xml_and_xmlschema"].contains n
  | _ => false

/-- Anonymous ROW fields have synthetic f1, f2, ... names. A positional
unqualified call can designate such a field without any routine or cast. -/
def rowField? (n : Name) (xs : List Advanced.Expr) : Option Nat :=
  (List.range xs.length).find? fun i => n == "f" ++ toString (i+1)

def callFailure (path : List Name) (args : List Advanced.Expr) (named : Bool) : Option Error := do
  if let ([n],[.row xs]) := (path,args) then
    guard (named || (rowField? n xs).isNone)
  guard (path.all TableNamespace.idOK && args.length ≤ 100)
  let (ns, name) ← match path with
    | [n] => some ("pg_catalog",n)
    | [s,n] => some (s,n)
    | _ => none
  if unknownSchema ns then return .noSchema ns
  guard (ns == "pg_catalog" || ns == "public")
  if ns == "pg_catalog" && routineNames.contains name then
    let .literal (.text raw) :: tail := args | none
    guard (!named && regclassTail name tail)
    regclassFailure raw
  else
    -- A call can be a type conversion, including pg_catalog array types.
    guard (ns != "pg_catalog" || !catalogNames.contains name)
    return .noRoutine (String.intercalate "." path)

private def namedValues (args : List Advanced.CallArgument) : Option (List Advanced.Expr) := do
  let mut values := []
  let mut names : List Name := []
  for arg in args do
    match arg with
    | .positional e =>
      guard names.isEmpty
      values := e :: values
    | .named n e _ =>
      guard (TableNamespace.idOK n && !names.contains n)
      names := n :: names
      values := e :: values
  return values.reverse

/-- PostgreSQL resolves a cast target before transforming its operand. It
transforms function arguments before the function itself. A skipped operand
must be known to transform without an earlier error. -/
def expression : Nat → Advanced.Expr → Option Error
  | 0, _ => none
  | fuel+1, e => do
    let visit := expression fuel
    let first := fun (xs : List Advanced.Expr) => (xs.find? fun x => !bound x).bind visit
    match e with
    | .cast arg t =>
      if let .named ns n := t.name.scalarBase then
        guard (TableNamespace.idOK n && ns.all TableNamespace.idOK)
        if let some s := ns then
          if unknownSchema s then return .noSchema s
        if !(← hasType? ns n) then return .noType n
        if let .literal (.text raw) := arg then
          if !t.name.isArray && t.modifiers.isEmpty && ns.all (· == "pg_catalog") then
            return ← registryFailure n raw
        guard t.modifiers.isEmpty
      else guard (decide (SelectContract.DataTypeWellFormed t))
      visit arg
    | .call path args =>
      if args.all bound then callFailure path args false else first args
    | .namedCall path written =>
      let args ← namedValues written
      if args.all bound then callFailure path args true else first args
    | .pgScalar (.operatorCall op unary) args =>
      if !args.all bound then return ← first args
      guard (op.symbol.utf8ByteSize ≤ 63)
      let symbol := if op.symbol == "!=" then "<>" else op.symbol
      guard (op.qualifiers == ["public"] ||
        ((op.qualifiers.isEmpty || op.qualifiers == ["pg_catalog"]) &&
        ((unary && symbol == "?" && args.length == 1) ||
          !SelectContract.stockOperatorNames.contains symbol)))
      return .noOperator symbol
    | .pgScalar (.quantifiedCall .variadic path names []) args =>
      if !args.all bound then return ← first args
      guard (names.all Option.isNone && args.getLast?.any (fun a => a matches .array _))
      callFailure path args true
    | .unary _ a | .isNull a _ | .fieldSelect a _ | .extract _ a | .collate a _ |
      .aggregate _ a _ | .subscript a _ => visit a
    | .binary .and a _ | .binary .or a _ => visit a
    | .binary _ a b | .concat a b | .pattern a b _ | .regex a b _ _ |
      .jsonAccess _ a b | .jsonExistence _ a b | .containment a b _ | .overlap a b |
      .distinctFrom a b _ | .nullIf a b | .quantifiedComparison _ _ a b => first [a,b]
    | .array xs | .row xs | .pgScalar _ xs | .substring _ xs | .coalesce xs |
      .greatest xs | .least xs => first xs
    | .caseExpr none ((condition,_) :: _) _ => visit condition
    | .caseExpr (some operand) _ _ => visit operand
    | .inList a _ | .between a .. | .inQuery a _ => visit a
    | _ => none

def relation (ns : Option Name) (n : Name) : Option Error := do
  guard (TableNamespace.idOK n && ns.all TableNamespace.idOK)
  -- parserOpenTable reports an absent range as 42P01 even if its
  -- explicitly written schema is absent too.
  guard (ns == some "public" || ns.any unknownSchema ||
    (ns.all (· == "pg_catalog") && !relationNames.contains n))
  return .noRelation (String.intercalate "." (ns.toList ++ [n]))

/- A derived query at the left edge has no preceding lateral bindings.
A single nonrecursive CTE cannot refer to its own binding. In a set
operation only the first input can supply this early refutation. -/
mutual
  private def fromItem : Nat → Advanced.From → Option Error
    | 0, _ => none
    | fuel + 1, src =>
      match src with
      | .table n _ _ ns => relation ns n
      | .rangeFunction call .. | .functionTable _ (call :: _) => expression fuel call
      | .join _ left _ _ => fromItem fuel left
      | .decorated _ (.database _) _ => none
      | .decorated base .. => fromItem fuel base
      | .derived q .. | .derivedAnonymous q .. => firstQuery fuel q
      | _ => none

  private def firstQuery : Nat → Advanced.Query → Option Error
    | 0, _ => none
    | fuel + 1, q => do
      guard q.locking.isEmpty
      if let [cte] := q.ctes then
        guard (!q.recursive)
        return ← firstQuery fuel cte.query
      guard q.ctes.isEmpty
      match q.body with
      | .values (row :: _) => (row.find? fun e => !bound e).bind (expression fuel)
      | .set _ _ left _ => firstQuery fuel left
      | .fetchWithTies ordered => firstQuery fuel ordered
      | .select s | .namedWindows s .. =>
        if let some src := s.source then return ← fromItem fuel src
        for item in s.items do
          let .expression e _ := item | none
          unless bound e do return ← expression fuel e
        s.whereClause.bind (expression fuel)
      | _ => none
end

def refute? (q : Advanced.Query) : Option Error := firstQuery 128 q

/-- PostgreSQL opens a RangeVar in the current database. A conflicting
catalog name fails before schema or relation lookup. Isolate the single
range source to avoid making any assumption about earlier query bindings.
A local name still needs the ordinary descriptor or relation checks. -/
private def resolveRange : Advanced.From → Option (Except Error Advanced.From)
  | .decorated (.table n a cols (some ns)) (.database db) [] => do
    guard (TableNamespace.idOK db && TableNamespace.idOK ns && TableNamespace.idOK n)
    if db != "postgres" then return .error (.otherDatabase db)
    if let some err := relation (some ns) n then return .error err
    guard (ns == "pg_catalog" || ns == "information_schema")
    return .ok (.table n a cols (some ns))
  | .decorated inner (.inheritance only) [] => do
    return (← resolveRange inner).map (fun x => .decorated x (.inheritance only) [])
  | .decorated inner (.alias a cols) [] => do
    return (← resolveRange inner).map (fun x => .decorated x (.alias a cols) [])
  | _ => none

def databaseRange (q : Advanced.Query) : Option (Except Error Advanced.Query) := do
  guard (q.ctes.isEmpty && q.locking.isEmpty && !q.recursive)
  let .select s := q.body | none
  return (← resolveRange (← s.source)).map fun src =>
    {q with body := .select {s with source := some src}}

def databaseRange? (q : Advanced.Query) : Option {result // databaseRange q = some result} :=
  match databaseRange q with
  | some result => some ⟨result,rfl⟩
  | none => none

end QueryLookup
end SQLean.InitialCatalog
