import SQLean.AggregateContract.Checker
import SQLean.InitialCatalog.CheckedCalls

/-! Initial-catalog resolution for source-free SELECT expressions. Each
refutation requires evidence for the preceding argument transformations.
Strings supplied to server functions are ordinary data during analysis. -/
namespace SQLean.BoundaryContract
open Advanced SelectContract
open InitialCatalog

def profileName := "sqlean-pg16-expression-boundaries-v0.1"

inductive Issue where
  | noRoutine (name : Name)
  | dimensions
  | noEquality
  | integerInput (state : String)

def Issue.sqlstate : Issue → String
  | .noRoutine _ | .noEquality => "42883"
  | .dimensions => "54000"
  | .integerInput code => code

def Issue.detail : Issue → String
  | .noRoutine name => (QueryLookup.Error.noRoutine name).detail
  | .dimensions => "An array reference exceeds PostgreSQL's six-dimensional limit"
  | .noEquality => "No stock equality operator accepts these geometric operands"
  | .integerInput _ => "The unknown string cannot be converted to an integer IN operand"

inductive Result where
  | projected (output : List OutputColumn)
  | rejected (issue : Issue)

private def textLabel (alias : Option Name) := alias.all TableNamespace.idOK

private def converted : Advanced.Expr → Bool
  | .literal (.text _) | .literal (.int _) => true
  | .cast arg target => [some .int32, some .text].contains (concreteType target) && converted arg
  | _ => false

/-- No single common type exists for integer and text. PostgreSQL falls
back to separate comparisons, coercing a fresh copy of the unknown left
operand against each right operand. Require typed, non-null, independently
checked right operands, including an explicit cast on every text literal. -/
def mixed (values : List Advanced.Expr) (types : List SelectContract.ExprType) (states : List CollationDerivation) : Bool :=
  values.all (fun e => converted e && !(e matches .literal (.text _))) &&
    types.all (fun t => t.any (fun x => !x.nullable && [ScalarType.int32,.text].contains x.base)) &&
    types.any (fun t => t.any (·.base == .int32)) && types.any (fun t => t.any (·.base == .text)) &&
    states.all (fun c => c == .none || c == .implicit .databaseDefault)

inductive Comparison : Advanced.Expr → LiteralInput.Outcome → Prop where
  | separate (typed : ExprListValid [] .empty values types [])
      (collations : ExprCollationListValid .basicV37 [] .empty values types states)
      (split : mixed values types states = true) :
      Comparison (.inList (.literal (.text raw)) values) (LiteralInput.classify .int32 raw)

private def checkComparison (e : Advanced.Expr) : Option {out // Comparison e out} := do
  match eq : e with
  | .inList (.literal (.text _)) values =>
    let .ok typed := checkExprList 1024 [] .empty values | none
    let .ok cs := checkCollationList 1024 .basicV37 [] .empty values | none
    if clean : typed.uses = [] then
      if same : cs.types = typed.types then
        if split : mixed values typed.types cs.derivations = true then
          return ⟨_,eq.symm ▸ Comparison.separate (clean ▸ typed.valid) (same ▸ cs.valid) split⟩
    none
  | _ => none

/-- Check the container and every bound before applying the dimension
limit. PostgreSQL can report a binding or conversion error in the seventh
bound. JSONB has a separate handler with different dimensionality rules. -/
inductive ExcessDimensions : Advanced.Expr → Prop where
  | array (container : ExprValid [] .empty base (some ⟨.array elem,nullable⟩) [])
      (collation : ExprCollationValid .basicV37 [] .empty base (some ⟨.array elem,nullable⟩) c)
      (bounds : SubscriptsValid [] .empty indices [])
      (simple : indices.all (fun i => i.expressions.all (fun e => e matches .literal (.int _))) = true)
      (excess : 6 < indices.length) :
      ExcessDimensions (.subscript base indices)

private def dimensions (e : Advanced.Expr) : Option (PLift (ExcessDimensions e)) := do
  match eq : e with
  | .subscript base indices =>
    if excess : 6 < indices.length then
      if simple : indices.all (fun i => i.expressions.all (fun x => x matches .literal (.int _))) = true then
        let .ok a := checkCompleteExpr 1024 .basicV37 [] .empty base | none
        let .ok b := checkSubscripts 1024 [] .empty indices | none
        if empty : a.uses = [] then
          if clean : b.uses = [] then
            match ht : a.type with
            | some ⟨.array _,_⟩ =>
              return ⟨eq.symm ▸ ExcessDimensions.array (ht ▸ empty ▸ a.valid)
                (ht ▸ a.collationValid) (clean ▸ b.valid) simple excess⟩
            | _ => none
    none
  | _ => none

/-- A finite subgrammar of box_in accepts four decimal integers or a
pair of integer points, with an optional pair of outer parentheses. -/
private def boxBody (raw : String) : Bool := Id.run do
  let [a,b,c,d] := raw.splitOn "," | return false
  let signed := fun (t : String) => t.trimAscii.toString.toInt?.any (fun i => i.natAbs < 2147483648)
  if [a,b,c,d].all signed then return true
  let point := fun (x y : String) =>
    let s := (x ++ "," ++ y).trimAscii.toString
    s.startsWith "(" && s.endsWith ")" && pointLiteral s
  return point a b && point c d

def boxLiteral (s : String) : Bool :=
  let raw := s.trimAscii.toString
  boxBody raw || (raw.startsWith "(" && raw.endsWith ")" &&
    boxBody ((raw.drop 1).dropEnd 1).toString)

private def coordinate : Advanced.Expr → Bool
  | .literal (.int _) | .decimal _ | .unary .neg (.literal (.int _)) | .unary .neg (.decimal _) => true
  | _ => false

inductive Geometry : Advanced.Expr → CatalogAtom → Prop where
  | literal (declaration : DataTypeWellFormed target)
      (base : concreteType target = some (.catalogAtom kind))
      (input : (kind = .point ∧ pointLiteral raw = true) ∨ (kind = .box ∧ boxLiteral raw = true)) :
      Geometry (.cast (.literal (.text raw)) target) kind
  | point (callee : builtinName path = some "point")
      (arity : args.length = 2) (literals : args.all coordinate = true)
      (typed : ExprListValid [] .empty args types [])
      (numeric : types.all (fun t => t.any (fun x => implicitCast x.base .doublePrecision)) = true) :
      Geometry (.call path args) .point

private def geometry (e : Advanced.Expr) : Option {kind // Geometry e kind} := do
  match eq : e with
  | .cast (.literal (.text raw)) target =>
    if decl : DataTypeWellFormed target then
      match base : concreteType target with
      | some (.catalogAtom .point) =>
        if input : pointLiteral raw = true then
          return ⟨_,eq.symm ▸ Geometry.literal decl base (.inl ⟨rfl,input⟩)⟩
        none
      | some (.catalogAtom .box) =>
        if input : boxLiteral raw = true then
          return ⟨_,eq.symm ▸ Geometry.literal decl base (.inr ⟨rfl,input⟩)⟩
        none
      | _ => none
    none
  | .call path args =>
    if callee : builtinName path = some "point" then
      if width : args.length = 2 then
        if literals : args.all coordinate = true then
          let .ok typed := checkExprList 1024 [] .empty args | none
          if clean : typed.uses = [] then
            if numeric : typed.types.all (fun t => t.any (fun x => implicitCast x.base .doublePrecision)) = true then
              return ⟨_,eq.symm ▸ Geometry.point callee width literals (clean ▸ typed.valid) numeric⟩
    none
  | _ => none

inductive Geometries : List Advanced.Expr → Prop where
  | nil : Geometries []
  | cons (head : Geometry arg kind) (tail : Geometries rest) : Geometries (arg :: rest)

private def geometries : (args : List Advanced.Expr) → Option (PLift (Geometries args))
  | [] => some ⟨.nil⟩
  | a :: rest => do
    let h ← geometry a
    let t ← geometries rest
    return ⟨.cons h.property t.down⟩

/-- A scalar sublink returns the value of a single text aggregate,
optionally wrapped in repeat(text,int4). Resolve the aggregate against
its own FROM scope and keep the repeat count within the int4 range. -/
private def textAgg (e : Advanced.Expr) : Bool :=
  match e with
  | .call path [_,.literal (.text _)] => builtinName path == some "string_agg"
  | _ => false

def repeatInput : Advanced.Expr → Option Advanced.Expr
  | .call path [a,.literal (.int n)] =>
    if builtinName path == some "repeat" && n ≤ 2147483647 then some a else none
  | e => some e

inductive TextLink : Advanced.Query → Prop where
  | select (source : SourceValid .basicV37 [] [] [] src s [])
      (expression : repeatInput e = some arg)
      (shape : textAgg arg = true)
      (aggregate : AggregateContract.ValueValid .basicV37 [] [] s [] arg col [])
      (result : col.type.base = .text)
      (label : textLabel alias = true) :
      TextLink ⟨.select ⟨[.expression e alias],src,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩

private def textLink (q : Advanced.Query) : Option (PLift (TextLink q)) := do
  match eq : q with
  | ⟨.select ⟨[.expression e alias],src,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    if label : textLabel alias = true then
      let .ok source := checkSource 1024 .basicV37 [] [] [] src | none
      if clean : source.uses = [] then
        match expression : repeatInput e with
        | some arg =>
          if shape : textAgg arg = true then
            let .ok ⟨c,u,v⟩ := AggregateContract.checkValue .basicV37 [] [] source.scope [] 1024 arg | none
            if empty : u = [] then
              if result : c.type.base = .text then
                return ⟨eq.symm ▸ TextLink.select (clean ▸ source.valid) expression shape (empty ▸ v) result label⟩
          none
        | none => none
    none
  | _ => none

/-- Text-producing arguments that can precede a failed routine lookup.
The XML input is a text value, with no recursive SQL execution, and the
format string is never interpreted as a statement. -/
inductive Argument : Advanced.Expr → Prop where
  | ordinary (typed : ExprValid [] .empty e (some t) [])
      (state : ExprCollationValid .basicV37 [] .empty e (some t) c)
      (text : t.base = .text) : Argument e
  | format (callee : builtinName path = some "format")
      (child : TextLink q) :
      Argument (.call path [.literal (.text formatString),.scalarQuery q])
  | xml (callee : builtinName path = some "query_to_xml")
      (typed : ExprListValid [] .empty args types [])
      (state : ExprCollationListValid .basicV37 [] .empty args types cs)
      (resolved : CheckedCalls.resolve ⟨path,args,true,none⟩ types cs = some (.ok [out]))
      (result : out.type.base = .catalogAtom .xml)
      (declaration : DataTypeWellFormed target) (cast : concreteType target = some .text) :
      Argument (.cast (.call path args) target)

private def argument (e : Advanced.Expr) : Option (PLift (Argument e)) := do
  if let .ok a := checkCompleteExpr 1024 .basicV37 [] .empty e then
    if empty : a.uses = [] then
      match ht : a.type with
      | some t =>
        if text : t.base = .text then
          return ⟨.ordinary (ht ▸ empty ▸ a.valid) (ht ▸ a.collationValid) text⟩
      | none => pure ()
  match eq : e with
  | .call path [.literal (.text _),.scalarQuery q] =>
    if callee : builtinName path = some "format" then
      let child ← textLink q
      return ⟨eq.symm ▸ Argument.format callee child.down⟩
    none
  | .cast (.call path args) target =>
    if callee : builtinName path = some "query_to_xml" then
      let .ok typed := checkExprList 1024 [] .empty args | none
      let .ok cs := checkCollationList 1024 .basicV37 [] .empty args | none
      if empty : typed.uses = [] then
        if same : cs.types = typed.types then
          match resolved : CheckedCalls.resolve ⟨path,args,true,none⟩ typed.types cs.derivations with
          | some (.ok [out]) =>
            if xml : out.type.base = .catalogAtom .xml then
              if decl : DataTypeWellFormed target then
                if cast : concreteType target = some .text then
                  return ⟨eq.symm ▸ Argument.xml callee (empty ▸ typed.valid) (same ▸ cs.valid)
                    resolved xml decl cast⟩
            none
          | _ => none
    none
  | _ => none

inductive Arguments : List Advanced.Expr → Prop where
  | nil : Arguments []
  | cons (head : Argument e) (tail : Arguments es) : Arguments (e :: es)

private def arguments : (args : List Advanced.Expr) → Option (PLift (Arguments args))
  | [] => some ⟨.nil⟩
  | e :: es => do
    let head ← argument e
    let tail ← arguments es
    return ⟨.cons head.down tail.down⟩

inductive Failure : Advanced.Expr → Issue → Prop where
  | dimensions (overflow : ExcessDimensions e) : Failure e .dimensions
  | geometry (left : Geometry arg .point) (right : Geometries args) (nonempty : args ≠ []) :
      Failure (.inList arg args) .noEquality
  | call (typed : Arguments args) (nonempty : args ≠ [])
      (missing : QueryLookup.callFailure path args false = some (.noRoutine name)) :
      Failure (.call path args) (.noRoutine name)
  | literal (input : Comparison e (.refused code)) : Failure e (.integerInput code)

private def failure (e : Advanced.Expr) : Option {issue // Failure e issue} := do
  match eq : e with
  | .subscript .. =>
    let overflow ← dimensions e
    return ⟨_,.dimensions overflow.down⟩
  | .inList arg args =>
    if let some ⟨.refused _,input⟩ := checkComparison e then return ⟨_,.literal input⟩
    let left ← geometry arg
    if point : left.val = .point then
      if ne : args ≠ [] then
        let right ← geometries args
        return ⟨_,eq.symm ▸ Failure.geometry (point ▸ left.property) right.down ne⟩
    none
  | .call path args =>
    if ne : args ≠ [] then
      match missing : QueryLookup.callFailure path args false with
      | some (.noRoutine _) =>
        let typed ← arguments args
        return ⟨_,eq.symm ▸ Failure.call typed.down ne missing⟩
      | _ => none
    none
  | _ => none

private def query (items : List Advanced.SelectItem) (pred : Option Advanced.Expr) : Advanced.Query :=
  ⟨.select ⟨items,none,pred,[],none,false,[]⟩,[],false,[],none,none,[],false⟩

/-- A SELECT with a predicate and an empty target list has zero
output attributes. The projection form has one non-null Boolean. -/
inductive Decision : Advanced.Query → Result → Prop where
  | predicate (typed : Comparison expr .accepted) :
      Decision (query [] (some expr)) (.projected [])
  | select (typed : Comparison expr .accepted) (label : textLabel alias = true) :
      Decision (query [.expression expr alias] none)
        (.projected [⟨alias.getD "?column?",⟨.bool,false⟩,none⟩])
  | invalidPredicate (input : Comparison expr (.refused code)) :
      Decision (query [] (some expr)) (.rejected (.integerInput code))
  | invalid (failed : Failure expr issue) :
      Decision (query [.expression expr alias] none) (.rejected issue)

def check (q : Advanced.Query) : Option {out // Decision q out} := do
  match eq : q with
  | ⟨.select ⟨[],none,some e,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    let .ok _ := RenderContract.inspectQuery q | none
    match ← checkComparison e with
    | ⟨.accepted,v⟩ => return ⟨_,by rw [eq]; exact Decision.predicate v⟩
    | ⟨.refused _,v⟩ => return ⟨_,by rw [eq]; exact Decision.invalidPredicate v⟩
    | ⟨.outside,_⟩ => none
  | ⟨.select ⟨[.expression e alias],none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    guard (e matches .inList .. | .subscript .. | .call ..)
    let .ok _ := RenderContract.inspectQuery q | none
    if label : textLabel alias = true then
      if let some ⟨.accepted,v⟩ := checkComparison e then return ⟨_,by rw [eq]; exact Decision.select v label⟩
      let problem ← failure e
      return ⟨_,by rw [eq]; exact Decision.invalid problem.property⟩
    none
  | _ => none

end SQLean.BoundaryContract
