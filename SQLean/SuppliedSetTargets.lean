import SQLean.WindowContract.Spec
import SQLean.SetReturningContract.Checker
import SQLean.SchemaJson
import SQLean.PLpgSQL.LocalValue
import SQLean.CorrelatedContract.Spec

/-! An ARRAY subquery consumes the output of its own set-returning
target. A scalar arithmetic operator, in contrast, consumes one
element of a set-returning call in the current target list. -/
namespace SQLean.SuppliedSetTargets
open Advanced SelectContract

def profileName := "sqlean-pg16-supplied-set-targets-v0.1"
def conditions := [
  "The supplied tables are ordinary visible relations and stock PostgreSQL 16.15 set functions, types, operators and collations resolve without competing overloads.",
  "The certificate covers analysis and the output descriptor. Row counts, arithmetic errors and other execution effects are external."]

abbrev S := SelectContract.Scope
abbrev Item := Advanced.SelectItem
abbrev Q := Advanced.Query
abbrev E := Advanced.Expr
abbrev Col := OutputColumn

private def numbers (c : Col) : Bool :=
  [.smallInt,.int32,.int64].contains c.type.base && c.collation.isNone

private def simpleCall : E → Bool
  | .call fn args =>
    (SetReturningContract.series fn && args.all (fun x =>
      x matches .column .. | .literal (.int _) | .cast (.literal (.int _)) _)) ||
    (SetReturningContract.builtin fn && args.length == 1 && args.all (fun x =>
      x matches .column .. | .cast (.array _) _))
  | _ => false

private def single (e : E) : Q := {body := .select {items := [.expression e none]}}

private def operand (c : Col) : S :=
  SelectContract.Scope.ofOutput "element" [{c with name := "value"}]

private def operation (op : BinOp) (n : Nat) (label : Option Name) : Item :=
  .expression (.binary op (.column (some "element") "value") (.literal (.int n))) label

structure Call (ts : Catalog) (s : S) (e : E) (label : Option Name) (c : Col) : Prop where
  shape : simpleCall e = true
  typed : SetReturningContract.Items .basicV37 ts [] [] s [.expression e label] [c] []
  element : numbers c = true

private def call? (ts : Catalog) (s : S) (e : E) (label : Option Name) :
    Option {c // Call ts s e label c} := do
  if shape : simpleCall e then
    let a ← (SetReturningContract.checkItems .basicV37 ts [] [] s 1024 [.expression e label]).toOption
    match h : a.output with
    | [c] =>
      if ok : a.uses = [] ∧ numbers c = true then
        return ⟨c,shape,by have proof := a.valid; rw [h,ok.1] at proof; exact proof,ok.2⟩
      none
    | _ => none
  none

inductive Target (ts : Catalog) (s : S) : Item → Col → Prop where
  | direct (proof : Call ts s e label c) : Target ts s (.expression e label) c
  | array (proof : Call ts (CorrelatedContract.overlay [.empty,s]) e none c)
      (name : label.all WindowContract.exactName = true) :
      Target ts s (.expression (.arrayQuery (single e)) label)
        ⟨label.getD "array",⟨c.type.base.asArray,false⟩,none⟩
  | applied (proof : Call ts s e none c)
      (arithmetic : [BinOp.add,.sub,.mul].contains op = true)
      (typed : ItemsValidCore NoSubqueries .basicV37 [] [] (operand c) [operation op n label] [out] []) :
      Target ts s (.expression (.binary op e (.literal (.int n))) label) out

private def target? (ts : Catalog) (s : S) (item : Item) : Option {c // Target ts s item c} := do
  match h : item with
  | .expression (.arrayQuery ⟨.select ⟨[.expression e none],none,none,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩) label =>
    if ok : label.all WindowContract.exactName then
      let c ← call? ts (CorrelatedContract.overlay [.empty,s]) e none
      return ⟨_,h.symm ▸ Target.array c.property ok⟩
    none
  | .expression (.binary op e (.literal (.int n))) label =>
    if valid : [BinOp.add,.sub,.mul].contains op then
      let c ← call? ts s e none
      let a ← (checkItemsCore NoSubqueries [] noSubqueryChecker 1024 .basicV37 [] (operand c.val)
        [operation op n label]).toOption
      match shape : a.output, closed : a.uses with
      | [out], [] =>
        return ⟨out,h.symm ▸ Target.applied c.property valid
          (by have proof := a.valid; rw [shape,closed] at proof; exact proof)⟩
      | _,_ => none
    none
  | .expression e label =>
    let c ← call? ts s e label
    return ⟨c.val,h.symm ▸ Target.direct c.property⟩
  | _ => none

inductive Targets (ts : Catalog) (s : S) : List Item → List Col → Prop where
  | nil : Targets ts s [] []
  | cons (first : Target ts s item c) (tail : Targets ts s rest cs) :
      Targets ts s (item :: rest) (c :: cs)

private def targets? (ts : Catalog) (s : S) :
    (items : List Item) → Option {cs // Targets ts s items cs}
  | [] => some ⟨[],.nil⟩
  | item :: rest => do
    let first ← target? ts s item
    let tail ← targets? ts s rest
    return ⟨_,.cons first.property tail.property⟩

private def extending : Item → Bool
  | .expression (.arrayQuery _) _ | .expression (.binary ..) _ => true
  | _ => false

inductive Valid (ts : Catalog) : Q → List Col → Prop where
  | select (source : SourceValid .basicV37 ts [] [] (some src) s [])
      (extra : items.any extending = true ∧ items.length ≤ 1664)
      (targets : Targets ts s items cols)
      (sort : OrdersValidCore NoSubqueries .basicV37 [] [] s items cols false orders [])
      (collations : OrdersCollationValidCore NoSubqueries .basicV37 [] [] s (knownColumns cols) orders) :
      Valid ts ⟨.select ⟨items,some src,none,[],none,false,[]⟩,[],false,orders,none,none,[],false⟩ cols

structure Certificate (schema : String) (q : Q) where
  tables : Catalog
  supplied : PLpgSQL.LocalValue.tablesOnly schema = true
  decoded : Advanced.decodeCatalogJson schema = .ok tables
  environment : EnvironmentEvidence .basicV37 tables []
  columns : List Col
  valid : Valid tables q columns

def check? (schema : String) (q : Q) : Option (Certificate schema q) := do
  match h : q with
  | ⟨.select ⟨items,some src,none,[],none,false,[]⟩,[],false,orders,none,none,[],false⟩ =>
    if extra : items.any extending = true ∧ items.length ≤ 1664 then
      if only : PLpgSQL.LocalValue.tablesOnly schema then
        let .ok _ := RenderContract.inspectQuery q | none
        match decoded : Advanced.decodeCatalogJson schema with
        | .ok ts =>
          guard (!ts.isEmpty)
          let env ← (checkEnvironment .basicV37 ts []).toOption
          let input ← (checkSource 1024 .basicV37 ts [] [] (some src)).toOption
          let out ← targets? ts input.scope items
          let sort ← (checkOrdersCore NoSubqueries [] noSubqueryChecker 1024 .basicV37 [] input.scope
            items out.val false orders).toOption
          let orderCols ← (checkOrdersCollationCore NoSubqueries [] noSubqueryChecker 1024 .basicV37 []
            input.scope (knownColumns out.val) orders).toOption
          if closed : input.uses = [] ∧ sort.val = [] then
            return ⟨ts,only,decoded,env.down,out.val,h.symm ▸ Valid.select (closed.1 ▸ input.valid)
              extra out.property (closed.2 ▸ sort.property) orderCols.property⟩
          none
        | _ => none
    none
  | _ => none

end SQLean.SuppliedSetTargets
