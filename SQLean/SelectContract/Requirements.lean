import SQLean.SelectContract.RequiredCalls
import SQLean.NominalContract.RequiredTypes

/-! Required SELECT bindings when both the type and routine inventories
are supplied, and two catalog-independent recursive WITH obligations. -/
namespace SQLean.SelectContract.Requirements
open Advanced NominalContract

/-- Function notation with aggregate decorations, FILTER or OVER cannot
project a composite field. Bare ALL is deliberately excluded. -/
def decorated : Advanced.Expr → Option Name
  | .pgScalar (.quantifiedCall style [n] _ order) _ =>
    if style == .all && order.isEmpty then none else some n
  | .pgScalar (.orderedCall [n] _ (_::_)) _ => some n
  | .pgScalar (.withinGroup (_::_)) (.call [n] _ :: _) => some n
  | .pgScalar (.appliedWindow _) (.call [n] _ :: _) => some n
  | .filteredAggregate (.call [n] _) _ => some n
  | .filteredAggregate e _ => decorated e
  | _ => none

/-- Integer literals and explicit arrays cannot produce whole-row aliases.
The selected column of a VALUES operand must have this shape in every row.
Limit aliases to an exact, unambiguous column list. -/
def plainColumn (source : Option Advanced.From) (e : Advanced.Expr) : Bool :=
  match source,e with
  | some (.derived ⟨.values rows,[],false,[],none,none,[],false⟩ alias labels _),
    .column qualifier c none =>
    let pos := labels.idxOf c
    !rows.isEmpty && qualifier.all (· == alias) && labels.contains c &&
      labels.all nameOK && decide labels.Nodup &&
      (rows.all (fun row => row.length == labels.length &&
        (row[pos]?).any fun a => match a with | .literal (.int _) => true | _ => false) ||
       rows.all (fun row => row.length == labels.length &&
        (row[pos]?).any fun a => match a with | .array _ => true | _ => false))
  | _,_ => false

/-- A single bytea cast or ARRAY(subquery) cannot make function notation
a projection. The supplied search path places pg_catalog first. -/
def demanded (source : Option Advanced.From) (e : Advanced.Expr) : Option Name :=
  match e with
  | .call [n] [.arrayQuery _] => some n
  | .call [n] [.cast _ t] => if concreteType t == some .bytea then some n else none
  | .call [n] [a] => if plainColumn source a then some n else none
  | _ => decorated e

/-- Only unquoted ASCII identifiers are folded. Numeric OIDs, special
tokens, search-path qualifiers and argument type lists stay open. -/
def literalProcedure : Advanced.Expr → Option Name
  | .cast (.literal (.text raw)) ⟨.named ns t,[]⟩ => do
    guard (ns.all (· == "pg_catalog") && raw.toList.all (·.toNat < 128))
    let n ← if t == "regproc" then some raw
      else if t == "regprocedure" && raw.endsWith "()" then some (raw.dropEnd 2).toString
      else none
    let folded := n.toLower
    guard (simpleIdentifier folded)
    return folded
  | _ => none

def projectedProcedure : Advanced.Expr → Option Name
  | .call _ args => args.findSome? literalProcedure
  | .cast e t => literalProcedure (.cast e t) <|> literalProcedure e
  | _ => none

inductive Needs (n : Name) (q : Advanced.Query) : Prop where
  | target (shape : q.body = .select core)
      (item : Advanced.SelectItem.expression e alias ∈ core.items)
      (obligation : demanded core.source e = some n)
  | procedure (shape : q.body = .select core)
      (item : Advanced.SelectItem.expression e alias ∈ core.items)
      (input : projectedProcedure e = some n)
  | lateral (shape : q.body = .select core)
      (source : core.source = some (.join k l (.rangeFunction (.call [n] [a]) b cs lat ord) joinPred))
      (scope : plainColumn (some l) a = true)

structure Bound (types : RequiredTypes.Inventory) (snap : Snapshot)
    (routines names : List Name) (visible : ScopedInputs.Candidates) (relations : Snapshot)
    (q : Advanced.Query) : Prop where
  casts : RequiredTypes.Analyzed types snap [] (.query q)
  calls : RequiredCalls.Analyzed routines names visible relations (.query q)
  targets : ∀ n, Needs n q → n ∈ routines ∨ n ∈ names

theorem missing (absent : n ∉ routines ∧ n ∉ names) (required : Needs n q) :
    ¬ Bound types snap routines names visible relations q := by
  intro ok
  exact (ok.targets n required).elim absent.1 absent.2

/-- A projected column from these VALUES rows gets the first input's
explicit collation. All remaining rows are uncollated string literals. -/
def seed : Advanced.Query → Option Name
  | ⟨.select ⟨[.expression (.column none c none) _],
      some (.derived ⟨.values ([.collate (.literal (.text _)) [n]] :: rows),
        [],false,[],none,none,[],false⟩ _ [col] _),none,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ =>
    if c == col && rows.all (fun row => match row with
      | [.literal (.text _)] => true | _ => false) then some n else none
  | _ => none

def step (cte : Name) : Advanced.Query → Option Name
  | ⟨.select ⟨[.expression (.collate _ [n]) _],some (.table t _ _ none),_,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ => if t == cte then some n else none
  | _ => none

inductive Paired (q : Advanced.Query) (a b : Name) : Prop where
  | intro (recFlag : q.recursive = true) (binding : defn ∈ q.ctes)
      (union : defn.query = ⟨.set .union true l r,[],false,[],none,none,[],false⟩)
      (left : seed l = some a) (right : step defn.name r = some b)

/-- Recursive analysis fixes the seed descriptor before checking the
recursive arm. The common output collation must still have that identity.
A collation identity has a unique catalog name, even for equivalent locales. -/
def Consistent (q : Advanced.Query) : Prop :=
  ∀ a b, Paired q a b → ∃ nameOf : Nat → Name, ∃ oid, nameOf oid = a ∧ nameOf oid = b

theorem mismatch (pair : Paired q a b) (different : a ≠ b) : ¬ Consistent q := by
  intro ok
  obtain ⟨_,_,ha,hb⟩ := ok a b pair
  exact different (ha.symm.trans hb)

/-- A read in the first child of an ordinary nested WITH sees the outer
recursive name. Its containing statement must be a recursive UNION. -/
inductive SelfRead (name : Name) : MutationTree → Prop where
  | nested (edge : RequiredCalls.Reads name q) :
      SelfRead name (.common false ((d,.selectQuery q none)::ds) body)

def writes : MutationTree → Bool
  | .insert .. | .delete .. | .update .. | .merge .. => true
  | .common _ _ body => writes body
  | _ => false

def RecursiveForm : MutationTree → Prop
  | .common true ds _ => ∀ d child, (d,child) ∈ ds → SelfRead d.name child → writes child = false
  | _ => True

theorem recursiveWrite (mem : (d,child) ∈ ds) (read : SelfRead d.name child) (write : writes child = true) :
    ¬ RecursiveForm (.common true ds body) := by
  intro ok
  exact Bool.noConfusion (write.symm.trans (ok d child mem read))

end SQLean.SelectContract.Requirements
