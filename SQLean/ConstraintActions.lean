import SQLean.AdvancedSyntax

/-! Catalog-independent reductions of PostgreSQL 16's column definitions,
ConstraintAttributeSpec, processCASbits, key_match and hash_partbound_elem. -/
namespace SQLean.ConstraintActions
open Advanced

def conflicts (xs : List AssertionAttribute) : Bool :=
  (xs.contains (.deferrable false) && (xs.contains (.deferrable true) || xs.contains (.initiallyDeferred true))) ||
  (xs.contains (.initiallyDeferred false) && xs.contains (.initiallyDeferred true))

inductive ConstraintKind where | check | foreignKey | indexKey | alterForeignKey
  deriving BEq

def attributes (kind : ConstraintKind) (xs : List AssertionAttribute) : Option String := do
  if conflicts xs then return "42601"
  if kind == .check && (xs.contains (.deferrable true) || xs.contains (.initiallyDeferred true)) then return "0A000"
  if xs.contains .notValid && !(kind == .check || kind == .foreignKey) then return "0A000"
  if xs.contains .noInherit && kind != .check then return "0A000"
  none

def referenceActions (actions : List (Bool × ReferenceAction)) : Option String :=
  if actions.any (fun (delete,a) => !delete && (a matches .setNullColumns _ | .setDefaultColumns _)) then some "0A000" else none

def clause (r : TableRule) (tableLevel : Bool) : Option String := Id.run do
  if r.clause matches .generated _ false then return some "42601"
  if r.clause matches .references _ _ _ _ (some .partialMatch) then return some "0A000"
  if let .references _ _ _ actions _ := r.clause then
    if let some code := referenceActions actions then return some code
  if tableLevel then
    match r.clause with
    | .check _ => return attributes .check r.attributes
    | .references .. => return attributes .foreignKey r.attributes
    | .key .. | .exclude .. => return attributes .indexKey r.attributes
    | _ => return none
  -- Column CHECK accepts one immediately attached NO INHERIT. DEFERRABLE
  -- and INITIALLY are separate colConstraint nodes, not ConstraintAttributeSpec.
  let attrs := if (r.clause matches .check _) && r.attributes.head? == some .noInherit then r.attributes.tail else r.attributes
  if attrs.contains .notValid || attrs.contains .noInherit then return some "42601"
  return none

private def collateCount (rules : List TableRule) := (rules.filter (fun r => r.clause matches .collate _)).length

def columnRules (rules : List TableRule) : Option String :=
  rules.findSome? (clause · false) <|> if collateCount rules > 1 then some "42601" else none

def element : CreateTableElement → Option String
  | .column _ rules | .modifiedColumn _ _ _ rules | .overrideColumn _ _ rules => columnRules rules
  | .rule r => clause r true
  | _ => none

def foreignElement : ForeignTableElement → Option String
  | .table e => element e
  | .columnOptions _ rules _ => columnRules rules
  | _ => none

def hashBound (opts : List (Name × Nat)) : Except String (Nat × Nat) := do
  let mut m := none
  let mut r := none
  if opts.any (fun (_,v) => v > 2147483647) then throw "42601"
  for (name,value) in opts do
    match name with
    | "modulus" => if m.isSome then throw "42710" else m := some value
    | "remainder" => if r.isSome then throw "42710" else r := some value
    | _ => throw "42601"
  let some modulus := m | throw "42601"
  let some remainder := r | throw "42601"
  return (modulus,remainder)

def tableBound : TablePartitionBound → Option String
  | .hashOptions opts => match hashBound opts with | .error code => some code | .ok _ => none
  | .hash m r => if m > 2147483647 || r > 2147483647 then some "42601" else none
  | _ => none
def foreignBound : ForeignBound → Option String
  | .ordinary b => tableBound b
  | .hashOptions pairs => tableBound (.hashOptions pairs)
  | _ => none

def table (c : CreateTable) : Option String :=
  c.options.declarations.findSome? element <|>
    match c.options.origin with | .partition _ b => tableBound b | _ => none

private def domainClause (create : Bool) : WrittenDomainClause → Option String
  | .rule r => clause r (!create)
  | .key _ _ _ _ attrs _ _ _ =>
    if create then (if attrs.contains .notValid || attrs.contains .noInherit then some "42601" else none)
    else attributes .indexKey attrs

def domain (cmd : WrittenDomain) : Option String :=
  match cmd.edit with
  | .create _ cs => cs.findSome? (domainClause true) <|>
    if collateCount (cs.filterMap (fun | .rule r => some r | _ => none)) > 1 then some "42601" else none
  | .add c => domainClause false c
  | _ => none

private def relationStep : RelationAlterStep → Option String
  | .statistics (.numbered n) _ => if n == 0 || n > 32767 then some "22023" else none
  | .alterConstraint _ xs => attributes .alterForeignKey xs
  | .constraint (.foreignKey _ _ ref _ mode actions xs) =>
    if !ref.indirection.isEmpty then some "42601" else if mode == some .partialMatch then some "0A000" else referenceActions actions <|> attributes .foreignKey xs
  | .constraint (.key _ _ _ _ _ xs _ _) | .constraint (.exclusion _ _ _ _ _ xs) => attributes .indexKey xs
  | .constraint (.check r) => clause r true
  | .column _ col => foreignElement col
  | .inherit _ child | .detach child .. => if child.indirection.isEmpty then none else some "42601"
  | .attach child bound => if child.indirection.isEmpty then bound.bind foreignBound else some "42601"
  | _ => none

def relation (cmd : RelationAlteration) : Option String :=
  match cmd.target with
  | .relation _ _ target steps => if target.indirection.isEmpty then steps.findSome? relationStep else some "42601"
  | _ => none

end SQLean.ConstraintActions
