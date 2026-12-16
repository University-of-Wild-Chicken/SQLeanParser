import SQLean.PostgresGrammar.Lexer

/-! Selected catalog-independent actions on the actual PostgreSQL 16.15 LR
derivation. Rule numbers below are the generated Bison production numbers in
fixtures/postgresql_grammar/inventory.json. Children complete before parents. -/
namespace SQLean.PostgresGrammar.ReductionErrors

inductive Reason where
  | reservedRole | aggregateOrder | fetchOrder | fetchLock | xmlOption | jsonEncoding
  | overlapsArity (left : Bool)
  | duplicateSort | duplicateOffset | duplicateLimit | duplicateWith
  | identityOption | changeCatalog
  | commaLimit | uniquePredicate
  | operatorArgument | extensionFrom | policyMode | qualifiedName | programStream | copyToWhere
  deriving Repr, BEq, DecidableEq

def Reason.sqlstate : Reason → String
  | .jsonEncoding => "22023"
  | .reservedRole => "42939"
  | .extensionFrom | .uniquePredicate | .changeCatalog => "0A000"
  | _ => "42601"

def Reason.description : Reason → String
  | .jsonEncoding => "Unrecognized JSON encoding name"
  | .reservedRole => "This role specification is reserved in this context"
  | .aggregateOrder => "WITHIN GROUP cannot use an ordered, DISTINCT, or VARIADIC argument list"
  | .fetchOrder => "FETCH WITH TIES requires ORDER BY at this query level"
  | .fetchLock => "FETCH WITH TIES is incompatible with SKIP LOCKED"
  | .xmlOption => "The XMLTABLE column option is unrecognized, reserved or repeated"
  | .overlapsArity left => "OVERLAPS requires two fields in the " ++ (if left then "left" else "right") ++ " row"
  | .duplicateSort => "Multiple ORDER BY clauses on one SELECT"
  | .duplicateOffset => "Multiple OFFSET clauses on one SELECT"
  | .duplicateLimit => "Multiple LIMIT or FETCH options on one SELECT"
  | .duplicateWith => "Multiple WITH clauses on one SELECT"
  | .commaLimit => "LIMIT with a comma is unsupported. Use LIMIT and OFFSET."
  | .uniquePredicate => "The UNIQUE predicate is unsupported"
  | .operatorArgument => "A unary operator signature requires NONE for the missing operand"
  | .extensionFrom => "CREATE EXTENSION FROM is no longer supported"
  | .policyMode => "Policy mode must be permissive or restrictive"
  | .identityOption => "AS, OWNED BY and RESTART cannot follow SET in an identity alteration"
  | .changeCatalog => "The current database cannot be changed with SET CATALOG"
  | .qualifiedName => "This qualified name has a subscript, a wildcard, or too many components"
  | .programStream => "COPY PROGRAM requires a program string"
  | .copyToWhere => "COPY TO cannot have a WHERE clause"

structure Failure where
  production : Nat
  reason : Reason
  deriving Repr, BEq, DecidableEq

private def rule? : GrammarTree → Option Nat
  | .rule id _ => some id | _ => none

/-- The indirection is a left-recursive list. Only '. attr_name' contributes a
string field; a star, a subscript, or a slice contributes a different node. -/
private def fieldCount : GrammarTree → Option Nat
  | .rule 2276 [.rule 2270 _] => some 1
  | .rule 2277 [rest,.rule 2270 _] => (fieldCount rest).map (·+1)
  | _ => none

private def nameInvalid (steps : GrammarTree) (rangeVar : Bool) :=
  match fieldCount steps with
  | none => true
  | some n => rangeVar && n > 2

/-- The explicit row has an expr_list; the implicit row has an expr_list
followed by an extra a_expr. Nested lists are inside a_expr and count once. -/
private def rowPair : GrammarTree → Bool
  | .rule 2185 [_,_,.rule 2219 [.rule 2218 _,_,_],_] | .rule 2187 [_,.rule 2218 _,_,_,_] => true
  | _ => false

private def word (pieces : List SourcePiece) : GrammarTree → Option String
  | .terminal t => return ((← pieces.find? (·.token == t)).value?).getD t.lexeme.toLower
  | .rule _ [child] => word pieces child
  | _ => none

private def orderedArgs : GrammarTree → Bool
  | .rule 2062 [_,_,_,order,_] | .rule 2065 [_,_,_,_,order,_] => rule? order == some 1724
  | .rule 2063 _ | .rule 2064 _ | .rule 2066 _ => true
  | _ => false

private structure SelectOptions where
  sorted : Bool := false
  skip : Bool := false
  count : Bool := false
  offset : Bool := false
  ties : Bool := false
  ctes : Bool := false

private def pagination : GrammarTree → SelectOptions
  | .rule 1735 [limit] => pagination limit
  | .rule 1731 [limit,_] | .rule 1732 [_,limit] => {pagination limit with offset := true}
  | .rule 1733 [limit] => pagination limit
  | .rule 1734 _ => {offset := true}
  | .rule 1740 _ | .rule 1742 _ => {count := true, ties := true}
  | .rule 1736 _ => {}
  | _ => {count := true}

/-- The count can precede an OFFSET or follow one, including in PL expressions. -/
def withTies (limit : GrammarTree) : Bool := (pagination limit).ties

private def skipLock : GrammarTree → Bool
  | .rule 1772 [locks] | .rule 1774 [locks] | .rule 1776 [locks] => skipLock locks
  | .rule 1777 [locks,item] => skipLock locks || skipLock item
  | .rule 1778 [_,_,policy] => rule? policy == some 1625
  | _ => false

private def SelectOptions.merge (prev next : SelectOptions) : SelectOptions :=
  ⟨prev.sorted || next.sorted, prev.skip || next.skip, prev.count || next.count,
   prev.offset || next.offset, prev.ties || next.ties, prev.ctes || next.ctes⟩

private def layer (sort limit locks : GrammarTree) (ctes : Bool) : SelectOptions :=
  {pagination limit with sorted := rule? sort == some 1724, skip := skipLock locks, ctes}

/-- Parentheses keep the same SelectStmt. Stop at a simple_select, including
a set operation, since its operands have independent clause lists. -/
private def selectOptions : GrammarTree → SelectOptions
  | .rule 1666 [_,inner,_] | .rule 1667 [_,inner,_] | .rule 1677 [inner] => selectOptions inner
  | .rule 1669 [inner,_] => {selectOptions inner with sorted := true}
  | .rule 1672 [_,inner] => {selectOptions inner with ctes := true}
  | .rule 1673 [_,inner,_] => {selectOptions inner with ctes := true, sorted := true}
  | .rule 1670 [inner,sort,locks,limit] | .rule 1671 [inner,sort,limit,locks] =>
    (selectOptions inner).merge (layer sort limit locks false)
  | .rule 1674 [_,inner,sort,locks,limit] | .rule 1675 [_,inner,sort,limit,locks] =>
    (selectOptions inner).merge (layer sort limit locks true)
  | _ => {}

/-- Checks appear in the order of insertSelectOptions in gram.y. An outer
OFFSET also supplies LIMIT_OPTION_COUNT, which conflicts with inner WITH TIES. -/
private def selectError (inner : GrammarTree) (next : SelectOptions) : Option Reason :=
  let prev := selectOptions inner
  if prev.sorted && next.sorted then some .duplicateSort
  else if prev.offset && next.offset then some .duplicateOffset
  else if (prev.count && next.count) || (prev.ties && next.offset) then some .duplicateLimit
  else if next.ties && !(prev.sorted || next.sorted) then some .fetchOrder
  else if next.ties && (prev.skip || next.skip) then some .fetchLock
  else if prev.ctes && next.ctes then some .duplicateWith
  else none

private def xmlOptions (pieces : List SourcePiece) : GrammarTree → Option (List String)
  | .rule 1867 [item] => xmlOptions pieces item
  | .rule 1868 [items,item] => return (← xmlOptions pieces items) ++ (← xmlOptions pieces item)
  | .rule 1869 [name,_] => return [← word pieces name]
  | .rule 1870 _ => some ["default"]
  | .rule 1871 _ | .rule 1872 _ => some ["__pg__is_not_null"]
  | _ => none

private def atNode (pieces : List SourcePiece) : Nat → List GrammarTree → Option Reason
  | 2285,[_,name] => do
    let encoding ← word pieces name
    if ["utf8","utf16","utf32"].contains encoding.toLower then none else some .jsonEncoding
  | 2353,[name] => if word pieces name == some "none" then some .reservedRole else none
  | 2352,[role] =>
    if [2354,2355,2356].any (fun i => rule? role == some i) || word pieces role == some "public" then some .reservedRole else none
  | 2068,[args,within,_,_] => if rule? within == some 2152 && orderedArgs args then some .aggregateOrder else none
  | 1669,[inner,_] => selectError inner {sorted := true}
  | 1672,[_,inner] => selectError inner {ctes := true}
  | 1673,[_,inner,_] => selectError inner {ctes := true, sorted := true}
  | 1670,[inner,sort,locks,limit] | 1671,[inner,sort,limit,locks] =>
    selectError inner (layer sort limit locks false)
  | 1674,[_,inner,sort,locks,limit] | 1675,[_,inner,sort,limit,locks] =>
    selectError inner (layer sort limit locks true)
  | 1869,[name,_] => if word pieces name == some "__pg__is_not_null" then some .xmlOption else none
  | 1865,[_,_,opts] => do
    let names ← xmlOptions pieces opts
    if !names.Nodup || !names.all (["default","path","__pg__is_not_null"].contains ·) then some .xmlOption else none
  | 213,_ => some .changeCatalog
  | 384,[_,option] =>
    if [616,626,629,630].any (fun n => rule? option == some n) then some .identityOption else none
  | 1738,_ => some .commaLimit
  | 2015,_ => some .uniquePredicate
  -- oper_argtypes: '(' Typename ')' unconditionally errors.
  | 1206,_ => some .operatorArgument
  -- create_extension_opt_item: FROM NonReservedWord_or_Sconst.
  | 665,_ => some .extensionFrom
  -- RowSecurityDefaultPermissive: AS IDENT uses the decoded identifier,
  -- including folding and UESCAPE, exactly as strcmp in the C action.
  | 746,[_,.terminal ident] => do
    let piece ← pieces.find? (·.token == ident)
    let name ← piece.value?
    if name == "permissive" || name == "restrictive" then none else some .policyMode
  -- qualified_name, PublicationObjSpec and func_name: ColId indirection.
  | 2326,[_,steps] | 1382,[_,steps,_,_] => if nameInvalid steps true then some .qualifiedName else none
  | 2333,[_,steps] | 1113,[_,steps] => if nameInvalid steps false then some .qualifiedName else none
  | 1998,[left,_,right] => if !rowPair left then some (.overlapsArity true)
                           else if !rowPair right then some (.overlapsArity false) else none
  -- CopyStmt, with either a table or an embedded query. Match the reduced
  -- opt_program and copy_file_name, preserving quoted 'STDIN' filenames.
  | 402,[_,_,_,_,direction,program,file,_,_,_,where_] =>
    if rule? program == some 406 && [some 409,some 410].contains (rule? file) then some .programStream
    else if rule? direction == some 405 && rule? where_ == some 1850 then some .copyToWhere
    else none
  | 403,[_,_,_,_,_,program,file,_,_] =>
    if rule? program == some 406 && [some 409,some 410].contains (rule? file) then some .programStream else none
  | _,_ => none

def first (pieces : List SourcePiece) : GrammarTree → Option Failure
  | .terminal _ => none
  | .rule number children => (children.map (first pieces)).findSome? id <|> (atNode pieces number children).map (⟨number,·⟩)

/-- A refusal identifies the matching grammar action at an actual node of the supplied derivation. -/
inductive Occurs (pieces : List SourcePiece) (failure : Failure) : GrammarTree → Prop where
  | atRule (reduction : atNode pieces number children = some reason)
      (identity : failure = ⟨number,reason⟩) : Occurs pieces failure (.rule number children)
  | inChild (member : child ∈ children) (proof : Occurs pieces failure child) :
      Occurs pieces failure (.rule number children)

theorem first_sound (pieces : List SourcePiece) (tree : GrammarTree) (f : Failure)
    (h : first pieces tree = some f) : Occurs pieces f tree := by
  cases ht : tree with
  | terminal t => simp [ht,first] at h
  | rule n cs =>
    simp only [ht,first] at h
    cases hit : (cs.map (first pieces)).findSome? id with
    | some g =>
      have eq : g = f := by simpa [hit] using h
      subst g
      obtain ⟨v,mem,vs⟩ := List.exists_of_findSome?_eq_some hit
      obtain ⟨child,hc,he⟩ := List.mem_map.mp mem
      exact .inChild hc (first_sound pieces child f (he.trans vs))
    | none =>
      cases localRule : atNode pieces n cs with
      | none => simp [hit,localRule] at h
      | some r => exact .atRule localRule (by simpa [hit,localRule] using h.symm)
termination_by sizeOf tree
decreasing_by
  have small := List.sizeOf_lt_of_mem hc
  rw [ht]
  simp_wf
  omega
def certified (pieces : List SourcePiece) (tree : GrammarTree) : Option {f // Occurs pieces f tree} :=
  match h : first pieces tree with
  | none => none
  | some f => some ⟨f,first_sound pieces tree f h⟩

end SQLean.PostgresGrammar.ReductionErrors
