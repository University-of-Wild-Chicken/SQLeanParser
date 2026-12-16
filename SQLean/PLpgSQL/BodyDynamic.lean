import SQLean.PLpgSQL.BodyEffects
import SQLean.PLpgSQL.RuntimeSQL

/-!
Derive the first-use trace of a positional EXECUTE chain at one explicit
identifier. The only dynamic syntax is the identifier between two literal
parts. All three concrete commands go through the typed parser and the
PostgreSQL grammar. The two LIMIT 1 scans can choose independently from the
visible rows. The judgment records each NOTICE's arguments in order.
-/
namespace SQLean.PLpgSQL.BodyDynamic
open Advanced

structure Pair where
  left : Nat
  right : Nat
  deriving Repr

def Pair.fits (p : Pair) : Bool := p.left ≤ 2147483647 && p.right ≤ 2147483647

def Pair.fields (p : Pair) : List Advanced.Expr :=
  [.literal (.int p.left),.literal (.int p.right)]

private def named (n : Name) : DataType := ⟨.named none n,[]⟩
private def ref (n : Name) := Advanced.Expr.column none n none
private def field (n f : Name) := Advanced.Expr.column (some n) f none

/-- The final destination is an ordinary composite, not the table row
type used by the two preceding queries. All three scalar slots are int4. -/
structure Locals where
  recordName : Name
  tableRow : Name
  table : Name
  output : Name
  target : Name
  x : Name
  y : Name
  z : Name

private def declarations? (ds : List PLDeclaration) : Option Locals := do
  let [.recordVar recName,.rowType row none table,
    .scalar ⟨dest,⟨.named none t,[]⟩,false,false,none⟩,
    .scalar ⟨x,⟨.int,[]⟩,false,false,none⟩,.scalar ⟨y,⟨.int,[]⟩,false,false,none⟩,
    .scalar ⟨z,⟨.int,[]⟩,false,false,none⟩] := ds | none
  let names := [recName,row,dest,x,y,z]
  guard (names.eraseDups.length == names.length &&
    names.all (fun n => ConversionContract.nameOk n && !n.startsWith "$" && n != "found") &&
    RuntimeSQL.simpleIdentifier table && RuntimeSQL.simpleIdentifier t && table != t)
  return ⟨recName,row,table,dest,t,x,y,z⟩

/-- The literal SELECT expands ROW(x,y)::table through the default
column name "row". A conflicting alias would change name resolution. -/
private def expanded? (table : Name) (q : Advanced.Query) : Option Pair := do
  let .select outer := q.body | none
  let some (.derived inner alias [] false) := outer.source | none
  let .select sel := inner.body | none
  let [.expression (.cast (.row [.literal (.int x),.literal (.int y)]) ty) none] := sel.items | none
  let star := Advanced.Expr.pgScalar .expressionStar [ref "row"]
  let row : Pair := ⟨x,y⟩
  guard (row.fits && ty == named table && alias != "row" &&
    inner == {body := .select {items := sel.items}} &&
    q == {body := .select {items := [.expression star none],source := outer.source}})
  return row

structure Chain where
  locals : Locals
  first : Name
  second : Name
  insertSQL : Advanced.Expr
  readSQL : Advanced.Expr
  extraSQL : Advanced.Expr
  expanded : Pair

def chain? (r : Routine) : Option Chain := do
  guard (r.arguments == [⟨none,⟨.varchar,[]⟩,.input⟩] && r.result == .scalar (named "record") &&
    r.defaults.isEmpty && r.properties.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty)
  let .plpgsql (.declared ds body .done) := r.body | none
  let d ← declarations? ds
  let .executeSQL (.runtime ins) [] .discard
      (.executeSQL (.template (.query literal)) [] (.into false [recName])
        (.raiseMessage .notice "% %" [.column (some p) a none,.column (some q) b none] tail)) := body | none
  guard (a != b && recName == d.recordName && p == recName && q == recName)
  let pair ← expanded? d.table literal
  let .executeSQL (.runtime first) [] (.into false [row])
      (.raiseMessage .notice "% %" [v,w] next) := tail | none
  guard (row == d.tableRow && v == field row a && w == field row b)
  let .executeSQL (.runtime second) [] (.into false targets)
      (.raiseMessage .notice "% % %" values finish) := next | none
  guard (targets == [d.x,d.y,d.z] && values == targets.map ref)
  let .executeSQL (.template (.query _)) [] (.into false [output]) (.returnValue result .done) := finish | none
  guard (output == d.output && result == ref output)
  return ⟨d,a,b,ins,first,second,pair⟩

/-- Each derivation links the exact command parsed for this argument to
its effect. Aliases, RETURNING, explicit columns, extra predicates and
additional SQL commands are excluded. -/
inductive Specialized (name : Name) (expr : Advanced.Expr) : PLCommand → Prop where
  | parsed (replay : RuntimeSQL.command name expr = some command) : Specialized name expr command

def insertCommand (name : Name) (p : Pair) : PLCommand :=
  .template (.insert {table := name,source := .values [p.fields]})

def readCommand (name : Name) (extra : Option Nat) : PLCommand :=
  let items := Advanced.SelectItem.all none none ::
    extra.toList.map (fun x => Advanced.SelectItem.expression (.literal (.int x)) none)
  .template (.query {body := .select {items,source := some (.table name none [] none)},limit := some 1})

structure Commands (c : Chain) where
  inserted : Pair
  extra : Nat
  bounds : inserted.fits = true ∧ extra ≤ 2147483647
  insert : Specialized c.locals.table c.insertSQL (insertCommand c.locals.table inserted)
  first : Specialized c.locals.table c.readSQL (readCommand c.locals.table none)
  second : Specialized c.locals.table c.extraSQL (readCommand c.locals.table (some extra))

def commands? (c : Chain) : Option (Commands c) := do
  let t := c.locals.table
  match h : RuntimeSQL.command t c.insertSQL with
  | some (.template (.insert ⟨table,none,[],.values [[.literal (.int x),.literal (.int y)]],none,[],none,none⟩)) =>
    if same : table = t then
      match h₁ : RuntimeSQL.command t c.readSQL with
      | some (.template (.query ⟨.select ⟨[.all none none],some (.table n none [] none),none,[],none,false,[]⟩,
          [],false,[],some (.literal (.int 1)),none,[],false⟩)) =>
        if same₁ : n = t then
          match h₂ : RuntimeSQL.command t c.extraSQL with
          | some (.template (.query ⟨.select ⟨[.all none none,.expression (.literal (.int k)) none],
              some (.table m none [] none),none,[],none,false,[]⟩,[],false,[],some (.literal (.int 1)),none,[],false⟩)) =>
            if same₂ : m = t then
              if fits : (Pair.mk x y).fits = true ∧ k ≤ 2147483647 then
                return ⟨⟨x,y⟩,k,fits,
                  .parsed (by rw [same] at h; exact h),
                  .parsed (by rw [same₁] at h₁; exact h₁),
                  .parsed (by rw [same₂] at h₂; exact h₂)⟩
              else none
            else none
          | _ => none
        else none
      | _ => none
    else none
  | _ => none

/-- The argument is supplied as text and must be exactly the single
visible relation identifier used for %ROWTYPE. The OID 23 denotes int4.
These are premises for this trace, not facts inferred about the database. -/
structure Site where
  relationArgument : Name
  table : Name
  outputType : Name
  tableFields : List (Name × Nat)
  compositeFields : List (Name × Nat)
  callerTypes : List Nat
  deriving Lean.ToJson

def required (c : Chain) : Site :=
  let columns := [(c.first,23),(c.second,23)]
  ⟨c.locals.table,c.locals.table,c.locals.target,columns,columns,[23,23]⟩

abbrev Cell := Option Int32
abbrev Row := Cell × Cell

private def cell (n : Nat) : Cell := some (Int32.ofInt (Int.ofNat n))
def Pair.row (p : Pair) : Row := (cell p.left, cell p.right)
def cells (r : Row) : List Cell := [r.1,r.2]

structure Effects where
  rows : List Row
  notices : List (List Cell)
  output : Row

/-- Rows model the visible bag of values, with multiplicity. Appending
the inserted value here makes no claim about physical scan order. Neither
independent LIMIT 1 is assumed to choose the newly inserted row. -/
def effect {c : Chain} (ops : Commands c) (result : Pair)
    (before : List Row) (first second : Row) : Effects :=
  ⟨before ++ [ops.inserted.row],
    [cells c.expanded.row, cells first, cells second ++ [cell ops.extra]],result.row⟩

inductive Runs {c : Chain} (ops : Commands c) (result : Pair) (site : Site)
    (before : List Row) : Effects → Prop where
  | select (bound : site = required c)
      (left : first ∈ before ++ [ops.inserted.row])
      (right : second ∈ before ++ [ops.inserted.row]) :
      Runs ops result site before (effect ops result before first second)

variable {c : Chain} (ops : Commands c) (result : Pair)

theorem possible (before : List Row) :
    ∃ after, Runs ops result (required c) before after :=
  ⟨effect ops result before ops.inserted.row ops.inserted.row, .select rfl (by simp) (by simp)⟩

theorem effects {site : Site} {before : List Row} {after : Effects}
    (run : Runs ops result site before after) :
    site = required c ∧ after.rows = before ++ [ops.inserted.row] ∧
    after.output = result.row ∧
    ∃ first ∈ after.rows, ∃ second ∈ after.rows,
      after.notices = [cells c.expanded.row,cells first,cells second ++ [cell ops.extra]] := by
  cases run with
  | select bound left right => exact ⟨bound,rfl,rfl,_,left,_,right,rfl⟩

/-- No trace can substitute another spelling or an extra WHERE clause
for the statements certified at this entry site. -/
theorem replay {site : Site} {before : List Row} {after : Effects}
    (run : Runs ops result site before after) :
    RuntimeSQL.command site.relationArgument c.insertSQL =
      some (insertCommand site.table ops.inserted) ∧
    RuntimeSQL.command site.relationArgument c.readSQL =
      some (readCommand site.table none) ∧
    RuntimeSQL.command site.relationArgument c.extraSQL =
      some (readCommand site.table (some ops.extra)) := by
  have bound := (effects ops result run).1
  subst site
  cases ops.insert with
  | parsed a =>
    cases ops.first with
    | parsed b =>
      cases ops.second with
      | parsed d => exact ⟨a,b,d⟩

theorem inserted_once {site : Site} {before : List Row} {after : Effects}
    (run : Runs ops result site before after) :
    after.rows.length = before.length + 1 ∧ after.notices.length = 3 := by
  cases run
  simp [effect]

theorem empty_exact {after : Effects} (run : Runs ops result (required c) [] after) :
    after = effect ops result [] ops.inserted.row ops.inserted.row := by
  cases run with
  | select _ left right =>
    simp only [List.nil_append,List.mem_singleton] at left right
    subst_vars
    rfl

structure Proof (r : Routine) where
  suffix : BodyEffects.OverwriteProof r
  chain : Chain
  syntaxChecked : chain? r = some chain
  commands : Commands chain
  output : Pair
  complete : suffix.plan.preceding = 7 ∧ suffix.plan.target = chain.locals.target ∧
    output = ⟨suffix.plan.first,suffix.plan.second⟩
  bounded : output.fits = true
  total : ∀ before, ∃ after, Runs commands output (required chain) before after
  isolated : ∀ after, Runs commands output (required chain) [] after →
    after = effect commands output [] commands.inserted.row commands.inserted.row

def certify (r : Routine) : Option (Proof r) := do
  let suffix ← BodyEffects.overwriteProof? r
  match h : chain? r with
  | none => none
  | some chain =>
    let commands ← commands? chain
    let output : Pair := ⟨suffix.plan.first,suffix.plan.second⟩
    if complete : suffix.plan.preceding = 7 ∧ suffix.plan.target = chain.locals.target then
      if bounded : output.fits = true then
        return ⟨suffix,chain,h,commands,output,⟨complete.1,complete.2,rfl⟩,bounded,
          possible commands output,fun _ => empty_exact commands output⟩
      else none
    else none

def report? (r : Routine) : Option Lean.Json := do
  let w ← certify r
  let isolated := effect w.commands w.output [] w.commands.inserted.row w.commands.inserted.row
  let values := fun (xs : List Cell) => xs.map (·.map Int32.toInt)
  return Lean.Json.mkObj [("stage","on-entry"),("requiresSite", Lean.toJson (required w.chain)),
    ("insert",Lean.toJson (values (cells w.commands.inserted.row))),
    ("expanded",Lean.toJson (values (cells w.chain.expanded.row))),
    ("extra",Lean.toJson w.commands.extra),
    ("emptyNotices",Lean.toJson (isolated.notices.map values)),
    ("result",Lean.toJson (values (cells isolated.output))),
    ("suffix",w.suffix.report),
    ("scope","Given this exact non-NULL identifier, visible types and caller descriptor, a readable and writable ordinary table without constraints, policies, rules, triggers or concurrent writes, and stock operators, insert one row. Each LIMIT 1 independently chooses a visible row after insertion. The NOTICE lists shown assume an initially empty table. The final result is independent of both choices.")]

end SQLean.PLpgSQL.BodyDynamic
