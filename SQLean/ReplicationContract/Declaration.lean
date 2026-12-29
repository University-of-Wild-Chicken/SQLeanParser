import SQLean.SelectContract.LiteralInput
import SQLean.SelectContract.StockOperators
import SQLean.InitialCatalog.Routines

/-! Local requirements of PostgreSQL 16.15 publicationcmds.c and
subscriptioncmds.c, independent of the absent or supplied catalog.
No check chooses between earlier server errors or initiates a connection. -/
namespace SQLean.ReplicationContract.Declaration
open Advanced

inductive Issue where
  | publish | objects | predicate | settings | slot | connection | publications | skip
  deriving BEq, DecidableEq, Repr

abbrev Checks := List (Issue × Bool)

def Passed (checks : Checks) : Prop := ∀ i b, (i,b) ∈ checks → b = true

def first : Checks → Option Issue
  | [] => none
  | (_,true) :: rest => first rest
  | (i,false) :: _ => some i

theorem clear_iff (cs : Checks) : first cs = none ↔ Passed cs := by
  induction cs with
  | nil => simp [first,Passed]
  | cons pair rest ih =>
    rcases pair with ⟨i,_ | _⟩
    · simp [first,Passed]
      exact ⟨i,fun h => (h rfl).elim⟩
    · simp [first,ih,Passed]

/-- A parsed ICONST can retain a hexadecimal, octal or binary spelling.
Interpret the preserved spelling with the independent integer input rules.
A quoted string such as '1' remains a string. -/
private def scalar (o : ReplicationOption) : Option String := do
  let raw ← o.value
  if !o.integer then return raw.toLower
  match SelectContract.LiteralInput.integerValue raw 32 with
  | .ok n => return toString n
  | .error _ => return raw

def boolean (o : ReplicationOption) : Option Bool := match scalar o with
  | none | some "true" | some "on" => some true
  | some "1" => if o.integer then some true else none
  | some "false" | some "off" => some false
  | some "0" => if o.integer then some false else none
  | _ => none

private def option (os : List ReplicationOption) (key : Name) (fallback : Bool) : Bool :=
  ((os.find? (·.name == key)).bind boolean).getD fallback

/-- parse_subscription_options defaults enabled/create_slot/copy_data
to connect. Explicit true with connect=false cannot be satisfied. -/
structure Startup where
  connect : Bool
  enabled : Bool
  createSlot : Bool
  copyData : Bool
  noSlot : Bool
  deriving Repr, BEq

def startup (os : List ReplicationOption) : Startup :=
  let c := option os "connect" true
  ⟨c,option os "enabled" c,option os "create_slot" c,option os "copy_data" c,
    os.any (fun o => o.name == "slot_name" && o.value == some "none")⟩

def Startup.compatible (s : Startup) : Bool :=
  (s.connect || !(s.enabled || s.createSlot || s.copyData)) &&
    (!s.noSlot || !(s.enabled || s.createSlot))

theorem Startup.offline {s : Startup} (ok : s.compatible = true) (off : s.connect = false) :
    s.enabled = false ∧ s.createSlot = false ∧ s.copyData = false := by
  simp [Startup.compatible,off] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2⟩

theorem Startup.slotless {s : Startup} (ok : s.compatible = true) (absent : s.noSlot = true) :
    s.enabled = false ∧ s.createSlot = false := by
  simp [Startup.compatible,absent] at ok
  exact ok.2

private def validSetting (o : ReplicationOption) : Bool :=
  match o.name with
  | "streaming" => o.value.map String.toLower == some "parallel" || (boolean o).isSome
  | "origin" => o.value.any fun v => ["any","none"].contains v.toLower
  | "synchronous_commit" => (scalar o).all fun v =>
    ["off","local","remote_write","on","remote_apply","true","false","yes","no","1","0"].contains v.toLower
  | "slot_name" => o.value.any fun v => !v.isEmpty
  | "connect" | "enabled" | "create_slot" | "copy_data" | "binary" | "disable_on_error"
  | "password_required" | "run_as_owner" | "two_phase" | "refresh" => (boolean o).isSome
  | _ => true

def settings (os : List ReplicationOption) : Bool :=
  decide (os.map (·.name)).Nodup && os.all validSetting

private def system (n : Name) : Bool :=
  ["ctid","tableoid","xmin","xmax","cmin","cmax"].contains n

/-- Follow ordinary binary operands. A publication filter may only
use immutable built-in functions and operators. A user overload cannot
rescue an absent built-in spelling. Calls with arguments might instead
be projections or coercions, so only zero-argument calls are tested. -/
private def forbidden (table : Name) : Nat → Advanced.Expr → Bool
  | 0, _ => false
  | _+1, .inQuery .. | _+1, .exists .. | _+1, .scalarQuery ..
  | _+1, .arrayQuery .. | _+1, .quantifiedQuery .. | _+1, .countAll
  | _+1, .filteredAggregate .. | _+1, .rowNumber .. | _+1, .setToDefault => true
  | _+1, .aggregate .avg (.column none n none) _ => n != table
  | _+1, .column none n none => system n
  | _+1, .call [n] [] =>
    n.utf8ByteSize ≤ 63 && (n == "random" || !InitialCatalog.routineNames.contains n)
  | _+1, .pgScalar (.operatorCall op _) _ =>
    op.symbol != "!=" && !SelectContract.stockOperatorNames.contains op.symbol
  | n+1, .binary _ a b => forbidden table n a || forbidden table n b
  | _, _ => false

private def filterOK (obj : PublicationObject) : Bool :=
  match obj with
  | .table t _ (some e) => !(e matches .literal (.int _) | .decimal _) && !forbidden t.name 48 e
  | _ => true

private def entryOK (a : ReplicationMembershipEdit) : PublicationObject → Bool
  | .schema (some "pg_catalog") => false
  | .table _ cols w =>
    (a != .drop || (cols.isEmpty && w.isNone)) && decide cols.Nodup && !cols.any system
  | _ => true

/-- The same resolved table may be repeated only when the declarations
supply neither column lists nor filters. Compare the written paths
literally. Different spellings may still require catalog lookup. -/
private def distinctTargets : List PublicationObject → Bool
  | [] => true
  | .table t cs p :: more =>
    !more.any (fun
      | .table u ds q => t == u && (!cs.isEmpty || !ds.isEmpty || p.isSome || q.isSome)
      | _ => false) && distinctTargets more
  | _ :: more => distinctTargets more

def members (a : ReplicationMembershipEdit) (xs : List PublicationObject) : Checks :=
  let hasSchema := xs.any (fun x => x matches .schema _)
  let hasCols := xs.any fun
    | .table _ (_ :: _) _ => true
    | _ => false
  [(.objects,!(hasSchema && hasCols)),(.objects,xs.all (entryOK a)),
   (.objects,distinctTargets xs),(.predicate,xs.all filterOK)]

theorem schemaColumns {a xs ns t c cs p}
    (schema : .schema ns ∈ xs) (table : .table t (c :: cs) p ∈ xs) :
    ¬ Passed (members a xs) := by
  intro accepted
  have x := accepted .objects _ (List.mem_cons_self ..)
  have h : xs.any (fun x => x matches .schema _) = true :=
    List.any_eq_true.mpr ⟨_,schema,rfl⟩
  have g : xs.any (fun | .table _ (_ :: _) _ => true | _ => false) = true :=
    List.any_eq_true.mpr ⟨_,table,rfl⟩
  simp [h,g] at x

/-- Keyword entries of PQconninfoParse("") in the stock libpq 16 build,
plus the accepted legacy alias requiressl. -/
private def connKeys :=
  ["service","user","password","passfile","channel_binding","connect_timeout",
   "dbname","host","hostaddr","port","client_encoding","options","application_name",
   "fallback_application_name","keepalives","keepalives_idle","keepalives_interval",
   "keepalives_count","tcp_user_timeout","sslmode","sslcompression","sslcert","sslkey",
   "sslcertmode","sslpassword","sslrootcert","sslcrl","sslcrldir","sslsni","requirepeer",
   "require_auth","ssl_min_protocol_version","ssl_max_protocol_version","gssencmode",
   "krbsrvname","gsslib","gssdelegation","replication","target_session_attrs",
   "load_balance_hosts","requiressl"]

/-- A bare word lacks an equals sign. An unrecognized single assignment
is rejected by the connection string parser before publisher access. -/
def malformed (info : String) : Bool :=
  let token := fun (s : String) => !s.isEmpty && s.toList.all
    (fun c => c.toNat < 128 && (c.isAlphanum || c == '_'))
  match info.splitOn "=" with
  | [key] => token key
  | [key,value] => token key && token value && !connKeys.contains key
  | _ => false

end SQLean.ReplicationContract.Declaration
