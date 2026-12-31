import SQLean.AdvancedSyntax

/-! Canonical SQL serialization. Parentheses preserve precedence and the
scope of ORDER BY/LIMIT and WITH clauses in set-operation operands.
Procedural SELECT INTO and PERFORM keep a bare leading keyword. -/
namespace SQLean.Advanced

private def quoteName (s : String) : String := "\"" ++ s.replace "\"" "\"\"" ++ "\""
private def quoteText (s : String) : String := "'" ++ s.replace "'" "''" ++ "'"
private def comma (xs : List String) : String := String.intercalate ", " xs
private def paren (s : String) : String := "(" ++ s ++ ")"
private def nameList (xs : List Name) : String := paren (comma (xs.map quoteName))

private def roleSql : SchemaRole → String
  | .named n => quoteName n | .currentRole => "CURRENT_ROLE" | .currentUser => "CURRENT_USER"
  | .sessionUser => "SESSION_USER" | .publicRole => "PUBLIC"

private def privilegeActionSql (edit : PrivilegeEdit) (requested : PrivilegeSelection) (refs : String)
    (grantees : List SchemaRole) (grantor : Option SchemaRole) : String := Id.run do
  let cols := fun (ns : List Name) => if ns.isEmpty then "" else " " ++ nameList ns
  let privs := match requested with
    | .all ns => "ALL PRIVILEGES" ++ cols ns
    | .listed ps => comma (ps.map (fun p => (if p.name == "alter system" then "ALTER SYSTEM" else quoteName p.name) ++ cols p.columns))
  let recipients := comma (grantees.map roleSql)
  let byRole := (grantor.map (fun r => " GRANTED BY " ++ roleSql r)).getD ""
  return match edit with
    | .grant option => "GRANT " ++ privs ++ " ON " ++ refs ++ " TO " ++ recipients ++
        (if option then " WITH GRANT OPTION" else "") ++ byRole
    | .revoke only cascade => "REVOKE " ++ (if only then "GRANT OPTION FOR " else "") ++
        privs ++ " ON " ++ refs ++ " FROM " ++ recipients ++ byRole ++ (if cascade then " CASCADE" else "")

private def maintenanceOptionsSql (options : List MaintenanceOption) : String := Id.run do
  let opts := options.map fun o => quoteName o.name ++ match o.value with
    | .omitted => "" | .text s => " " ++ quoteText s
    | .integer n => " " ++ toString n | .numeric s => " " ++ s
  return if opts.isEmpty then "" else " " ++ paren (comma opts)

private def refSql (r : ConstraintRef) :=
  String.intercalate "." ((r.database.toList ++ r.schema.toList ++ [r.name]).map quoteName)

private def replicationOptions (clause : String) (opts : List ReplicationOption) :=
  if opts.isEmpty then "" else clause ++ paren (comma (opts.map fun o =>
    quoteName o.name ++ (o.value.map (fun v => " = " ++ (if o.integer then v else quoteText v))).getD ""))

private def publicationTableSql (render : Expr → String) (t : TruncateTarget) (cols : List Name) (pred : Option Expr) :=
  (if t.inheritance == .only then "ONLY " else "") ++ refSql ⟨t.name,t.schema,t.database⟩ ++
    (if t.inheritance == .explicitDescendants then " *" else "") ++ (if cols.isEmpty then "" else " " ++ nameList cols) ++
    (pred.map (fun w => " WHERE " ++ paren (render w))).getD ""

private def publicationObjectSql (render : Expr → String) : PublicationObject → String
  | .schema n => "TABLES IN SCHEMA " ++ (n.map quoteName).getD "CURRENT_SCHEMA"
  | .table t cols pred => "TABLE " ++ publicationTableSql render t cols pred
  | .invalidContinuation none .. => "CURRENT_SCHEMA"
  | .invalidContinuation (some t) cols pred => publicationTableSql render t cols pred

private def replicationAction : ReplicationMembershipEdit → String
  | .add => " ADD " | .set => " SET " | .drop => " DROP "

private def replicationSql (render : Expr → String) : ReplicationDDL → String
  | .publicationCreate n allTables objs opts => "CREATE PUBLICATION " ++ quoteName n ++
    (if allTables then " FOR ALL TABLES" else if objs.isEmpty then "" else " FOR " ++ comma (objs.map (publicationObjectSql render))) ++ replicationOptions " WITH " opts
  | .publicationOptions n opts => "ALTER PUBLICATION " ++ quoteName n ++ replicationOptions " SET " opts
  | .publicationMembers n a objs => "ALTER PUBLICATION " ++ quoteName n ++ replicationAction a ++ comma (objs.map (publicationObjectSql render))
  | .subscriptionCreate n c pubs opts => "CREATE SUBSCRIPTION " ++ quoteName n ++ " CONNECTION " ++ quoteText c ++ " PUBLICATION " ++ comma (pubs.map quoteName) ++ replicationOptions " WITH " opts
  | .subscriptionConnection n c => "ALTER SUBSCRIPTION " ++ quoteName n ++ " CONNECTION " ++ quoteText c
  | .subscriptionMembers n a pubs opts => "ALTER SUBSCRIPTION " ++ quoteName n ++ replicationAction a ++ "PUBLICATION " ++ comma (pubs.map quoteName) ++ replicationOptions " WITH " opts
  | .subscriptionSkip n opts => "ALTER SUBSCRIPTION " ++ quoteName n ++ replicationOptions " SKIP " opts
  | .subscriptionOptions n opts => "ALTER SUBSCRIPTION " ++ quoteName n ++ replicationOptions " SET " opts
  | .subscriptionEnabled n enabled => "ALTER SUBSCRIPTION " ++ quoteName n ++ if enabled then " ENABLE" else " DISABLE"
  | .subscriptionRefresh n opts => "ALTER SUBSCRIPTION " ++ quoteName n ++ " REFRESH PUBLICATION" ++ replicationOptions " WITH " opts
  | .subscriptionDrop n skip cascade => "DROP SUBSCRIPTION " ++ (if skip then "IF EXISTS " else "") ++ quoteName n ++ if cascade then " CASCADE" else ""

private def indexMaintenanceSql : IndexMaintenance → String
  | .cluster [⟨"verbose",.omitted⟩] none => "CLUSTER VERBOSE"
  | .cluster opts target => "CLUSTER" ++ maintenanceOptionsSql opts ++ (target.map (fun (r,i) =>
      " " ++ refSql r ++ (i.map (fun n => " USING " ++ quoteName n)).getD "")).getD ""
  | .reindex opts target => "REINDEX" ++ maintenanceOptionsSql opts ++ match target with
    | .index r => " INDEX " ++ refSql r | .table r => " TABLE " ++ refSql r
    | .schema n => " SCHEMA " ++ quoteName n
    | .database sys n => (if sys then " SYSTEM" else " DATABASE") ++ (n.map (fun d => " " ++ quoteName d)).getD ""

private def maintenanceSql (cmd : Maintenance) : String := Id.run do
  let targets := cmd.targets.map fun t =>
    refSql t.relation ++
      (if t.columns.isEmpty then "" else nameList t.columns)
  return (if cmd.vacuum then "VACUUM" else "ANALYZE") ++
    maintenanceOptionsSql cmd.options ++
    (if targets.isEmpty then "" else " " ++ comma targets)

private def eventSql : EventTriggerDDL → String
  | .create n e filters handler =>
    let conditions := filters.map fun f => quoteName f.name ++ " IN " ++ paren (comma (f.values.map quoteText))
    "CREATE EVENT TRIGGER " ++ quoteName n ++ " ON " ++ quoteName e ++
      (if filters.isEmpty then "" else " WHEN " ++ String.intercalate " AND " conditions) ++
      " EXECUTE FUNCTION " ++ String.intercalate "." (handler.map quoteName) ++ "()"
  | .alter n m => "ALTER EVENT TRIGGER " ++ quoteName n ++ match m with
    | .origin => " ENABLE" | .replica => " ENABLE REPLICA" | .always => " ENABLE ALWAYS" | .disabled => " DISABLE"

private def foreignOptionsSql (ops : List ForeignOption) : String :=
  let parts := ops.map fun o => match o with
    | .explicitAdd n v => "ADD " ++ quoteName n ++ " " ++ quoteText v
    | .add n v => quoteName n ++ " " ++ quoteText v
    | .set n v => "SET " ++ quoteName n ++ " " ++ quoteText v
    | .drop n => "DROP " ++ quoteName n
  if parts.isEmpty then "" else " OPTIONS " ++ paren (comma parts)

private def foreignSql : ForeignDDL → String
  | .wrapper create n fs os =>
    let funcs := fs.map fun f =>
      let k := if f.validator then "VALIDATOR" else "HANDLER"
      match f.function with | none => " NO " ++ k | some ns => " " ++ k ++ " " ++ String.intercalate "." (ns.map quoteName)
    (if create then "CREATE" else "ALTER") ++ " FOREIGN DATA WRAPPER " ++ quoteName n ++ String.join funcs ++ foreignOptionsSql os
  | .serverCreate n skip k v fdw os =>
    "CREATE SERVER " ++ (if skip then "IF NOT EXISTS " else "") ++ quoteName n ++
      (k.map (fun str => " TYPE " ++ quoteText str)).getD "" ++ (v.map (fun str => " VERSION " ++ quoteText str)).getD "" ++
      " FOREIGN DATA WRAPPER " ++ quoteName fdw ++ foreignOptionsSql os
  | .serverAlter n v os =>
    "ALTER SERVER " ++ quoteName n ++ (v.map (fun ver => " VERSION " ++ (ver.map quoteText).getD "NULL")).getD "" ++ foreignOptionsSql os
  | .mappingCreate role srv skip os =>
    "CREATE USER MAPPING " ++ (if skip then "IF NOT EXISTS " else "") ++ "FOR " ++ roleSql role ++ " SERVER " ++ quoteName srv ++ foreignOptionsSql os
  | .mappingAlter role srv os => "ALTER USER MAPPING FOR " ++ roleSql role ++ " SERVER " ++ quoteName srv ++ foreignOptionsSql os
  | .mappingDrop role srv skip =>
    "DROP USER MAPPING " ++ (if skip then "IF EXISTS " else "") ++ "FOR " ++ roleSql role ++ " SERVER " ++ quoteName srv

private def extensionSql (cmd : ExtensionDDL) : String :=
  let ext := quoteName cmd.name
  match cmd.edit with
  | .create guarded opts =>
    let opt := fun o => match o with
      | ExtensionOption.schema n => " SCHEMA " ++ quoteName n
      | .version v => " VERSION " ++ quoteText v
      | .cascade => " CASCADE"
    "CREATE EXTENSION " ++ (if guarded then "IF NOT EXISTS " else "") ++ ext ++ String.join (opts.map opt)
  | .update versions => "ALTER EXTENSION " ++ ext ++ " UPDATE" ++ String.join (versions.map (" TO " ++ quoteText ·))
  | .member add kind ref => "ALTER EXTENSION " ++ ext ++ (if add then " ADD " else " DROP ") ++ kind.sql ++ " " ++ refSql ref

private def tablespaceSql (cmd : TablespaceDDL) : String :=
  let opts := fun (xs : List TablespaceOption) => paren (comma (xs.map fun x => (x.optionNamespace.map (fun n => quoteName n ++ ".")).getD "" ++ quoteName x.name ++
    (x.value.map (fun s => " = " ++ quoteText s)).getD ""))
  let name := quoteName cmd.name
  match cmd.edit with
  | .create owner loc fields => "CREATE TABLESPACE " ++ name ++ (owner.map (fun o => " OWNER " ++ roleSql o)).getD "" ++
      " LOCATION " ++ quoteText loc ++ (if fields.isEmpty then "" else " WITH " ++ opts fields)
  | .options reset fields => "ALTER TABLESPACE " ++ name ++ (if reset then " RESET " else " SET ") ++ opts fields
  | .rename newName => "ALTER TABLESPACE " ++ name ++ " RENAME TO " ++ quoteName newName
  | .owner role => "ALTER TABLESPACE " ++ name ++ " OWNER TO " ++ roleSql role
  | .drop cond => "DROP TABLESPACE " ++ (if cond then "IF EXISTS " else "") ++ name

private def privilegesSql (cmd : ObjectPrivileges) : String := Id.run do
  let refs := match cmd.targets with
    | .objects kind objects =>
      kind.sql ++ " " ++ comma (objects.map fun o =>
        String.intercalate "." ((o.database.toList ++ o.schema.toList ++ [o.name]).map quoteName))
    | .inSchemas seq ns => (if seq then "ALL SEQUENCES" else "ALL TABLES") ++ " IN SCHEMA " ++ comma (ns.map quoteName)
  return privilegeActionSql cmd.edit cmd.privileges refs cmd.grantees cmd.grantor

private def defaultPrivilegesSql (cmd : DefaultPrivileges) : String :=
  let scopes := cmd.scopes.map fun s => match s with
    | .schemas names => " IN SCHEMA " ++ comma (names.map quoteName)
    | .roles names => " FOR ROLE " ++ comma (names.map roleSql)
  "ALTER DEFAULT PRIVILEGES" ++ String.join scopes ++ " " ++ privilegeActionSql cmd.edit cmd.privileges cmd.kind.sql cmd.grantees none

private def membershipSql (cmd : MembershipCommand) : String :=
  let issuer := (cmd.grantor.map fun r => " GRANTED BY " ++ roleSql r).getD ""
  let member := roleSql cmd.member
  match cmd.edit with
  | .grant options =>
    let opts := options.map fun (f,on) => f.label ++ (if on then " TRUE" else " FALSE")
    "GRANT " ++ quoteName cmd.role ++ " TO " ++ member ++ (if opts.isEmpty then "" else " WITH " ++ comma opts) ++ issuer
  | .revoke flag cascade =>
    "REVOKE " ++ (flag.map (fun f => f.label ++ " OPTION FOR ")).getD "" ++ quoteName cmd.role ++
      " FROM " ++ member ++ issuer ++ (if cascade then " CASCADE" else "")

private def gucScopeSql : GucScope → String
  | .implicit => "SET " | .session => "SET SESSION " | .localScope => "SET LOCAL "

private def configSql : ConfigValue → String
  | .text s => quoteText s | .integer n => toString n | .numeric n => n

private def gucFieldSql : ZoneIntervalField → String
  | .year => "YEAR" | .month => "MONTH" | .day => "DAY" | .hour => "HOUR" | .minute => "MINUTE" | .second => "SECOND"

private def gucZoneSql : GucZone → String
  | .defaultZone => "DEFAULT" | .localZone => "LOCAL" | .value v => configSql v
  | .interval s precision fields trailing =>
    let prec := fun (n : Option Nat) => (n.map (fun p => paren (toString p))).getD ""
    "INTERVAL" ++ prec precision ++ " " ++ quoteText s ++ (fields.map (fun (a,b) =>
      " " ++ gucFieldSql a ++ (b.map (fun f => " TO " ++ gucFieldSql f)).getD "")).getD "" ++ prec trailing

private def gucSql : GucCommand → String
  | .show n => "SHOW " ++ quoteName n | .reset n => "RESET " ++ quoteName n
  | .showAll => "SHOW ALL" | .resetAll => "RESET ALL"
  | .set scope n value => gucScopeSql scope ++ quoteName n ++ " TO " ++ (value.map quoteText).getD "DEFAULT"
  | .readPath sh path => (if sh then "SHOW " else "RESET ") ++ String.intercalate "." (path.map quoteName)
  | .assign scope path input => gucScopeSql scope ++ String.intercalate "." (path.map quoteName) ++
      (match input with
       | .fromCurrent => " FROM CURRENT"
       | .defaultValue => " TO DEFAULT"
       | .values vs => " TO " ++ comma (vs.map configSql))
  | .special scope op =>
    let cmd := match op with
      | .timeZone z => "TIME ZONE " ++ gucZoneSql z | .catalog n => "CATALOG " ++ quoteText n
      | .schema n => "SCHEMA " ++ quoteText n | .names n => "NAMES " ++ (n.map quoteText).getD "DEFAULT"
      | .role n => "ROLE " ++ quoteText n | .authorization n => "SESSION AUTHORIZATION " ++ (n.map quoteText).getD "DEFAULT"
      | .xmlOption d => "XML OPTION " ++ (if d then "DOCUMENT" else "CONTENT")
      | .snapshot n => "TRANSACTION SNAPSHOT " ++ quoteText n
      | .transaction defaults modes => (if defaults then "SESSION CHARACTERISTICS AS TRANSACTION " else "TRANSACTION ") ++
          comma (modes.map TransactionMode.sql)
    gucScopeSql scope ++ cmd

private def persistentSql : PersistentEdit → String
  | .set n v => " SET " ++ quoteName n ++ " TO " ++ (v.map quoteText).getD "DEFAULT"
  | .fromCurrent n => " SET " ++ quoteName n ++ " FROM CURRENT"
  | .reset n => " RESET " ++ quoteName n
  | .resetAll => " RESET ALL"
  | .configuration command => " " ++ gucSql command

def DatabaseDDL.sql (cmd : DatabaseDDL) : String :=
  let name := quoteName cmd.name
  let opts := fun (os : List DatabaseOption) => String.join (os.map (fun opt => " " ++ match opt with
    | .argument key v => quoteName key ++ " " ++ (match v with
      | .text x => quoteText x | .numeric x => x | .defaultValue => "DEFAULT")
    | .owner r => "OWNER " ++ roleSql r | .template n => "TEMPLATE " ++ quoteName n
    | .connectionLimit n => "CONNECTION LIMIT " ++ toString n
    | .isTemplate b => "IS_TEMPLATE " ++ (if b then "TRUE" else "FALSE")
    | .allowConnections b => "ALLOW_CONNECTIONS " ++ (if b then "TRUE" else "FALSE")))
  match cmd.edit with
  | .create os => "CREATE DATABASE " ++ name ++ opts os
  | .alter os => "ALTER DATABASE " ++ name ++ opts os
  | .move dest => "ALTER DATABASE " ++ name ++ " SET TABLESPACE " ++ quoteName dest
  | .refreshVersion => "ALTER DATABASE " ++ name ++ " REFRESH COLLATION VERSION"
  | .settings edit => "ALTER DATABASE " ++ name ++ persistentSql edit
  | .owner r => "ALTER DATABASE " ++ name ++ " OWNER TO " ++ roleSql r
  | .rename newName => "ALTER DATABASE " ++ name ++ " RENAME TO " ++ quoteName newName
  | .drop cond force => "DROP DATABASE " ++ (if cond then "IF EXISTS " else "") ++ name ++ (if force then " WITH (FORCE)" else "")

private def roleAttributeSql : RoleAttribute → String
  | .flag f b => (if b then "" else "NO") ++ f.label
  | .password style v =>
    (match style with | .plain => "" | .encrypted => "ENCRYPTED " | .unencrypted => "UNENCRYPTED ") ++
      "PASSWORD " ++ (v.map quoteText).getD "NULL"
  | .connectionLimit n => "CONNECTION LIMIT " ++ toString n
  | .validUntil value => "VALID UNTIL " ++ quoteText value
  | .sysid n => "SYSID " ++ toString n
  | .members kind refs =>
    (match kind with | .role => "ROLE " | .user => "USER " | .admin => "ADMIN " | .inRole => "IN ROLE " | .inGroup => "IN GROUP ") ++
      comma (refs.map roleSql)
  | .unknown n => quoteName n

def RoleDDL.sql (cmd : RoleDDL) : String :=
  let alias := match cmd.alias with | .role => "ROLE " | .user => "USER " | .group => "GROUP "
  let opts := fun (o : RoleOptions) => String.join (o.map fun (flag,on) => " " ++ (if on then "" else "NO") ++ flag.label)
  match cmd.edit with
  | .declaration create target attrs =>
    (if create then "CREATE " else "ALTER ") ++ alias ++ roleSql target ++
      String.join (attrs.map (fun a => " " ++ roleAttributeSql a))
  | .dropList refs g => "DROP " ++ alias ++ (if g then "IF EXISTS " else "") ++ comma (refs.map roleSql)
  | .renameSpec old newName => "ALTER " ++ alias ++ roleSql old ++ " RENAME TO " ++ roleSql newName
  | .settings c =>
    let head := "ALTER " ++ alias ++ (c.target.map roleSql).getD "ALL" ++
      (c.database.map fun db => " IN DATABASE " ++ quoteName db).getD ""
    head ++ persistentSql c.edit
  | .groupMembers target add members =>
    "ALTER GROUP " ++ roleSql target ++ (if add then " ADD USER " else " DROP USER ") ++ comma (members.map roleSql)
  | .membership m => membershipSql m
  | .membershipList m =>
    let targets := comma (m.targets.map fun t => quoteName t.name ++
      (if t.columns.isEmpty then "" else paren (comma (t.columns.map quoteName))))
    let members := comma (m.members.map roleSql)
    let grantor := (m.grantor.map (fun r => " GRANTED BY " ++ roleSql r)).getD ""
    match m.options with
    | .grant opts => "GRANT " ++ targets ++ " TO " ++ members ++ (if opts.isEmpty then "" else
        " WITH " ++ comma (opts.map fun (n,b) => quoteName n ++ (if b then " TRUE" else " FALSE"))) ++ grantor
    | .revoke flag cascade => "REVOKE " ++ (flag.map (fun f => quoteName f ++ " OPTION FOR ")).getD "" ++
        targets ++ " FROM " ++ members ++ grantor ++ (if cascade then " CASCADE" else "")
  | .create name flags => "CREATE " ++ alias ++ quoteName name ++ opts flags
  | .alter target flags => "ALTER " ++ alias ++ roleSql target ++ opts flags
  | .rename name newName => "ALTER " ++ alias ++ quoteName name ++ " RENAME TO " ++ quoteName newName
  | .drop name conditional => "DROP " ++ alias ++ (if conditional then "IF EXISTS " else "") ++ quoteName name

def EnumDDL.sql (cmd : EnumDDL) : String :=
  let ref := String.intercalate "." ((cmd.database.toList ++ cmd.schema.toList ++ [cmd.name]).map quoteName)
  match cmd.edit with
  | .create labels => "CREATE TYPE " ++ ref ++ " AS ENUM (" ++ String.intercalate ", " (labels.map quoteText) ++ ")"
  | .rename old new => "ALTER TYPE " ++ ref ++ " RENAME VALUE " ++ quoteText old ++ " TO " ++ quoteText new
  | .add label cond placement =>
    "ALTER TYPE " ++ ref ++ " ADD VALUE " ++ (if cond then "IF NOT EXISTS " else "") ++ quoteText label ++
      match placement with
      | none => ""
      | some (.before v) => " BEFORE " ++ quoteText v
      | some (.after v) => " AFTER " ++ quoteText v

private def windowClausesSql (window : RowNumberWindow) : List String :=
  let key (k : WindowColumn) := String.intercalate "." ((k.schema.toList ++ k.qualifier.toList ++ [k.name]).map quoteName)
  let sort (s : WindowSort) := key s.column ++ (if s.descending then " DESC" else "") ++
    (match s.nullsFirst with | none => "" | some true => " NULLS FIRST" | some false => " NULLS LAST")
  (if window.partitionBy.isEmpty then [] else ["PARTITION BY " ++ comma (window.partitionBy.map key)]) ++
    (if window.orderBy.isEmpty then [] else ["ORDER BY " ++ comma (window.orderBy.map sort)])

def RowNumberWindow.toSql (window : RowNumberWindow) : String :=
  (if window.qualified then "pg_catalog." else "") ++ "row_number() OVER " ++ paren (String.intercalate " " (windowClausesSql window))

private def frameBoundSql (b : FrameBound) (operand : String) :=
  match b with
  | .currentRow => "CURRENT ROW" | .unboundedPreceding => "UNBOUNDED PRECEDING"
  | .unboundedFollowing => "UNBOUNDED FOLLOWING"
  | .preceding => paren operand ++ " PRECEDING" | .following => paren operand ++ " FOLLOWING"

private def windowFrameSql (f : WindowFrame) (args : List String) :=
  let part := frameBoundSql f.start (args.headD "")
  (match f.mode with | .range => "RANGE " | .rows => "ROWS " | .groups => "GROUPS ") ++
  (match f.finish with | none => part | some b => "BETWEEN " ++ part ++ " AND " ++ frameBoundSql b (args[if f.start.offset then 1 else 0]?.getD "")) ++
  (match f.exclude with
    | none => "" | some .currentRow => " EXCLUDE CURRENT ROW" | some .group => " EXCLUDE GROUP"
    | some .ties => " EXCLUDE TIES" | some .noOthers => " EXCLUDE NO OTHERS")

def ExpressionOperator.toSql (op : ExpressionOperator) : String :=
  if op.decorated then "OPERATOR(" ++ String.intercalate "." (op.qualifiers.map quoteName ++ [op.symbol]) ++ ")"
  else op.symbol

def SortDirection.toSql : SortDirection → String
  | .basic descending => if descending then " DESC" else " ASC"
  | .usingOperator op => " USING " ++ op.toSql

private def specificationSql (s : WindowSpecification) (args : List String) :=
  let parts := args.take s.partitionCount
  let rest := args.drop s.partitionCount
  let orders := s.ordering.zipWith (fun o e => e ++ o.direction.toSql ++
    (o.nullsFirst.map (fun first => if first then " NULLS FIRST" else " NULLS LAST")).getD "") rest
  let clauses := (s.inherited.map quoteName).toList ++
    (if parts.isEmpty then [] else ["PARTITION BY " ++ comma parts]) ++
    (if orders.isEmpty then [] else ["ORDER BY " ++ comma orders]) ++
    (s.frame.map (fun f => windowFrameSql f (rest.drop s.ordering.length))).toList
  paren (String.intercalate " " clauses)

def namedWindowsSql : List NamedWindow → List String → List String
  | [], _ => []
  | d :: ds, args => (quoteName d.name ++ " AS " ++ specificationSql d.specification args) ::
      namedWindowsSql ds (args.drop d.specification.arity)

private def windowApplicationSql (w : WindowApplication) (args : List String) :=
  let value := match w.function with
    | .aggregate _ distinct => (if distinct then "DISTINCT " else "") ++ args.headD ""
    | .countStar => "*" | _ => ""
  let predicate := if w.filtered then " FILTER (WHERE " ++ (args[w.function.argCount]?.getD "") ++ ")" else ""
  let rest := args.drop (w.function.argCount + (if w.filtered then 1 else 0))
  let clauses := windowClausesSql w.window ++ (w.frame.map fun f => windowFrameSql f rest).toList
  (if w.window.qualified then "pg_catalog." else "") ++ w.function.label ++ paren value ++ predicate ++
    " OVER " ++ paren (String.intercalate " " clauses)

def lockingClauseSql (clause : LockingClause) : String :=
  "FOR " ++ (match clause.strength with
    | .update => "UPDATE" | .noKeyUpdate => "NO KEY UPDATE"
    | .share => "SHARE" | .keyShare => "KEY SHARE") ++
  (if clause.targets.isEmpty then "" else " OF " ++ comma (clause.targets.map quoteName)) ++
  (match clause.waitPolicy with
    | .block => "" | .nowait => " NOWAIT" | .skipLocked => " SKIP LOCKED")

def lockingSql (clauses : List LockingClause) : String :=
  String.join (clauses.map fun clause => " " ++ lockingClauseSql clause)

def IntervalFields.toSql : IntervalFields → String
  | .year => "YEAR" | .month => "MONTH" | .day => "DAY"
  | .hour => "HOUR" | .minute => "MINUTE" | .second => "SECOND"
  | .yearToMonth => "YEAR TO MONTH" | .dayToHour => "DAY TO HOUR"
  | .dayToMinute => "DAY TO MINUTE" | .dayToSecond => "DAY TO SECOND"
  | .hourToMinute => "HOUR TO MINUTE" | .hourToSecond => "HOUR TO SECOND"
  | .minuteToSecond => "MINUTE TO SECOND"

/-- Render lexical argument order exactly. The checked boundary rejects a
malformed argument count before this total printer is used for a certificate. -/
def substringSql (form : SubstringForm) (args : List String) : String :=
  "SUBSTRING(" ++ (match form, args with
    | .from, [subject, start] => subject ++ " FROM " ++ start
    | .forOnly, [subject, count] => subject ++ " FOR " ++ count
    | .fromFor, [subject, start, count] => subject ++ " FROM " ++ start ++ " FOR " ++ count
    | .forFrom, [subject, count, start] => subject ++ " FOR " ++ count ++ " FROM " ++ start
    | .similar, [subject, pattern, escape] => subject ++ " SIMILAR " ++ pattern ++ " ESCAPE " ++ escape
    | _, _ => comma args) ++ ")"

private def temporalPrecisionSql (p : Option Nat) : String :=
  (p.map fun n => "(" ++ toString n ++ ")").getD ""

def ContextValue.toSql : ContextValue → String
  | .currentDate => "CURRENT_DATE"
  | .currentTime p => "CURRENT_TIME" ++ temporalPrecisionSql p
  | .currentTimestamp p => "CURRENT_TIMESTAMP" ++ temporalPrecisionSql p
  | .localTime p => "LOCALTIME" ++ temporalPrecisionSql p
  | .localTimestamp p => "LOCALTIMESTAMP" ++ temporalPrecisionSql p
  | .currentSchema => "CURRENT_SCHEMA" | .currentCatalog => "CURRENT_CATALOG"
  | .currentUser => "CURRENT_USER" | .user => "USER" | .currentRole => "CURRENT_ROLE"
  | .sessionUser => "SESSION_USER" | .systemUser => "SYSTEM_USER"

/-- Modifiers belong to the scalar element declaration. Array brackets follow
the complete declaration, including any time-zone qualifier. -/
private def TypeName.withModifierSql (typeName : TypeName) (suffix : String) : String :=
  match typeName with
  | .bit => "BIT" ++ suffix | .varbit => "BIT VARYING" ++ suffix
  | .named schema id => String.intercalate "." ((schema.toList ++ [id]).map quoteName) ++ suffix
  | .array element => element.withModifierSql suffix ++ "[]"
  | .declaredArray element keyword bounds => element.withModifierSql suffix ++
      (if keyword then " ARRAY" else "") ++ String.join (bounds.map fun b => "[" ++ (b.map toString).getD "" ++ "]")
  | .smallInt => "SMALLINT" ++ suffix | .int => "INTEGER" ++ suffix
  | .bigInt => "BIGINT" ++ suffix | .text => "TEXT" ++ suffix
  | .name => "NAME" ++ suffix
  | .varchar => "VARCHAR" ++ suffix | .char => "CHAR" ++ suffix
  | .bool => "BOOLEAN" ++ suffix | .real => "REAL" ++ suffix
  | .doublePrecision => "DOUBLE PRECISION" ++ suffix | .numeric => "NUMERIC" ++ suffix
  | .negativeScaleNumeric precision magnitude => "NUMERIC(" ++ toString precision ++ ", -" ++ toString magnitude ++ ")"
  | .date => "DATE" ++ suffix | .time => "TIME" ++ suffix
  | .timeTZ => "TIME" ++ suffix ++ " WITH TIME ZONE"
  | .timestamp => "TIMESTAMP" ++ suffix
  | .timestampTZ => "TIMESTAMP" ++ suffix ++ " WITH TIME ZONE"
  | .interval => "INTERVAL" ++ suffix | .uuid => "UUID" ++ suffix
  | .intervalRange fields => "INTERVAL " ++ fields.toSql ++ suffix
  | .json => "JSON" ++ suffix | .jsonb => "JSONB" ++ suffix | .bytea => "BYTEA" ++ suffix

def TypeName.toSql (typeName : TypeName) (modifiers : List Nat) : String :=
  typeName.withModifierSql (if modifiers.isEmpty then "" else paren (comma (modifiers.map toString)))

def DataType.toSql (type : DataType) : String :=
  type.name.toSql type.modifiers
def cteMaterializationSql (materialized : Option Bool) : String :=
  (materialized.map fun v => if v then "MATERIALIZED " else "NOT MATERIALIZED ").getD ""

private def cycleConstantSql : CycleConstant → String
  | .null => "NULL"
  | .literal (.int n) => toString n
  | .literal (.bool b) => if b then "TRUE" else "FALSE"
  | .literal (.text value) => quoteText value
  | .decimal value => value
  | .bitString hex digits => (if hex then "X" else "B") ++ quoteText digits
  | .typed ⟨.intervalRange fields,mods⟩ value =>
    "INTERVAL " ++ quoteText value ++ " " ++ fields.toSql ++
      (mods.head?.map (fun n => "(" ++ toString n ++ ")")).getD ""
  | .typed type value => type.toSql ++ " " ++ quoteText value

private def cteTraversalSql (opts : CTEOptions) : String :=
  (opts.search.map fun s => (if s.depthFirst then " SEARCH DEPTH" else " SEARCH BREADTH") ++
    " FIRST BY " ++ comma (s.keys.map quoteName) ++ " SET " ++ quoteName s.sequenceName).getD "" ++
  (opts.cycle.map fun c => " CYCLE " ++ comma (c.keys.map quoteName) ++ " SET " ++ quoteName c.mark ++
    (c.values.map fun (a,b) => " TO " ++ cycleConstantSql a ++ " DEFAULT " ++ cycleConstantSql b).getD "" ++
    " USING " ++ quoteName c.path).getD ""

private def alterObjectSql (cmd : AlterObject) : String := Id.run do
  let target := match cmd.target with
    | .relation k t guarded =>
      let ref := refSql ⟨t.name,t.schema,t.database⟩
      k.sql ++ (if guarded then " IF EXISTS " else " ") ++ (if t.inheritance == .only then "ONLY " else "") ++ ref ++
        (if t.inheritance == .explicitDescendants then " *" else "")
    | .routine k f =>
      let head := match k with | .function => "FUNCTION " | .procedure => "PROCEDURE " | .routine => "ROUTINE "
      head ++ String.intercalate "." ((f.schema.toList ++ [f.name]).map quoteName) ++
        (f.arguments.map (fun args => paren (comma (args.map DataType.toSql)))).getD ""
    | .trigger n r => "TRIGGER " ++ quoteName n ++ " ON " ++ refSql r
  return "ALTER " ++ target ++ match cmd.action with
    | .setSchema ns => " SET SCHEMA " ++ quoteName ns
    | .extensionDependency remove ext => (if remove then " NO" else "") ++ " DEPENDS ON EXTENSION " ++ quoteName ext

private def routineOptionSql : RoutineProperty → String
  | .volatility v => " " ++ v.toUpper
  | .strict b => if b then " STRICT" else " CALLED ON NULL INPUT"
  | .security b => if b then " SECURITY DEFINER" else " SECURITY INVOKER"
  | .leakproof b => if b then " LEAKPROOF" else " NOT LEAKPROOF"
  | .parallelSafety v => " PARALLEL " ++ quoteName v
  | .cost n => " COST " ++ n | .rows n => " ROWS " ++ n
  | .support f => " SUPPORT " ++ refSql f
  | .config edit => persistentSql edit

private def routinePropertySql (c : AlterRoutineProperties) : String := Id.run do
  let head := match c.kind with | .function => "FUNCTION " | .procedure => "PROCEDURE " | .routine => "ROUTINE "
  let f := c.identity
  let target := String.intercalate "." ((f.schema.toList ++ [f.name]).map quoteName) ++
    (f.arguments.map (fun args => paren (comma (args.map DataType.toSql)))).getD ""
  return "ALTER " ++ head ++ target ++ String.join (c.properties.map routineOptionSql)

private def binSql : BinOp → String
  | .eq => "=" | .ne => "<>" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="
  | .and => "AND" | .or => "OR" | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%"
private def xmlFieldsSql (names : List (Option Name)) (args : List String) :=
  (names.zip args).map fun (name,value) => value ++ (name.map (fun n => " AS " ++ quoteName n)).getD ""

private def objectTypeSql (t : ObjectTypeName) (modified : Option String := none) : String :=
  (if t.setOf then "SETOF " else "") ++ modified.getD t.base.toSql ++ (if t.arrayKeyword then " ARRAY" else "") ++
    String.join (t.bounds.map (fun size => "[" ++ (size.map toString).getD "" ++ "]"))

private def writtenObjectTypeSql (t : ObjectTypeName) (modifiers : List String) : String :=
  if modifiers.isEmpty then objectTypeSql t else
    objectTypeSql t (some (t.base.name.withModifierSql (paren (comma modifiers))))


private def jsonFormatSql : JsonFormat → String
  | .omitted => "" | .json none => " FORMAT JSON"
  | .json (some encoding) => " FORMAT JSON ENCODING " ++ quoteName encoding

private def returningTypeSql (r : JsonReturning) (args : List String) : String :=
  match r.written with
  | none => r.type.toSql
  | some (t,n) => writtenObjectTypeSql t (args.drop (args.length-n))

/-- PostgreSQL b_expr and c_expr permit DEFAULT only inside a parenthesized a_expr. -/
private def restrictedOperand (text : String) := if text == "DEFAULT" then paren text else text

private def jsonFieldsSql : List (JsonPairNotation × JsonFormat) → List String → List String
  | (separator,format) :: pairs,key :: value :: args =>
    (restrictedOperand key ++ (if separator == .colon then " : " else " VALUE ") ++ value ++ jsonFormatSql format) :: jsonFieldsSql pairs args
  | _,_ => []

def jsonConstructorSql (form : JsonConstructor) (args : List String) : String := Id.run do
  let (items,absent,keys,result) := match form with
    | .object pairs nulls keys result => (jsonFieldsSql pairs args,nulls,keys,result)
    | .array formats nulls result =>
      ((args.zip formats).map (fun (arg,f) => arg ++ jsonFormatSql f),nulls,JsonKeyClause.omitted,result)
  let onNull := (absent.map (fun n => if n then "ABSENT ON NULL" else "NULL ON NULL")).toList
  let unique := match keys with
    | .omitted => []
    | .explicit yes noise => [(if yes then "WITH UNIQUE" else "WITHOUT UNIQUE") ++ (if noise then " KEYS" else "")]
  let returning := (result.map (fun r => "RETURNING " ++ returningTypeSql r args ++ jsonFormatSql r.format)).toList
  let contents := (if items.isEmpty then [] else [comma items]) ++ onNull ++ unique ++ returning
  return form.label.toUpper ++ paren (String.intercalate " " contents)

private def xmlPassingSql : Option XmlPassing → String
  | none => "" | some .byRef => " BY REF" | some .byValue => " BY VALUE"

def xmlFormSql (form : XmlForm) (args : List String) : String :=
  let kind := fun doc => if doc then "DOCUMENT " else "CONTENT "
  let body := match form,args with
    | .existsPath before afterDoc,[path,doc] =>
      paren path ++ " PASSING" ++ xmlPassingSql before ++ " " ++ paren doc ++ xmlPassingSql afterDoc
    | .parse doc space,[arg] => kind doc ++ arg ++ (space.map (fun x => if x then " PRESERVE WHITESPACE" else " STRIP WHITESPACE")).getD ""
    | .serialize doc target indent,[arg] => kind doc ++ arg ++ " AS " ++ target.toSql ++
        (indent.map (fun x => if x then " INDENT" else " NO INDENT")).getD ""
    | .modifiedSerialize doc target _ indent,arg :: mods =>
        kind doc ++ arg ++ " AS " ++ writtenObjectTypeSql target mods ++
        (indent.map (fun x => if x then " INDENT" else " NO INDENT")).getD ""
    | .element tag attrs _,values =>
      let fields := if attrs.isEmpty then [] else ["XMLATTRIBUTES" ++ paren (comma (xmlFieldsSql attrs values))]
      comma (("NAME " ++ quoteName tag) :: fields ++ values.drop attrs.length)
    | .forest names,values => comma (xmlFieldsSql names values)
    | .concat _,values => comma values
    | .pi tag _,values => comma (("NAME " ++ quoteName tag) :: values)
    | .root _ standalone,value :: version =>
      comma ([value,"VERSION " ++ version.headD "NO VALUE"] ++ (match standalone with
        | .omitted => [] | .yes => ["STANDALONE YES"] | .no => ["STANDALONE NO"] | .noValue => ["STANDALONE NO VALUE"]))
    | _,values => comma values
  form.label.toUpper ++ paren body

private def xmlColumnOptionsSql : List XmlColumnOption → List String → String
  | [], _ => ""
  | opt :: rest, values =>
    (match opt with
      | .path => " PATH " ++ paren (values.headD "")
      | .defaultValue => " DEFAULT " ++ paren (values.headD "")
      | .nullAllowed => " NULL" | .notNull => " NOT NULL") ++
    xmlColumnOptionsSql rest (if opt.hasOperand then values.drop 1 else values)

private def xmlTableColumnsSql : List XmlTableColumn → List String → List String
  | [],_ => []
  | .ordinality n :: rest, values => (quoteName n ++ " FOR ORDINALITY") :: xmlTableColumnsSql rest values
  | col@(.value n t opts) :: rest, values =>
    (quoteName n ++ " " ++ t.toSql ++ xmlColumnOptionsSql opts values) :: xmlTableColumnsSql rest (values.drop col.arity)

  | col@(.modified n t count opts) :: rest, values =>
    let written := writtenObjectTypeSql t (values.take count)
    (quoteName n ++ " " ++ written ++ xmlColumnOptionsSql opts (values.drop count)) ::
      xmlTableColumnsSql rest (values.drop col.arity)

def xmlTableSql (spec : XmlTableSpec) (args : List String) (alias : Option Name) (columns : List Name)
    (lateral : Bool) : String :=
  let namespaces := spec.namespaces.zipWith (fun name value => match name with
    | some n => paren value ++ " AS " ++ quoteName n | none => "DEFAULT " ++ paren value) args
  let rowArgs := args.drop namespaces.length
  (if lateral then "LATERAL " else "") ++ "XMLTABLE" ++ paren (
    (if namespaces.isEmpty then "" else "XMLNAMESPACES" ++ paren (comma namespaces) ++ ", ") ++
    paren (rowArgs.headD "") ++ " PASSING" ++ xmlPassingSql spec.beforeDoc ++ " " ++
    paren (rowArgs[1]?.getD "") ++ xmlPassingSql spec.afterDoc ++ " COLUMNS " ++
    comma (xmlTableColumnsSql spec.columns (rowArgs.drop 2))) ++
    (alias.map (fun n => " AS " ++ quoteName n)).getD "" ++ (if columns.isEmpty then "" else nameList columns)

private def aggregateOrderingSql (cs : List WindowSortClause) (es : List String) :=
  if cs.isEmpty then "" else " ORDER BY " ++ comma (cs.zipWith (fun s e => e ++ s.direction.toSql ++
    (s.nullsFirst.map (fun first => if first then " NULLS FIRST" else " NULLS LAST")).getD "") es)

private def groupingSql (kind : GroupingForm) (es : List String) := match kind with
  | .empty => "()" | .tuple => paren (comma es)
  | .all => "ALL " ++ comma es | .distinct => "DISTINCT " ++ comma es
  | .cube => "CUBE" ++ paren (comma es) | .rollup => "ROLLUP" ++ paren (comma es)
  | .sets => "GROUPING SETS " ++ paren (comma es)

private def jsonAggregateSql (form : JsonAggregateForm) (args : List String) :=
  let (name,entry,nulls,keys,out) : String × String × Option Bool × JsonKeyClause × Option JsonReturning := match form with
    | .array input order n ret => ("JSON_ARRAYAGG",args.headD "" ++ jsonFormatSql input ++ aggregateOrderingSql order args.tail,n,.omitted,ret)
    | .object sep input n keys ret => ("JSON_OBJECTAGG",(jsonFieldsSql [(sep,input)] args).headD "",n,keys,ret)
  let nulls := (nulls.map (fun (b : Bool) => if b then " ABSENT ON NULL" else " NULL ON NULL")).getD ""
  let unique := match keys with
    | .omitted => ""
    | .explicit b noise => (if b then " WITH UNIQUE" else " WITHOUT UNIQUE") ++ (if noise then " KEYS" else "")
  let output := (out.map (fun (r : JsonReturning) => " RETURNING " ++ returningTypeSql r args ++ jsonFormatSql r.format)).getD ""
  name ++ paren (entry ++ nulls ++ unique ++ output)

def ArrayQuantifier.toSql : ArrayQuantifier → String
  | .any => "ANY" | .some => "SOME" | .all => "ALL"

private def resultColumnsSql : List FunctionResultColumn → List String → List String
  | [], _ => []
  | c :: cs, args =>
    let t := writtenObjectTypeSql c.type (args.take c.modifierCount)
    let coll := (c.collation.map (fun n => " COLLATE " ++ String.intercalate "." (n.map quoteName))).getD ""
    (quoteName c.name ++ " " ++ t ++ coll) :: resultColumnsSql cs (args.drop c.modifierCount)


def pgScalarSql (form : PgScalarForm) (args : List String) : String :=
  let neg := fun (enabled : Bool) => if enabled then " NOT" else ""
  if let .grouping k _ := form then groupingSql k args
  else if let .jsonAggregate a := form then jsonAggregateSql a args
  else if let .withinGroup order := form then args.headD "" ++ " WITHIN GROUP " ++ paren ((aggregateOrderingSql order args.tail).trimAsciiStart.toString)
  else if let .quantifiedCall style ns labels order := form then
    let values := labels.zipWith (fun label value => match label with
      | some (n,.arrow) => quoteName n ++ " => " ++ value
      | some (n,.assignment) => quoteName n ++ " := " ++ value
      | none => value) args
    let written := match style with
      | .star => "*" | .all => "ALL " ++ comma values | .distinct => "DISTINCT " ++ comma values
      | .variadic => comma (values.dropLast ++ ["VARIADIC " ++ values.getLastD ""])
    String.intercalate "." (ns.map quoteName) ++ paren (written ++ aggregateOrderingSql order (args.drop labels.length))
  else if let .recordStar ns := form then String.intercalate "." (ns.map quoteName) ++ ".*"
  else if let .orderedCall ns written sorts := form then
    let n := written.length
    let values := (List.zip written (args.take n)).map fun (label, value) => match label with
      | some (name,.arrow) => quoteName name ++ " => " ++ value
      | some (name,.assignment) => quoteName name ++ " := " ++ value
      | none => value
    String.intercalate "." (ns.map quoteName) ++ paren (comma values ++ aggregateOrderingSql sorts (args.drop n))
  else if let .groupingValue _ := form then "GROUPING" ++ paren (comma args)
  else if let .modifiedCast target _ := form then
    "CAST(" ++ args.headD "" ++ " AS " ++ writtenObjectTypeSql target args.tail ++ ")"
  else if let .modifiedTypeLiteral head _ literal := form then
    head.withModifierSql (paren (comma args)) ++ " " ++ quoteText literal
  else if let .treat target := form then "TREAT(" ++ args.headD "" ++ " AS " ++ objectTypeSql target ++ ")"
  else if let .modifiedTreat target _ := form then
    "TREAT(" ++ args.headD "" ++ " AS " ++ writtenObjectTypeSql target args.tail ++ ")"
  else if form == .expressionStar then paren (args.headD "") ++ ".*"
  else if let .jsonArrayQuery format output := form then
    let query := ((args.headD "").drop 1).dropEnd 1
    "JSON_ARRAY(" ++ query.toString ++ jsonFormatSql format ++
      (output.map (fun r => " RETURNING " ++ returningTypeSql r args ++ jsonFormatSql r.format)).getD "" ++ ")"
  else if let .jsonConstruct j := form then jsonConstructorSql j args
  else if let .xml x := form then xmlFormSql x args
  else if form == .position then "POSITION" ++ paren (paren (args.headD "") ++ " IN " ++ paren (args[1]?.getD ""))
  else if let .overlay count := form then "OVERLAY" ++ paren (args.headD "" ++ " PLACING " ++
    args[1]?.getD "" ++ " FROM " ++ args[2]?.getD "" ++ (if count then " FOR " ++ args[3]?.getD "" else ""))
  else if let .normalize f := form then "NORMALIZE" ++ paren (args.headD "" ++ (f.map (fun v => ", " ++ v.keyword)).getD "")
  else if form == .collationFor then "COLLATION FOR " ++ paren (args.headD "")
  else if let .bitLiteral hex digits := form then (if hex then "X" else "B") ++ quoteText digits
  else paren (match form,args with
    | .quantifiedOperator op quantifier subquery,[l,r] =>
      l ++ " " ++ op.toSql ++ " " ++ quantifier.toSql ++ " " ++ (if subquery then r else paren r)
    | .operatorCall op true,[e] => op.toSql ++ " " ++ e
    | .operatorCall op false,[l,r] => l ++ " " ++ op.toSql ++ " " ++ r
    | .booleanTest value n,[a] =>
      a ++ " IS" ++ neg n ++ " " ++ (match value with | some true => "TRUE" | some false => "FALSE" | none => "UNKNOWN")
    | .appliedWindow (.reference n), call :: _ => call ++ " OVER " ++ quoteName n
    | .appliedWindow (.inline spec), call :: args => call ++ " OVER " ++ specificationSql spec args
    | .windowed w,values => windowApplicationSql w values
    | .document n,[a] => a ++ " IS" ++ neg n ++ " DOCUMENT"
    | .normalized form n,[a] =>
      a ++ " IS" ++ neg n ++ (form.map (fun f => " " ++ f.keyword)).getD "" ++ " NORMALIZED"
    | .jsonTest kind keys n,[a] =>
      let shape := match kind with
        | .omitted => "" | .value => " VALUE" | .array => " ARRAY" | .object => " OBJECT" | .scalar => " SCALAR"
      let unique := match keys with
        | .omitted => ""
        | .explicit enabled noise => (if enabled then " WITH UNIQUE" else " WITHOUT UNIQUE") ++ (if noise then " KEYS" else "")
      a ++ " IS" ++ neg n ++ " JSON" ++ shape ++ unique
    | .symmetricBetween n,[a,lo,hi] => a ++ neg n ++ " BETWEEN SYMMETRIC " ++ restrictedOperand lo ++ " AND " ++ hi
    | .escapedLike insensitive n,[a,p,e] => a ++ neg n ++ (if insensitive then " ILIKE " else " LIKE ") ++ p ++ " ESCAPE " ++ e
    | .similar false n,[a,p] => a ++ neg n ++ " SIMILAR TO " ++ p
    | .similar true n,[a,p,e] => a ++ neg n ++ " SIMILAR TO " ++ p ++ " ESCAPE " ++ e
    | .atTimeZone,[a,z] => a ++ " AT TIME ZONE " ++ z
    | .exponent,[a,b] => a ++ " ^ " ++ b
    | .complement,[a] => "~ " ++ a | .absolute,[a] => "@ " ++ a
    | .squareRoot,[a] => "|/ " ++ a | .cubeRoot,[a] => "||/ " ++ a
    | .periodOverlaps,[a,b,c,d] => "ROW" ++ paren (comma [a,b]) ++ " OVERLAPS ROW" ++ paren (comma [c,d])
    | _,_ => comma args)



def functionTableSql (s : FunctionTable) (calls : List String) :=
  let (items,outer) := (s.operands calls).getD ([],[])
  let members := items.zipWith (fun (fn,mods) (cols : List FunctionResultColumn) => fn ++
    (if cols.isEmpty then "" else " AS " ++ paren (comma (resultColumnsSql cols mods)))) s.descriptors
  (if s.lateral then "LATERAL " else "") ++
    (if s.rowsFrom then "ROWS FROM " ++ paren (comma members) else calls.headD "") ++
    (if s.ordinality then " WITH ORDINALITY" else "") ++
    (s.alias.map (fun n => " AS " ++ quoteName n)).getD "" ++
    (if s.aliases.isEmpty then "" else " " ++ nameList s.aliases) ++
    (if s.outerDescriptor.isEmpty then "" else (if s.alias.isNone then " AS " else " ") ++
      paren (comma (resultColumnsSql s.outerDescriptor outer)))

def ComparisonOp.toSql : ComparisonOp → String
  | .eq => "=" | .ne => "<>" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="


def regexOperatorSql (insensitive negated : Bool) : String :=
  (if negated then "!~" else "~") ++ (if insensitive then "*" else "")

def JsonAccessOp.toSql : JsonAccessOp → String
  | .field => "->" | .fieldText => "->>"
  | .path => "#>" | .pathText => "#>>"

def JsonExistenceOp.toSql : JsonExistenceOp → String
  | .key => "?" | .any => "?|" | .all => "?&"

private def aggregateSql : AggregateFn → String
  | .count => "COUNT" | .sum => "SUM" | .avg => "AVG" | .min => "MIN" | .max => "MAX"
private def joinSql : JoinKind → String
  | .inner => "INNER JOIN" | .left => "LEFT JOIN" | .right => "RIGHT JOIN"
  | .full => "FULL JOIN" | .cross => "CROSS JOIN"
private def setSql : SetOp → String
  | .union => "UNION" | .intersect => "INTERSECT" | .except => "EXCEPT"

/- The mutually recursive printer follows strict AST subterms. The size measures
below are used only to prove termination and are erased from executable code.
There is no fuel, truncation, or replacement SQL on any rendering branch.
The five recursion helpers expose equations for structural serialization proofs;
applications should prefer Expr.toSql, Query.toSql, or the checked render API. -/
mutual
  def exprSql (pg : Bool) (expr : Expr) : String :=
    match expr with
    | .literal (.int n) => toString n
    | .literal (.text s) => quoteText s
    | .literal (.bool b) => if b then "TRUE" else "FALSE"
    | .setToDefault => "DEFAULT"
    | .null => "NULL"
    | .contextValue value => value.toSql
    | .decimal raw => raw
    | .parameter (.numbered index) => "$" ++ toString index
    | .parameter (.anonymous index) => if pg then "$" ++ toString index else "?"
    | .column qualifier name schema => (schema.map (fun s => quoteName s ++ ".")).getD "" ++ (qualifier.map (fun q => quoteName q ++ ".")).getD "" ++ quoteName name
    | .binary op l r => paren (exprSql pg l ++ " " ++ binSql op ++ " " ++ exprSql pg r)
    | .concat left right => paren (exprSql pg left ++ " || " ++ exprSql pg right)
    | .quantifiedComparison op quantifier left right =>
        paren (exprSql pg left ++ " " ++ op.toSql ++ " " ++ quantifier.toSql ++
          paren (exprSql pg right))
    | .unary op arg => paren ((match op with | .pos => "+" | .neg => "-" | .not => "NOT ") ++ exprSql pg arg)
    | .rowNumber w => w.toSql
    | .countAll => "COUNT(*)"
    | .aggregate fn arg distinct => aggregateSql fn ++ paren ((if distinct then "DISTINCT " else "") ++ exprSql pg arg)
    | .fieldSelect arg name => paren (exprSql pg arg) ++ "." ++ quoteName name
    | .isNull arg negated => paren (exprSql pg arg ++ if negated then " IS NOT NULL" else " IS NULL")
    | .pattern arg pattern insensitive => paren (exprSql pg arg ++ (if insensitive then " ILIKE " else " LIKE ") ++ exprSql pg pattern)
    | .regex arg pattern insensitive negated =>
        paren (exprSql pg arg ++ " " ++ regexOperatorSql insensitive negated ++ " " ++ exprSql pg pattern)
    | .jsonAccess op arg key => paren (exprSql pg arg ++ " " ++ op.toSql ++ " " ++ exprSql pg key)
    | .jsonExistence op arg key => paren (exprSql pg arg ++ " " ++ op.toSql ++ " " ++ exprSql pg key)
    | .distinctFrom left right negated =>
        paren (exprSql pg left ++ (if negated then " IS NOT DISTINCT FROM " else " IS DISTINCT FROM ") ++ exprSql pg right)
    | .containment left right containedBy =>
        paren (exprSql pg left ++ (if containedBy then " <@ " else " @> ") ++ exprSql pg right)
    | .overlap left right => paren (exprSql pg left ++ " && " ++ exprSql pg right)
    | .extract field arg => "EXTRACT(" ++ quoteText field ++ " FROM " ++ exprSql pg arg ++ ")"
    | .substring form args => substringSql form
        (args.attach.map fun (arg : {v : Expr // v ∈ args}) =>
          have : sizeOf arg.val < sizeOf args := List.sizeOf_lt_of_mem arg.property
          exprSql pg arg.val)
    | .pgScalar form args => pgScalarSql form
        (args.attach.map fun (arg : {v : Expr // v ∈ args}) =>
          have : sizeOf arg.val < sizeOf args := List.sizeOf_lt_of_mem arg.property
          exprSql pg arg.val)
    | .cast arg type => "CAST(" ++ exprSql pg arg ++ " AS " ++ type.toSql ++ ")"
    | .collate arg name =>
        "(" ++ exprSql pg arg ++ " COLLATE " ++ String.intercalate "." (name.map quoteName) ++ ")"
    | .subscript base subscripts => paren (exprSql pg base) ++ String.join
        (subscripts.attach.map fun (subscript : {s : Subscript // s ∈ subscripts}) =>
          have : sizeOf subscript.val < sizeOf subscripts := List.sizeOf_lt_of_mem subscript.property
          subscriptSql pg subscript.val)
    | .array elements => "ARRAY[" ++ comma
        (elements.attach.map fun (element : {v : Expr // v ∈ elements}) =>
          have : sizeOf element.val < sizeOf elements := List.sizeOf_lt_of_mem element.property
          exprSql pg element.val) ++ "]"
    | .row elements => "ROW" ++ paren (comma
        (elements.attach.map fun (element : {v : Expr // v ∈ elements}) =>
          have : sizeOf element.val < sizeOf elements := List.sizeOf_lt_of_mem element.property
          exprSql pg element.val))
    | .call name args => String.intercalate "." (name.map quoteName) ++ paren (comma
        (args.attach.map fun (arg : {v : Expr // v ∈ args}) =>
          have : sizeOf arg.val < sizeOf args := List.sizeOf_lt_of_mem arg.property
          exprSql pg arg.val))
    | .namedCall name args => String.intercalate "." (name.map quoteName) ++ paren (comma
        (args.attach.map fun (arg : {v : CallArgument // v ∈ args}) =>
          have : sizeOf arg.val < sizeOf args := List.sizeOf_lt_of_mem arg.property
          callArgumentSql pg arg.val))
    | .coalesce args => "COALESCE" ++ paren (comma
        (args.attach.map fun (arg : {v : Expr // v ∈ args}) =>
          have : sizeOf arg.val < sizeOf args := List.sizeOf_lt_of_mem arg.property
          exprSql pg arg.val))
    | .greatest args => "GREATEST" ++ paren (comma
        (args.attach.map fun (arg : {v : Expr // v ∈ args}) =>
          have : sizeOf arg.val < sizeOf args := List.sizeOf_lt_of_mem arg.property
          exprSql pg arg.val))
    | .least args => "LEAST" ++ paren (comma
        (args.attach.map fun (arg : {v : Expr // v ∈ args}) =>
          have : sizeOf arg.val < sizeOf args := List.sizeOf_lt_of_mem arg.property
          exprSql pg arg.val))
    | .nullIf left right => "NULLIF(" ++ exprSql pg left ++ ", " ++ exprSql pg right ++ ")"
    | .caseExpr operand branches otherwise => paren ("CASE" ++
        (match _h : operand with | none => "" | some arg => " " ++ exprSql pg arg) ++
        String.join (branches.attach.map fun (branch : {b : Expr × Expr // b ∈ branches}) =>
          have : sizeOf branch.val < sizeOf branches := List.sizeOf_lt_of_mem branch.property
          have : sizeOf branch.val.1 < sizeOf branch.val := by cases branch.val; simp; omega
          have : sizeOf branch.val.2 < sizeOf branch.val := by cases branch.val; simp; omega
          " WHEN " ++ exprSql pg branch.val.1 ++ " THEN " ++ exprSql pg branch.val.2) ++
        (match _h : otherwise with | none => "" | some arg => " ELSE " ++ exprSql pg arg) ++ " END")
    | .filteredAggregate aggregate predicate => exprSql pg aggregate ++ " FILTER (WHERE " ++ exprSql pg predicate ++ ")"
    | .inList arg values => paren (exprSql pg arg ++ " IN " ++ paren (comma
        (values.attach.map fun (value : {v : Expr // v ∈ values}) =>
          have : sizeOf value.val < sizeOf values := List.sizeOf_lt_of_mem value.property
          exprSql pg value.val)))
    | .between arg lower upper negated => paren (exprSql pg arg ++
        (if negated then " NOT BETWEEN " else " BETWEEN ") ++ restrictedOperand (exprSql pg lower) ++ " AND " ++ exprSql pg upper)
    | .quantifiedQuery op quantifier arg query =>
        paren (exprSql pg arg ++ " " ++ op.toSql ++ " " ++ quantifier.toSql ++
          paren (querySql pg query))
    | .inQuery arg query => paren (exprSql pg arg ++ " IN " ++ paren (querySql pg query))
    | .exists query => "EXISTS " ++ paren (querySql pg query)
    | .scalarQuery query => paren (querySql pg query)
    | .arrayQuery query => "ARRAY" ++ paren (querySql pg query)
  termination_by sizeOf expr
  decreasing_by all_goals (simp_all <;> omega)

  /-- One contiguous bracket group belongs to one expression node. Parentheses
  around the base keep nested nodes distinct from adjacent dimensions. -/
  def callArgumentSql (pg : Bool) (arg : CallArgument) : String :=
    match arg with
    | .positional value => exprSql pg value
    | .named name value spelling => quoteName name ++
        (match spelling with | .arrow => " => " | .assignment => " := ") ++ exprSql pg value
  termination_by sizeOf arg
  decreasing_by all_goals (simp_all <;> omega)

  def subscriptSql (pg : Bool) (subscript : Subscript) : String :=
    match subscript with
    | .index expr => "[" ++ exprSql pg expr ++ "]"
    | .slice lower upper => "[" ++
        (match _h : lower with | none => "" | some expr => exprSql pg expr) ++ ":" ++
        (match _h : upper with | none => "" | some expr => exprSql pg expr) ++ "]"
  termination_by sizeOf subscript
  decreasing_by all_goals (simp_all <;> omega)

  def itemSql (pg : Bool) (item : SelectItem) : String :=
    match item with
    | .all qualifier schema => (schema.map (fun s => quoteName s ++ ".")).getD "" ++ (qualifier.map (fun q => quoteName q ++ ".")).getD "" ++ "*"
    | .expression expr alias => exprSql pg expr ++ (alias.map (fun a => " AS " ++ quoteName a)).getD ""
  termination_by sizeOf item
  decreasing_by all_goals (simp_all <;> omega)

  def sourceSql (pg : Bool) (source : From) : String :=
    match source with
    | .decorated base modif args =>
      let text := sourceSql pg base
      match modif with
      | .database db => quoteName db ++ "." ++ text
      | .usingAlias n => (text.dropEnd 1).toString ++ " AS " ++ quoteName n ++ ")"
      | .inheritance only => if only then "ONLY " ++ text else text ++ " *"
      | .alias n ns => text ++ " AS " ++ quoteName n ++ (if ns.isEmpty then "" else " " ++ nameList ns)
      | .sample m rep =>
        let terms := args.attach.map fun a =>
          have := List.sizeOf_lt_of_mem a.property
          exprSql pg a.val
        text ++ " TABLESAMPLE " ++ String.intercalate "." (m.map quoteName) ++
          paren (comma (if rep then terms.dropLast else terms)) ++
          (if rep then " REPEATABLE " ++ paren (terms.getLastD "") else "")
    | .table name alias columns schema => (schema.map (fun s => quoteName s ++ ".")).getD "" ++ quoteName name ++
      (alias.map (fun a => " AS " ++ quoteName a)).getD "" ++ (if columns.isEmpty then "" else nameList columns)
    | .xmlTable spec args alias columns lateral => xmlTableSql spec
        (args.attach.map fun (arg : {v : Expr // v ∈ args}) =>
          have : sizeOf arg.val < sizeOf args := List.sizeOf_lt_of_mem arg.property
          exprSql pg arg.val) alias columns lateral
    | .functionTable spec calls => functionTableSql spec (calls.attach.map fun e =>
        have := List.sizeOf_lt_of_mem e.property
        exprSql pg e.val)
    | .rangeFunction call alias columns lateral ordinality => (if lateral then "LATERAL " else "") ++
      exprSql pg call ++ (if ordinality then " WITH ORDINALITY" else "") ++
      (alias.map (fun n => " AS " ++ quoteName n)).getD "" ++ (if columns.isEmpty then "" else nameList columns)
    | .derivedAnonymous query lateral => (if lateral then "LATERAL " else "") ++ paren (querySql pg query)
    | .derived query alias columns lateral => (if lateral then "LATERAL " else "") ++
      paren (querySql pg query) ++ " AS " ++ quoteName alias ++ (if columns.isEmpty then "" else nameList columns)
    | .join kind left right condition =>
      if condition matches .comma then sourceSql pg left ++ ", " ++ sourceSql pg right
      else paren (sourceSql pg left ++ " " ++
      (match condition with | .natural => "NATURAL " | _ => "") ++ joinSql kind ++ " " ++ sourceSql pg right ++
      (match condition with
       | .none | .natural | .comma => ""
       | .on expr => " ON " ++ exprSql pg expr
       | .using names => " USING " ++ nameList names))
  termination_by sizeOf source
  decreasing_by all_goals (simp_all <;> omega)

  def selectSql (pg : Bool) (select : Select) (into : String := "") : String :=
    "SELECT " ++ (if select.distinct then "DISTINCT " else if select.distinctOn.isEmpty then ""
      else "DISTINCT ON " ++ paren (comma (select.distinctOn.attach.map
        fun (expr : {e : Expr // e ∈ select.distinctOn}) =>
          have : sizeOf expr.val < sizeOf select.distinctOn := List.sizeOf_lt_of_mem expr.property
          exprSql pg expr.val)) ++ " ") ++
    comma (select.items.attach.map fun (item : {i : SelectItem // i ∈ select.items}) =>
      have : sizeOf item.val < sizeOf select.items := List.sizeOf_lt_of_mem item.property
      itemSql pg item.val) ++ into ++
    (match _h : select.source with | none => "" | some source => " FROM " ++ sourceSql pg source) ++
    (match _h : select.whereClause with | none => "" | some expr => " WHERE " ++ exprSql pg expr) ++
    (if select.groupBy.isEmpty then "" else " GROUP BY " ++ comma
      (select.groupBy.attach.map fun (expr : {e : Expr // e ∈ select.groupBy}) =>
        have : sizeOf expr.val < sizeOf select.groupBy := List.sizeOf_lt_of_mem expr.property
        exprSql pg expr.val)) ++
    (match _h : select.having with | none => "" | some expr => " HAVING " ++ exprSql pg expr)
  termination_by sizeOf select
  decreasing_by all_goals cases select; simp_all; omega

  /-- For PL/pgSQL statements beginning with SELECT or PERFORM there
  are no opening parentheses before the first SELECT. Propagate that
  property only to the left operand. Right operands retain their grouping. -/
  def querySql (pg : Bool) (query : Query) (into : String := "") (ties : Bool := false)
      (bareHead : Bool := false) : String :=
    (if query.ctes.isEmpty then "" else "WITH " ++ (if query.recursive then "RECURSIVE " else "") ++
      comma (query.ctes.attach.map fun (cte : {c : CTE // c ∈ query.ctes}) =>
        have : sizeOf cte.val < sizeOf query.ctes := List.sizeOf_lt_of_mem cte.property
        have : sizeOf cte.val.query < sizeOf cte.val := by cases cte.val; simp; omega
        quoteName cte.val.name ++ (if cte.val.columns.isEmpty then "" else nameList cte.val.columns) ++
          " AS " ++ cteMaterializationSql cte.val.options.materialized ++ paren (querySql pg cte.val.query) ++
          cteTraversalSql cte.val.options) ++ " ") ++
    (match _h : query.body with
     | .values rows => "VALUES " ++ comma (rows.attach.map fun (row : {r : List Advanced.Expr // r ∈ rows}) =>
         have : sizeOf row.val < sizeOf rows := List.sizeOf_lt_of_mem row.property
         paren (comma (row.val.attach.map fun (expr : {e : Advanced.Expr // e ∈ row.val}) =>
           have : sizeOf expr.val < sizeOf row.val := List.sizeOf_lt_of_mem expr.property
           exprSql pg expr.val)))
     | .namedWindows select defs args =>
         selectSql pg select into ++ " WINDOW " ++ comma (namedWindowsSql defs (args.attach.map fun e =>
           have := List.sizeOf_lt_of_mem e.property
           exprSql pg e.val))
     | .fetchWithTies q => (if bareHead then id else paren) (querySql pg q into true bareHead)
     | .select select => selectSql pg select into
     | .set op all left right =>
         (if bareHead then id else paren) (querySql pg left into false bareHead) ++ " " ++ setSql op ++
         (if all then " ALL " else " ") ++ paren (querySql pg right)) ++
    (if query.orderBy.isEmpty then "" else " ORDER BY " ++ comma
      (query.orderBy.attach.map fun (order : {o : OrderBy // o ∈ query.orderBy}) =>
        have : sizeOf order.val < sizeOf query.orderBy := List.sizeOf_lt_of_mem order.property
        have : sizeOf order.val.expr < sizeOf order.val := by cases order.val; simp; omega
        exprSql pg order.val.expr ++ order.val.direction.toSql ++
        (order.val.nullsFirst.map (fun first => if first then " NULLS FIRST" else " NULLS LAST")).getD "")) ++
    (if query.offsetFirst then
      (match _h : query.offset with | none => "" | some expr => " OFFSET " ++ exprSql pg expr) ++
      (match _h : query.limit with | none => "" | some expr => if ties then " FETCH FIRST " ++ paren (exprSql pg expr) ++ " ROWS WITH TIES" else " LIMIT " ++ exprSql pg expr)
     else
      (match _h : query.limit with | none => "" | some expr => if ties then " FETCH FIRST " ++ paren (exprSql pg expr) ++ " ROWS WITH TIES" else " LIMIT " ++ exprSql pg expr) ++
      (match _h : query.offset with | none => "" | some expr => " OFFSET " ++ exprSql pg expr)) ++
    lockingSql query.locking
  termination_by sizeOf query
  decreasing_by all_goals cases query; simp_all; omega
end

/-- PL/pgSQL dispatches a static SELECT INTO by its leading keyword.
  A leading WITH already satisfies that requirement. -/
def plSelectSql (pg : Bool) (q : Query) : String :=
  querySql pg q "" false q.ctes.isEmpty

/-- A parsed PERFORM query begins with an unparenthesized SELECT.
Only this keyword is replaced, even with a nested right operand. -/
def performSql (pg : Bool) (query : Query) : String :=
  "PERFORM" ++ ((querySql pg query "" false true).dropPrefix "SELECT").toString

/-- Render an expression exactly, optionally translating anonymous bindings to PostgreSQL. -/
def Expr.toSql (expr : Expr) (postgresParameters : Bool := false) : String :=
  exprSql postgresParameters expr
/-- Render a query without a statement terminator. -/
def Query.toSql (query : Query) (postgresParameters : Bool := false) : String :=
  querySql postgresParameters query
private def projection (items : List SelectItem) (pg : Bool) : String :=
  comma (items.map fun item => itemSql pg item)
private def assignmentSql (assignment : Assignment) (pg : Bool) : String :=
  quoteName assignment.column ++ " = " ++ assignment.value.toSql pg
private def returningSql (items : List SelectItem) (pg : Bool) : String :=
  if items.isEmpty then "" else " RETURNING " ++ projection items pg
private def columnSql (column : Column) (pg : Bool) (options := "") (order : List ColumnConstraintKind := []) (writtenType : Option String := none) : String :=
  let clause : ColumnConstraintKind → String
    | .nullable => (column.nullable.map (fun n => if n then " NULL" else " NOT NULL")).getD ""
    | .defaultValue => (column.defaultValue.map (fun e => " DEFAULT " ++ e.toSql pg)).getD ""
    | .primaryKey => if column.primaryKey then " PRIMARY KEY" else ""
    | .unique => if column.unique then " UNIQUE" else ""
  quoteName column.name ++ " " ++ writtenType.getD column.type.toSql ++ options ++
    String.join (((order ++ column.constraintKinds).eraseDups).map clause)
private def constraintSql : TableConstraint → String
  | .primaryKey columns => "PRIMARY KEY " ++ nameList columns
  | .unique columns => "UNIQUE " ++ nameList columns
private def alterSql (action : AlterAction) (pg : Bool) : String :=
  match action with
  | .addColumn column ifNotExists order => "ADD COLUMN " ++ (if ifNotExists then "IF NOT EXISTS " else "") ++ columnSql column pg "" order
  | .dropColumn name ifExists cascade => "DROP COLUMN " ++ (if ifExists then "IF EXISTS " else "") ++ quoteName name ++ (if cascade then " CASCADE" else "")
  | .renameColumn name newName => "RENAME COLUMN " ++ quoteName name ++ " TO " ++ quoteName newName
  | .renameTable newName => "RENAME TO " ++ quoteName newName
  | .setType name type => "ALTER COLUMN " ++ quoteName name ++ " TYPE " ++ type.toSql
  | .setNotNull name => "ALTER COLUMN " ++ quoteName name ++ " SET NOT NULL"
  | .dropNotNull name => "ALTER COLUMN " ++ quoteName name ++ " DROP NOT NULL"
  | .setDefault name value => "ALTER COLUMN " ++ quoteName name ++ " SET DEFAULT " ++ value.toSql pg
  | .dropDefault name => "ALTER COLUMN " ++ quoteName name ++ " DROP DEFAULT"

private def targetName (schema : Option Name) (name : Name) : String :=
  String.intercalate "." ((schema.toList ++ [name]).map quoteName)

private def tableLikeSql (r : TableDefinitionRef) (flags : List (Bool × Name)) :=
  "LIKE " ++ targetName r.schema r.name ++ String.join (flags.map fun (inc,k) => (if inc then " INCLUDING " else " EXCLUDING ") ++ k.toUpper)

private def relationOptionSql (o : RelationOption) : String :=
  String.intercalate "." (o.name.map quoteName) ++ (o.value.map fun v => " = " ++ match v with
    | .keyword w => w.toUpper | .number n => n | .text t => quoteText t | .identifier n => quoteName n).getD ""

private def constraintIndexSql (index : ConstraintIndexOptions) : String :=
  (if index.includes.isEmpty then "" else " INCLUDE " ++ nameList index.includes) ++
  (if index.options.isEmpty then "" else " WITH " ++ paren (comma (index.options.map relationOptionSql))) ++
  (index.tablespace.map fun x => " USING INDEX TABLESPACE " ++ quoteName x).getD ""

private def referenceActionSql : ReferenceAction → String
  | .noAction => "NO ACTION" | .restrict => "RESTRICT" | .cascade => "CASCADE"
  | .setNull => "SET NULL" | .setDefault => "SET DEFAULT"
  | .setNullColumns cols => "SET NULL " ++ nameList cols
  | .setDefaultColumns cols => "SET DEFAULT " ++ nameList cols

def signatureTypeSql : RoutineTargetType → String
  | .named d => objectTypeSql d
  | .modified d ms leading =>
    let suffix := if ms.isEmpty then "" else paren (comma (ms.map (·.toSql true)))
    let pre := String.join (leading.map fun n => quoteName n ++ ".")
    objectTypeSql d (some (pre ++ d.base.name.withModifierSql suffix))
  | .columnType setOf ns => (if setOf then "SETOF " else "") ++ String.intercalate "." (ns.map quoteName) ++ "%TYPE"

private def operatorPathSql (path : List Name) :=
  String.intercalate "." (path.dropLast.map quoteName ++ path.getLast?.toList)

private def definitionValueSql : DefinitionValue → String
    | .name ns => String.intercalate "." (ns.map quoteName)
    | .keyword k => k.toUpper
    | .string s => quoteText s
    | .numeric n => n
    | .operator [op] => op
    | .operator path => "OPERATOR(" ++ operatorPathSql path ++ ")"
    | .typed t => signatureTypeSql t
    | .noneKeyword => "NONE"

private def definitionOptionsSql (opts : List DefinitionOption) : String :=
  paren (comma (opts.map fun o => quoteName o.name ++ (o.value.map (" = " ++ definitionValueSql ·)).getD ""))

private def indexParametersSql (os : List IndexParameter) : String :=
  let path := fun (ns : List Name) => String.intercalate "." (ns.map quoteName)
  paren (comma (os.map fun o =>
    path (o.qualifier.toList ++ [o.name]) ++ (o.value.map (" = " ++ definitionValueSql ·)).getD ""))

private def indexKeySql (pg : Bool) (k : WrittenIndexKey) : String :=
  let path := fun (ns : List Name) => String.intercalate "." (ns.map quoteName)
  (match k.term with | .column n => quoteName n | .expression e => paren (exprSql pg e)) ++
    (k.collation.map (" COLLATE " ++ path ·)).getD "" ++ (k.opclass.map (" " ++ path ·)).getD "" ++
    (if k.parameters.isEmpty then "" else indexParametersSql k.parameters) ++
    (k.descending.map (fun d => if d then " DESC" else " ASC")).getD "" ++
    (k.nullsFirst.map (fun f => if f then " NULLS FIRST" else " NULLS LAST")).getD ""

private def exclusionElementSql (pg : Bool) (el : WrittenIndexKey × ExpressionOperator) : String :=
  let op := if el.2.decorated || el.2.qualifiers.isEmpty then el.2.toSql else
    String.intercalate "." (el.2.qualifiers.map quoteName ++ [el.2.symbol])
  indexKeySql pg el.1 ++ " WITH " ++ op

private def tableRuleSql (pg : Bool) (r : TableRule) : String := Id.run do
  let prefixSql := (r.name.map (fun n => "CONSTRAINT " ++ quoteName n ++ " ")).getD ""
  let body := match r.clause with
    | .key primary distinct target index =>
      (if primary then "PRIMARY KEY" else "UNIQUE") ++
      (distinct.map fun d => if d then " NULLS DISTINCT" else " NULLS NOT DISTINCT").getD "" ++
      (match target with | .column => "" | .columns ns => " " ++ nameList ns | .usingIndex n => " USING INDEX " ++ quoteName n) ++
      constraintIndexSql index
    | .check cond => "CHECK " ++ paren (cond.toSql pg)
    | .references cols rel keys actions mode =>
      (if cols.isEmpty then "" else "FOREIGN KEY " ++ nameList cols ++ " ") ++
      "REFERENCES " ++ targetName rel.schema rel.name ++ (if keys.isEmpty then "" else " " ++ nameList keys) ++
      (mode.map (fun m => " MATCH " ++ m.toSql)).getD "" ++
      String.join (actions.map fun (delete,a) => (if delete then " ON DELETE " else " ON UPDATE ") ++ referenceActionSql a)
    | .identity always opts => "GENERATED " ++ (if always then "ALWAYS" else "BY DEFAULT") ++ " AS IDENTITY" ++
      (if opts.isEmpty then "" else " " ++ paren (String.intercalate " " (opts.map fun
        | .start n => "START WITH " ++ toString n | .increment n => "INCREMENT BY " ++ toString n
        | .minimum none => "NO MINVALUE" | .minimum (some n) => "MINVALUE " ++ toString n
        | .maximum none => "NO MAXVALUE" | .maximum (some n) => "MAXVALUE " ++ toString n
        | .cache n => "CACHE " ++ toString n
        | .restart n => "RESTART" ++ (n.map (fun k => " WITH " ++ toString k)).getD ""
        | .logged b => if b then "LOGGED" else "UNLOGGED"
        | .sequenceName ns => "SEQUENCE NAME " ++ String.intercalate "." (ns.map quoteName)
        | .ownedBy ns => "OWNED BY " ++ String.intercalate "." (ns.map quoteName)
        | .asType t => "AS " ++ t.toSql
        | .numericLiteral k v => k.sql ++ " " ++ v
        | .cycle enabled => if enabled then "CYCLE" else "NO CYCLE")))
    | .generated e always => "GENERATED " ++ (if always then "ALWAYS" else "BY DEFAULT") ++ " AS " ++ paren (e.toSql pg) ++ " STORED"
    | .exclude am els pred index => "EXCLUDE" ++ (am.map (fun m => " USING " ++ quoteName m)).getD "" ++ " " ++
      paren (comma (els.map (exclusionElementSql pg))) ++ constraintIndexSql index ++
      (pred.map (fun e => " WHERE " ++ paren (e.toSql pg))).getD ""
    | .defaultCompression => "COMPRESSION DEFAULT" | .defaultStorage => "STORAGE DEFAULT"
    | .compression m => "COMPRESSION " ++ quoteName m | .storage m => "STORAGE " ++ quoteName m
    | .collate n => "COLLATE " ++ String.intercalate "." (n.map quoteName)
    | .indexTablespace n => "USING INDEX TABLESPACE " ++ quoteName n
    | .nullable n => if n then "NULL" else "NOT NULL"
    | .defaultValue e => "DEFAULT " ++ e.toSql pg | .keyAttributes => ""
  let attrs := r.attributes.map fun
    | .deferrable true => "DEFERRABLE" | .deferrable false => "NOT DEFERRABLE"
    | .initiallyDeferred true => "INITIALLY DEFERRED" | .initiallyDeferred false => "INITIALLY IMMEDIATE"
    | .notValid => "NOT VALID" | .noInherit => "NO INHERIT"
  return prefixSql ++ String.intercalate " " (([body] ++ attrs).filter (!·.isEmpty))

private def tableElementSql (pg : Bool) (el : CreateTableElement) : String :=
  let rules := fun (xs : List TableRule) => String.join (xs.map fun r => " " ++ tableRuleSql pg r)
  match el with
  | .column c opts => columnSql c pg ++ rules opts
  | .key k => constraintSql k
  | .rule r => tableRuleSql pg r
  | .like r flags => tableLikeSql r flags
  | .modifiedColumn col target args xs =>
      columnSql col pg "" [] (some (writtenObjectTypeSql target (args.map (·.toSql pg)))) ++ rules xs
  | .overrideColumn c opts xs => quoteName c ++ (if opts then " WITH OPTIONS" else "") ++ rules xs

private def tablePlacementSql (am : Option Name) (storage : List (Name × Option Name))
    (withoutOids : Bool) (onCommit : Option TableOnCommit) (tablespace : Option Name) : String := Id.run do
  let mut sql := ""
  if let some method := am then sql := sql ++ " USING " ++ quoteName method
  if !storage.isEmpty then sql := sql ++ " WITH " ++ paren (comma (storage.map fun (k,v) => quoteName k ++ (v.map (fun x => " = " ++ quoteName x)).getD ""))
  if withoutOids then sql := sql ++ " WITHOUT OIDS"
  if let some a := onCommit then sql := sql ++ " ON COMMIT " ++ match a with | .drop => "DROP" | .deleteRows => "DELETE ROWS" | .preserveRows => "PRESERVE ROWS"
  if let some ts := tablespace then sql := sql ++ " TABLESPACE " ++ quoteName ts
  return sql

private def partitionDatumSql (pg : Bool) (x : PartitionDatum) := match x with
    | .minimum => "MINVALUE" | .maximum => "MAXVALUE" | .currentTimestamp => "CURRENT_TIMESTAMP" | .value e => e.toSql pg

private def partitionBoundSql (pg : Bool) (bound : TablePartitionBound) :=
  let values := fun (xs : List Expr) => paren (comma (xs.map (fun e => e.toSql pg)))
  match bound with
  | .fallback => "DEFAULT" | .list xs => "FOR VALUES IN " ++ values xs
  | .range a b => "FOR VALUES FROM " ++ paren (comma (a.map (partitionDatumSql pg))) ++ " TO " ++ paren (comma (b.map (partitionDatumSql pg)))
  | .hash m r => s!"FOR VALUES WITH (MODULUS {m}, REMAINDER {r})"
  | .hashOptions opts => "FOR VALUES WITH " ++ paren (comma (opts.map (fun (pair : Name × Nat) => quoteName pair.1 ++ " " ++ toString pair.2)))

private def createTableSql (pg : Bool) (c : CreateTable) : String := Id.run do
  let o := c.options
  let ref := fun (r : TableDefinitionRef) => targetName r.schema r.name
  let renderKey := fun (key : WrittenPartitionKey) =>
    let path := fun (ns : List Name) => String.intercalate "." (ns.map quoteName)
    let term := match key.term with | .column n => quoteName n | .expression e => paren (e.toSql pg)
    term ++ (key.collation.map (fun ns => " COLLATE " ++ path ns)).getD "" ++
      (key.opclass.map (fun ns => " " ++ path ns)).getD ""
  let persist := match o.persistence with | .permanent => "" | .temporary => "TEMPORARY " | .unlogged => "UNLOGGED "
  let mut sql := "CREATE " ++ persist ++ "TABLE " ++ (if c.ifNotExists then "IF NOT EXISTS " else "") ++ targetName c.schema c.name
  let extras := if o.declarations.isEmpty then "" else " " ++ paren (comma (o.declarations.map (tableElementSql pg)))
  match o.origin with
  | .ordinary =>
    if o.declarations.isEmpty then
      let liked := o.likeTable.toList.map fun (r,flags) => tableLikeSql r flags
      sql := sql ++ " " ++ paren (comma (c.columns.map (fun col => columnSql col pg) ++ c.constraints.map constraintSql ++ liked))
    else sql := sql ++ extras
  | .typed t => sql := sql ++ " OF " ++ ref t ++ extras
  | .partition parent bound =>
    let text := partitionBoundSql pg bound
    sql := sql ++ " PARTITION OF " ++ ref parent ++ extras ++ " " ++ text
  if !o.inherits.isEmpty then sql := sql ++ " INHERITS " ++ paren (comma (o.inherits.map ref))
  if let some (method,keys) := o.partitionBy then sql := sql ++ " PARTITION BY " ++ quoteName method ++ " " ++ paren (comma (keys.map renderKey))
  if !o.writtenStorage.isEmpty then
    sql := sql ++ (o.accessMethod.map fun n => " USING " ++ quoteName n).getD "" ++
      " WITH " ++ paren (comma (o.writtenStorage.map relationOptionSql))
    return sql ++ tablePlacementSql none [] o.withoutOids o.onCommit o.tablespace
  return sql ++ tablePlacementSql o.accessMethod o.storage o.withoutOids o.onCommit o.tablespace

private def identityOverrideSql : Option IdentityOverride → String
  | some .user => " OVERRIDING USER VALUE"
  | some .system => " OVERRIDING SYSTEM VALUE"
  | none => ""

private def arrayWriteTargetSql (pg : Bool) (t : ArrayWriteTarget) : String :=
  quoteName t.column ++ String.join (t.indices.map (subscriptSql pg))

private def mutationColumnSql (pg : Bool) (t : MutationColumnTarget) : String :=
  quoteName t.name ++ String.join (t.steps.map fun step => match step with
    | .field n => "." ++ quoteName n | .star => ".*"
    | .subscripts es => String.join (es.map (subscriptSql pg)))

private def mutationSetSql (pg : Bool) : MutationSet → String
  | .single t e => mutationColumnSql pg t ++ " = " ++ e.toSql pg
  | .multiple ts e => paren (comma (ts.map (mutationColumnSql pg))) ++ " = " ++ e.toSql pg

private def mergeClauseSql (pg : Bool) (clause : MergeWhen) : String :=
  (if clause.action.matched then "WHEN MATCHED" else "WHEN NOT MATCHED") ++
  (clause.condition.map (fun e => " AND " ++ e.toSql pg)).getD "" ++ " THEN " ++
  match clause.action with
  | .delete => "DELETE"
  | .nothing _ => "DO NOTHING"
  | .update assignments => "UPDATE SET " ++ comma (assignments.map (fun a => assignmentSql a pg))
  | .updateSets xs => "UPDATE SET " ++ comma (xs.map (mutationSetSql pg))
  | .updateTargets writes =>
    "UPDATE SET " ++ comma (writes.map fun (t,e) => arrayWriteTargetSql pg t ++ " = " ++ e.toSql pg)
  | .insertFields targets values overriding =>
    "INSERT " ++ paren (comma (targets.map (mutationColumnSql pg))) ++ identityOverrideSql overriding ++
      " VALUES " ++ paren (comma (values.map (·.toSql pg)))
  | .insertTargets targets values overriding =>
    "INSERT " ++ paren (comma (targets.map (arrayWriteTargetSql pg))) ++ identityOverrideSql overriding ++
      " VALUES " ++ paren (comma (values.map (·.toSql pg)))
  | .insertDefaults => "INSERT DEFAULT VALUES"
  | .insert columns values overriding =>
    "INSERT" ++ (if columns.isEmpty then "" else " " ++ nameList columns) ++ identityOverrideSql overriding ++
      " VALUES " ++ paren (comma (values.map (fun e => e.toSql pg)))

private def mutationTargetSql (t : MutationRelation) : String :=
  (if t.inheritance == .only then "ONLY " else "") ++ String.intercalate "." (t.path.map quoteName) ++
    (if t.inheritance == .explicitDescendants then " *" else "") ++ (t.alias.map fun n => " AS " ++ quoteName n).getD ""

private def withBodyTargetSql (pg : Bool) (mode : TruncateInheritance) : WithBody → String
  | .query q => q.toSql pg
  | .insert insert => "INSERT INTO " ++ targetName insert.schema insert.table ++
      (insert.alias.map (fun a => " AS " ++ quoteName a)).getD "" ++
      (if insert.columns.isEmpty then "" else " " ++ nameList insert.columns) ++
      identityOverrideSql insert.overriding ++ (match insert.source with
       | .defaultValues => " DEFAULT VALUES"
       | .valuesWithDefaults rows => " VALUES " ++ comma (rows.map fun row =>
          paren (comma (row.map (fun value => (value.map (fun e => e.toSql pg)).getD "DEFAULT"))))
       | .values rows => " VALUES " ++ comma (rows.map fun row => paren (comma (row.map (fun e => e.toSql pg))))
       | .query query => " " ++ query.toSql pg) ++
      (insert.onConflict.map (fun conflict => " ON CONFLICT" ++
        (conflict.target.map (fun
          | .columns columns => " " ++ nameList columns
          | .constraint name => " ON CONSTRAINT " ++ quoteName name)).getD "" ++
        (conflict.inferencePredicate.map (fun p => " WHERE " ++ p.toSql pg)).getD "" ++
        (match conflict.action with
         | .nothing => " DO NOTHING"
         | .update assignments predicate => " DO UPDATE SET " ++ comma (assignments.map (fun a => assignmentSql a pg)) ++
             (predicate.map (fun p => " WHERE " ++ p.toSql pg)).getD ""))).getD "" ++ returningSql insert.returning pg
  | .update update => "UPDATE " ++ mutationTargetSql ⟨update.schema.toList ++ [update.table], mode, update.alias⟩ ++
      " SET " ++ comma (update.assignments.map (fun a => assignmentSql a pg)) ++
      (update.fromSource.map (fun source => " FROM " ++ sourceSql pg source)).getD "" ++
      (update.whereClause.map (fun e => " WHERE " ++ e.toSql pg)).getD "" ++ returningSql update.returning pg
  | .delete delete => "DELETE FROM " ++ mutationTargetSql ⟨delete.schema.toList ++ [delete.table], mode, delete.alias⟩ ++
      (delete.usingSource.map (fun source => " USING " ++ sourceSql pg source)).getD "" ++
      (delete.whereClause.map (fun e => " WHERE " ++ e.toSql pg)).getD "" ++ returningSql delete.returning pg

private def withBodySql (pg : Bool) := withBodyTargetSql pg .descendants

private def plCommandSql (pg : Bool) : PLCommand → String
  | .template cmd => quoteText (withBodySql pg cmd)
  | .batch first middle last =>
    quoteText (String.intercalate "; " ((first :: (middle ++ [last])).map (withBodySql pg)))
  | .runtime e => e.toSql pg

private def plUsingSql (pg : Bool) (args : List Expr) :=
  if args.isEmpty then "" else " USING " ++ comma (args.map (·.toSql pg))

private def intoQuerySql (pg : Bool) (target : SelectIntoTarget) (q : Query) :=
  let kind := match target.persistence with | .permanent => "" | .temporary => "TEMPORARY " | .unlogged => "UNLOGGED "
  querySql pg q (" INTO " ++ kind ++ "TABLE " ++ refSql target.relation)

private def plTargetSql (target : Name × Option Name) : String :=
  quoteName target.1 ++ (target.2.map fun field => "." ++ quoteName field).getD ""

private def plLoopTargetSql (target : PLLoopTarget) : String :=
  (target.blockName.map fun n => quoteName n ++ ".").getD "" ++ plTargetSql (target.name,target.field)

private def plDestinationSql : PLDestination → String
  | .intoFields strict targets => " INTO " ++ (if strict then "STRICT " else "") ++ comma (targets.map plTargetSql)
  | .qualifiedInto strict targets => " INTO " ++ (if strict then "STRICT " else "") ++ comma (targets.map plLoopTargetSql)
  | .into strict targets => " INTO " ++ (if strict then "STRICT " else "") ++ comma (targets.map quoteName)
  | .discard | .returnRows => ""

private def plMotionSql (pg : Bool) : PLCursorMotion → String
  | .next => "NEXT" | .prior => "PRIOR" | .first => "FIRST" | .last => "LAST"
  | .absolute e => "ABSOLUTE " ++ e.toSql pg | .relative e => "RELATIVE " ++ e.toSql pg
  | .many forward count => (if forward then "FORWARD " else "BACKWARD ") ++ (count.map (·.toSql pg)).getD "ALL"

private def plActualSql (pg : Bool) (actuals : List CallArgument) : String :=
  if actuals.isEmpty then "" else paren (comma (actuals.map fun
    | .positional e => e.toSql pg
    | .named n e _ => quoteName n ++ " := " ++ e.toSql pg))

private def procedureArgsSql (pg : Bool) (cmd : ProcedureCall) : String :=
  let args := cmd.arguments.zipIdx.map fun (e,i) =>
    let label := match cmd.namedArguments.lookup i with
      | some (name,.arrow) => quoteName name ++ " => "
      | some (name,.assignment) => quoteName name ++ " := "
      | none => ""
    label ++ e.toSql pg
  let marked := if cmd.variadic then args.dropLast ++ args.getLast?.toList.map ("VARIADIC " ++ ·) else args
  let modifier := match cmd.modifier with | .ordinary => "" | .all => "ALL " | .distinct => "DISTINCT " | .star => "*"
  let ordering := if cmd.orderBy.isEmpty then "" else " ORDER BY " ++ comma (cmd.orderBy.map fun o =>
    o.expr.toSql pg ++ (if o.descending then " DESC" else " ASC") ++
      (o.nullsFirst.map fun f => if f then " NULLS FIRST" else " NULLS LAST").getD "")
  paren (modifier ++ comma marked ++ ordering)

private def conditionsSql (conditions : List PLCondition) : String :=
  "WHEN " ++ String.intercalate " OR " (conditions.map fun
    | .named name => quoteName name | .sqlstate code => "SQLSTATE '" ++ code.replace "'" "''" ++ "'" | .others => "OTHERS") ++ " THEN "

private def signatureArgSql (mode : RenameArgumentMode) (n : Option Name) (t : String) : String :=
  let m := match mode with | .unspecified => "" | .input => "IN " | .output => "OUT " | .inout => "INOUT " | .variadic => "VARIADIC "
  m ++ (n.map (fun name => quoteName name ++ " ")).getD "" ++ t

private def renameArgSql (a : RenameArgument) := signatureArgSql a.mode a.name a.type.toSql

private def routineTargetSql (ns : List Name) (args ordered : Option (List α)) (argSql : α → String) (star : Bool) (tail := "") : String :=
  let form := args.map fun as =>
    let xs := comma (as.map argSql)
    let arguments := match ordered with
      | some ys => (if xs.isEmpty then "" else xs ++ " ") ++ "ORDER BY " ++ comma (ys.map argSql)
      | none => if star && xs.isEmpty then "*" else xs
    paren arguments
  String.intercalate "." (ns.map quoteName) ++ tail ++ form.getD ""

private def routineReferenceSql (k : LabelRoutineKind) (ns : List Name)
    (args ordered : Option (List RenameArgument)) : String :=
  k.sql ++ " " ++ routineTargetSql ns args ordered renameArgSql (k == .aggregate)

private def mergeSql (pg : Bool) (m : Merge) : String :=
    "MERGE INTO " ++ targetName m.schema m.table ++
      (m.alias.map (fun a => " AS " ++ quoteName a)).getD "" ++ " USING " ++ sourceSql pg m.source ++
      " ON " ++ m.on.toSql pg ++ " " ++ String.intercalate " " (m.clauses.map (mergeClauseSql pg))

private def relationTargetSql (t : TruncateTarget) : String :=
  let name := String.intercalate "." ((t.database.toList ++ t.schema.toList ++ [t.name]).map quoteName)
  match t.inheritance with
  | .descendants => name | .explicitDescendants => name ++ " *" | .only => "ONLY " ++ name

private def materializationSql (pg : Bool) : MaterializationDDL → String
  | .create mv guarded schema name aliases q withData =>
    (if mv then "CREATE MATERIALIZED VIEW " else "CREATE TABLE ") ++ (if guarded then "IF NOT EXISTS " else "") ++
      targetName schema name ++ (if aliases.isEmpty then "" else " " ++ paren (comma (aliases.map quoteName))) ++
      " AS " ++ querySql pg q ++ (if withData then " WITH DATA" else " WITH NO DATA")
  | .refresh concurrent schema name withData =>
    "REFRESH MATERIALIZED VIEW " ++ (if concurrent then "CONCURRENTLY " else "") ++ targetName schema name ++
      (if withData then " WITH DATA" else " WITH NO DATA")

private def relOptionSql (o : ViewOption) : String :=
  (o.namespaceName.map (fun n => quoteName n ++ ".")).getD "" ++ quoteName o.name ++
    (o.value.map (fun v => " = " ++ match v with
        | .identifier n => quoteName n
        | .string t => "'" ++ t.replace "'" "''" ++ "'"
        | .numeric n | .operator n => n)).getD ""

private def intoDestinationSql (c : IntoDestination) (mv : Bool) : String :=
  let persist := match c.persistence with | .permanent => "" | .temporary => "TEMPORARY " | .unlogged => "UNLOGGED "
  let name := String.intercalate "." ((c.target.database.toList ++ c.target.schema.toList ++ [c.target.name]).map quoteName)
  "CREATE " ++ persist ++ (if mv then "MATERIALIZED VIEW " else "TABLE ") ++ (if c.guarded then "IF NOT EXISTS " else "") ++ name ++
    (if c.aliases.isEmpty then "" else " " ++ nameList c.aliases) ++
    (c.accessMethod.map (fun n => " USING " ++ quoteName n)).getD "" ++
    (if c.storage.isEmpty then "" else " WITH " ++ paren (comma (c.storage.map relOptionSql))) ++
    tablePlacementSql none [] c.withoutOids c.onCommit c.tablespace ++ " AS "

private def queryIntoSql (pg : Bool) (c : QueryInto) : String :=
  intoDestinationSql c.destination c.materialized ++
    (match c.innerInto with | some t => intoQuerySql pg t c.query | none => querySql pg c.query) ++
    (if c.withData then " WITH DATA" else " WITH NO DATA")

private def truncateSql (command : TruncateTable) : String :=
  "TRUNCATE TABLE " ++ comma ((command.first :: command.rest).map relationTargetSql) ++
      (if command.restartIdentity then " RESTART IDENTITY" else " CONTINUE IDENTITY") ++
      (if command.cascade then " CASCADE" else " RESTRICT")

private def columnIndexSql (cmd : CreateIndex) : String :=
    let qualified := fun (xs : List Name) => String.intercalate "." (xs.map quoteName)
    let keySql := fun (k : IndexColumn) => quoteName k.name ++
      (k.collation.map (fun c => " COLLATE " ++ qualified c)).getD "" ++
      (k.opclass.map (fun c => " " ++ qualified c)).getD "" ++
      (k.descending.map (fun d => if d then " DESC" else " ASC")).getD "" ++
      (k.nullsFirst.map (fun f => if f then " NULLS FIRST" else " NULLS LAST")).getD ""
    "CREATE " ++ (if cmd.unique then "UNIQUE " else "") ++ "INDEX " ++
      (if cmd.concurrently then "CONCURRENTLY " else "") ++ (if cmd.ifNotExists then "IF NOT EXISTS " else "") ++
      (cmd.name.map (fun n => quoteName n ++ " ")).getD "" ++ "ON " ++ (if cmd.only then "ONLY " else "") ++
      targetName cmd.schema cmd.table ++ (cmd.method.map (fun m => " USING " ++ quoteName m)).getD "" ++
      " " ++ paren (comma (cmd.keys.map keySql)) ++ (if cmd.includes.isEmpty then "" else " INCLUDE " ++ nameList cmd.includes) ++
      (cmd.nullsNotDistinct.map (fun n => if n then " NULLS NOT DISTINCT" else " NULLS DISTINCT")).getD ""

private def viewDefinitionSql (pg : Bool) (d : ViewDefinition) : String :=
    "CREATE " ++ (if d.replace then "OR REPLACE " else "") ++
      (match d.persistence with | .permanent => "" | .temporary => "TEMPORARY " | .unlogged => "UNLOGGED ") ++
      (if d.recursive then "RECURSIVE " else "") ++ "VIEW " ++ targetName d.schema d.name ++
      (if d.aliases.isEmpty then "" else " " ++ nameList d.aliases) ++
      (if d.options.isEmpty then "" else " WITH " ++ paren (comma (d.options.map relOptionSql))) ++ " AS " ++
      (d.into.map (fun t => intoQuerySql pg t d.query)).getD (d.query.toSql pg) ++
      (d.checkOption.map (fun c => if c == .localCheck then " WITH LOCAL CHECK OPTION" else " WITH CASCADED CHECK OPTION")).getD ""

private def compiledBlock (options : List PLDirective) (body : String) : String :=
  String.join (options.map (fun opt => opt.sql ++ "\n")) ++ "BEGIN " ++ body ++ "END"

private def transactionSql : TransactionStatement → String
  | .begin form modes =>
    (if form == .begin then "BEGIN" else "START TRANSACTION") ++
      (if modes.isEmpty then "" else " " ++ comma (modes.map TransactionMode.sql))
  | .commit chain => "COMMIT" ++ (if chain then " AND CHAIN" else "")
  | .rollback chain => "ROLLBACK" ++ (if chain then " AND CHAIN" else "")
  | .savepoint name => "SAVEPOINT " ++ quoteName name
  | .release name => "RELEASE SAVEPOINT " ++ quoteName name
  | .rollbackTo name => "ROLLBACK TO SAVEPOINT " ++ quoteName name

private def withStatementSql (pg : Bool) (cmd : WithStatement) : String :=
    let bindings := cmd.bindings.map fun b =>
      quoteName b.name ++ (if b.columns.isEmpty then "" else nameList b.columns) ++ " AS " ++
        (b.materialized.map (fun m => if m then "MATERIALIZED " else "NOT MATERIALIZED ")).getD "" ++
        paren (withBodySql pg b.body)
    "WITH " ++ (if cmd.recursive then "RECURSIVE " else "") ++ comma bindings ++ " " ++ withBodySql pg cmd.body

private def declarationSql (pg : Bool) (d : CursorDeclaration) : String :=
    let opts := d.options.map fun o => match o with
      | .binary => " BINARY" | .scroll => " SCROLL" | .noScroll => " NO SCROLL"
      | .asensitive => " ASENSITIVE" | .insensitive => " INSENSITIVE"
    "DECLARE " ++ quoteName d.name ++ String.join opts ++ " CURSOR" ++
      (d.hold.map (fun h => if h then " WITH HOLD" else " WITHOUT HOLD")).getD "" ++ " FOR " ++
      (d.into.map (fun dest => intoQuerySql pg dest d.query)).getD (d.query.toSql pg)

private def executeSql (pg : Bool) (name : Name) (args : List Expr) : String :=
    "EXECUTE " ++ quoteName name ++ (if args.isEmpty then "" else paren (comma (args.map (·.toSql pg))))

private def executeIntoSql (pg : Bool) (c : ExecuteInto) : String :=
  intoDestinationSql c.destination false ++ executeSql pg c.prepared c.args ++ (if c.withData then " WITH DATA" else " WITH NO DATA")

private def mutationFilterSql (pg : Bool) : Option MutationFilter → String
  | none => "" | some (.predicate e) => " WHERE " ++ e.toSql pg
  | some (.currentOf n) => " WHERE CURRENT OF " ++ quoteName n

private def writtenInsertSql (pg : Bool) (i : WrittenInsert) : String := Id.run do
  let src := match i.source with
    | .query q => (i.intoTarget.map fun t => intoQuerySql pg t q).getD (q.toSql pg)
    | .defaultValues => "DEFAULT VALUES"
    | .values rs => "VALUES " ++ comma (rs.map fun r => paren (comma (r.map (·.toSql pg))))
    | .valuesWithDefaults rs => "VALUES " ++ comma (rs.map fun r => paren (comma (r.map fun e => (e.map (·.toSql pg)).getD "DEFAULT")))
  let conflict := match i.conflict with
    | none => ""
    | some (target,action) =>
      let keys := match target with
        | none => ""
        | some (.constraint n) => " ON CONSTRAINT " ++ quoteName n
        | some (.index ks pred) =>
          " " ++ paren (comma (ks.map (indexKeySql pg))) ++
            (pred.map fun e => " WHERE " ++ e.toSql pg).getD ""
      " ON CONFLICT" ++ keys ++ " DO " ++ match action with
        | .nothing => "NOTHING"
        | .update xs pred => "UPDATE SET " ++ comma (xs.map (mutationSetSql pg)) ++ (pred.map fun e => " WHERE " ++ e.toSql pg).getD ""
  return "INSERT INTO " ++ mutationTargetSql i.target ++
    (if i.columns.isEmpty then "" else " " ++ paren (comma (i.columns.map (mutationColumnSql pg)))) ++
    identityOverrideSql i.overriding ++ " " ++ src ++ conflict ++ returningSql i.returning pg

def mutationTreeSql (pg : Bool) (tree : MutationTree) : String :=
  match tree with
  | .derivedRange outer child alias columns lateral =>
    let range := " FROM " ++ (if lateral then "LATERAL " else "") ++ paren (mutationTreeSql pg child) ++
      (alias.map (fun n => " AS " ++ quoteName n)).getD "" ++ (if columns.isEmpty then "" else nameList columns)
    querySql pg outer range
  | .selectQuery q dest => (dest.map fun t => intoQuerySql pg t q).getD (q.toSql pg)
  | .insert i => writtenInsertSql pg i
  | .update t xs src filter ret => "UPDATE " ++ mutationTargetSql t ++ " SET " ++ comma (xs.map (mutationSetSql pg)) ++
      (src.map fun f => " FROM " ++ sourceSql pg f).getD "" ++ mutationFilterSql pg filter ++ returningSql ret pg
  | .delete t src filter ret => "DELETE FROM " ++ mutationTargetSql t ++ (src.map fun f => " USING " ++ sourceSql pg f).getD "" ++
      mutationFilterSql pg filter ++ returningSql ret pg
  | .merge t src cond clauses => "MERGE INTO " ++ mutationTargetSql t ++ " USING " ++ sourceSql pg src ++
      " ON " ++ cond.toSql pg ++ " " ++ String.intercalate " " (clauses.map (mergeClauseSql pg))
  | .common recursive ctes body =>
    let bindings := ctes.attach.map fun ⟨(c,b),mem⟩ =>
      have := List.sizeOf_lt_of_mem mem
      quoteName c.name ++ (if c.columns.isEmpty then "" else " " ++ nameList c.columns) ++ " AS " ++
        (c.materialized.map fun v => if v then "MATERIALIZED " else "NOT MATERIALIZED ").getD "" ++ paren (mutationTreeSql pg b) ++
        (c.search.map fun (depth,keys,n) => (if depth then " SEARCH DEPTH" else " SEARCH BREADTH") ++
          " FIRST BY " ++ comma (keys.map quoteName) ++ " SET " ++ quoteName n).getD "" ++
        (c.cycle.map fun (keys,mark,vals,path) => " CYCLE " ++ comma (keys.map quoteName) ++ " SET " ++ quoteName mark ++
          (vals.map fun (a,b) => " TO " ++ a.toSql pg ++ " DEFAULT " ++ b.toSql pg).getD "" ++ " USING " ++ quoteName path).getD ""
    "WITH " ++ (if recursive then "RECURSIVE " else "") ++ comma bindings ++ " " ++ mutationTreeSql pg body
termination_by sizeOf tree
decreasing_by all_goals (simp_all <;> omega)

private def explainChildSql (pg : Bool) : ExplainChild → String
  | .mutationTree tree => mutationTreeSql pg tree
  | .insert cmd => withBodySql pg (.insert cmd)
  | .update cmd => withBodySql pg (.update cmd)
  | .delete cmd => withBodySql pg (.delete cmd)
  | .merge cmd => mergeSql pg cmd
  | .withStatement cmd => withStatementSql pg cmd
  | .execute n args => executeSql pg n args
  | .declare d => declarationSql pg d
  | .executeInto c => executeIntoSql pg c
  | .queryInto c => queryIntoSql pg c
  | .selectInto t q => intoQuerySql pg t q
  | .materialization cmd => materializationSql pg cmd

private def explainSql (opts : List ExplainOption) (childSql : String) : String :=
  "EXPLAIN " ++ (if opts.isEmpty then "" else paren (comma (opts.map ExplainOption.sql)) ++ " ") ++ childSql

private def cursorCommandSql (pg : Bool) : CursorCommand → String
  | .declare d => declarationSql pg d
  | .fetch move d n =>
    let dir := match d with
      | .forward k => "FORWARD " ++ (k.map toString).getD "ALL"
      | .backward k => "BACKWARD " ++ (k.map toString).getD "ALL"
      | .absolute k => "ABSOLUTE " ++ toString k | .relative k => "RELATIVE " ++ toString k
    (if move then "MOVE " else "FETCH ") ++ dir ++ " FROM " ++ quoteName n
  | .close n => "CLOSE " ++ (n.map quoteName).getD "ALL"

private def routineCommandSql (pg : Bool) : RoutineCommand → String
  | .procedureCall cmd => "CALL " ++ targetName cmd.schema cmd.name ++ procedureArgsSql pg cmd
  | .cursor cmd => cursorCommandSql pg cmd
  | .role cmd => cmd.sql
  | .privileges cmd => privilegesSql cmd
  | .maintenance cmd => maintenanceSql cmd
  | .replication cmd => replicationSql (·.toSql pg) cmd
  | .queryInto cmd => queryIntoSql pg cmd
  | .materialization cmd => materializationSql pg cmd
  | .intermediateReturn e => "RETURN " ++ e.toSql pg
  | .transaction cmd => transactionSql cmd
  | .ordinary cmd => withBodySql pg cmd
  | .merge m => mergeSql pg m
  | .withStatement cmd => withStatementSql pg cmd
  | .explainCommand opts child => explainSql opts (explainChildSql pg child)
  | .explain options query =>
    explainSql options (query.toSql pg)
  | .createTable create => createTableSql pg create
  | .alterTable name actions => "ALTER TABLE " ++ quoteName name ++ " " ++ comma (actions.map (fun a => alterSql a pg))
  | .dropTable name ifExists cascade => "DROP TABLE " ++ (if ifExists then "IF EXISTS " else "") ++ quoteName name ++ (if cascade then " CASCADE" else "")

  | .guc cmd => gucSql cmd
  | .transactionControl (.lockTable first rest mode nowait) =>
    "LOCK TABLE " ++ comma ((first :: rest).map relationTargetSql) ++ " IN " ++ mode.sql ++ " MODE" ++
      (if nowait then " NOWAIT" else "")
  | .transactionControl (.setConstraints names deferred) =>
    let qualified := fun (t : ConstraintRef) => String.intercalate "." ((t.database.toList ++ t.schema.toList ++ [t.name]).map quoteName)
    "SET CONSTRAINTS " ++ (names.map (fun (a, xs) => comma ((a :: xs).map qualified))).getD "ALL" ++
      (if deferred then " DEFERRED" else " IMMEDIATE")

  | .truncate command => truncateSql command

  | .utility command => match command with
    | .listen name => "LISTEN " ++ quoteName name
    | .unlisten channel => "UNLISTEN " ++ (channel.map quoteName).getD "*"
    | .notify name payload => "NOTIFY " ++ quoteName name ++
        (payload.map (fun value => ", '" ++ value.replace "'" "''" ++ "'")).getD ""
    | .checkpoint => "CHECKPOINT"
    | .discard target => "DISCARD " ++ match target with
      | .all => "ALL" | .temp => "TEMP" | .plans => "PLANS" | .sequences => "SEQUENCES"


private def routineHeader (schema : Option Name) (name : Name) (arguments : List RoutineArgument)
    (result : RoutineResult) (replace : Bool) (properties : List RoutineProperty)
    (typeColumns : List (RoutineTypePosition × Name)) (writtenTypes : List (RoutineTypePosition × RoutineTargetType)) (defaults : List (Nat × Expr) := []) : String :=
  let typeSql := fun (pos : RoutineTypePosition) (t : DataType) =>
    if let some spelling := writtenTypes.lookup pos then signatureTypeSql spelling else
    t.toSql ++ ((typeColumns.lookup pos).map (fun col => "." ++ quoteName col ++ "%TYPE")).getD ""
  let args := arguments.zipIdx.map fun (arg,i) =>
    (match arg.mode with | .input => "" | .output => "OUT " | .inout => "INOUT " | .variadic => "VARIADIC ") ++ (arg.name.map (fun n => quoteName n ++ " ")).getD "" ++ typeSql (.argument i) arg.type ++
      ((defaults.lookup i).map (fun e => " DEFAULT " ++ e.toSql true)).getD ""
  let decl := match result with
    | .procedure => "PROCEDURE "
    | _ => "FUNCTION "
  let ret := match result with
    | .setOf element => " RETURNS SETOF " ++ typeSql .result element
    | .scalar type => " RETURNS " ++ typeSql .result type
    | .voidFunction => " RETURNS void"
    | .procedure | .inferredOutput => ""
    | .table cols => " RETURNS TABLE " ++ paren (comma (cols.zipIdx.map (fun ((n,t),i) => quoteName n ++ " " ++ typeSql (.tableColumn i) t)))
  "CREATE " ++ (if replace then "OR REPLACE " else "") ++ decl ++ targetName schema name ++
    paren (comma args) ++ ret ++ String.join (properties.map routineOptionSql)

private def statisticsSourceSql : StatisticsSource → String
  | .ordinary src => sourceSql true src
  | .relation t a cols sample =>
    relationTargetSql t ++ (a.map (" AS " ++ quoteName ·)).getD "" ++ (if cols.isEmpty then "" else nameList cols) ++
      (sample.map (fun s => " TABLESAMPLE " ++ String.intercalate "." (s.method.map quoteName) ++
        paren (comma (s.arguments.map (exprSql true))) ++ (s.repeatable.map (fun e => " REPEATABLE " ++ paren (exprSql true e))).getD "")).getD ""
  | .grouped src alias cols => statisticsSourceSql src ++ " AS " ++ quoteName alias ++ (if cols.isEmpty then "" else nameList cols)
  | .join kind l r cond =>
    if cond matches .comma then statisticsSourceSql l ++ ", " ++ statisticsSourceSql r
    else paren (statisticsSourceSql l ++ " " ++ (if cond matches .natural then "NATURAL " else "") ++
      joinSql kind ++ " " ++ statisticsSourceSql r ++ match cond with
        | .none | .natural | .comma => ""
        | .on e => " ON " ++ exprSql true e
        | .using ns => " USING " ++ nameList ns)

private def statisticsSql (cmd : StatisticsDDL) : String :=
  let full := fun (ns : List Name) => String.intercalate "." (ns.map quoteName)
  let create := fun (ns : List Name) (conditional : Bool) (kinds : List Name) (elements : List StatisticsElement) =>
    "CREATE STATISTICS" ++ (if conditional then " IF NOT EXISTS" else "") ++
      (if ns.isEmpty then "" else " " ++ full ns) ++
      (if kinds.isEmpty then "" else " " ++ paren (comma (kinds.map quoteName))) ++
      " ON " ++ comma (elements.map fun | .column n => quoteName n | .expression e => paren (exprSql true e)) ++
      " FROM "
  match cmd with
  | .alter ns conditional target =>
    "ALTER STATISTICS " ++ (if conditional then "IF EXISTS " else "") ++ full ns ++
      " SET STATISTICS " ++ toString target
  | .create ns cond kinds els src => create ns cond kinds els ++ sourceSql true src
  | .createSources ns cond kinds els srcs => create ns cond kinds els ++ comma (srcs.map statisticsSourceSql)

private def policySql (p : PolicyDDL) : String :=
  let head := (if p.definition.isSome then "CREATE" else "ALTER") ++ " POLICY " ++ quoteName p.name ++
    " ON " ++ String.intercalate "." ((p.schema.toList ++ [p.table]).map quoteName)
  let mode := p.definition.map fun (permissive,cmd) =>
    (if permissive then " AS PERMISSIVE" else " AS RESTRICTIVE") ++ " FOR " ++
      match cmd with | .all => "ALL" | .select => "SELECT" | .insert => "INSERT" | .update => "UPDATE" | .delete => "DELETE"
  head ++ mode.getD "" ++ (p.roles.map (fun rs => " TO " ++ comma (rs.map roleSql))).getD "" ++
    (p.usingExpr.map (fun e => " USING " ++ paren (exprSql true e))).getD "" ++
    (p.checkExpr.map (fun e => " WITH CHECK " ++ paren (exprSql true e))).getD ""

private def textSearchSql : TextSearchEdit → String
  | .dictionary r opts =>
    let optionSql := fun (o : Name × MaintenanceValue) => quoteName o.1 ++ match o.2 with
      | .omitted => "" | .text s => " = " ++ quoteText s
      | .integer n => " = " ++ toString n | .numeric s => " = " ++ s
    "ALTER TEXT SEARCH DICTIONARY " ++ refSql r ++ " " ++ paren (comma (opts.map optionSql))
  | .configuration r edit =>
    let tokens := fun (ns : List Name) => " FOR " ++ comma (ns.map quoteName)
    "ALTER TEXT SEARCH CONFIGURATION " ++ refSql r ++ match edit with
      | .assign override ns ds => (if override then " ALTER" else " ADD") ++ " MAPPING" ++ tokens ns ++ " WITH " ++ comma (ds.map refSql)
      | .drop skip ns => " DROP MAPPING" ++ (if skip then " IF EXISTS" else "") ++ tokens ns
      | .replace ns a b => " ALTER MAPPING" ++ (if ns.isEmpty then "" else tokens ns) ++ " REPLACE " ++ refSql a ++ " WITH " ++ refSql b

private def copySql (pg : Bool) (cmd : CopyCommand) : String :=
  let target := match cmd.subject with
    | .selectInto persistence id q => paren (intoQuerySql pg ⟨persistence,id⟩ q)
    | .relation id cols => refSql id ++ (if cols.isEmpty then "" else " " ++ nameList cols)
    | .statement q => paren (withBodySql pg q)
    | .merge m => paren (mergeSql pg m)
    | .mutation tree => paren (mutationTreeSql pg tree)
  let channel := match cmd.endpoint with
    | .stdin => "STDIN" | .stdout => "STDOUT"
    | .file path => quoteText path | .program text => "PROGRAM " ++ quoteText text
  let optionSql := fun (item : Name × CopyValue) => quoteName item.1 ++ match item.2 with
    | .all => " *"
    | .names ns => " " ++ paren (comma (ns.map quoteText))
    | .scalar .omitted => ""
    | .scalar (.text text) => " " ++ quoteText text
    | .scalar (.integer n) => " " ++ toString n
    | .scalar (.numeric n) => " " ++ n
  "COPY " ++ target ++ (if cmd.fromInput then " FROM " else " TO ") ++ channel ++
    (if cmd.options.isEmpty then "" else " WITH " ++ paren (comma (cmd.options.map optionSql))) ++
    (cmd.predicate.map (fun e => " WHERE " ++ exprSql pg e)).getD ""

private def domainDefaultSql : DomainDefault → String
  | .integer i => toString i | .quoted s => quoteText s | .null => "NULL"

private def checkSql (n : Name) (p : DomainPredicate) : String :=
  let condition := match p with
    | .isNull neg => if neg then "IS NOT NULL" else "IS NULL"
    | .compare op i => op.toSql ++ " " ++ toString i
  "CONSTRAINT " ++ quoteName n ++ " CHECK (VALUE " ++ condition ++ ")"

private def writtenIndexSql (pg : Bool) (c : CreateIndexDefinition) : String :=
  "CREATE " ++ (if c.unique then "UNIQUE " else "") ++ "INDEX " ++
    (if c.concurrently then "CONCURRENTLY " else "") ++ (if c.ifNotExists then "IF NOT EXISTS " else "") ++
    (c.name.map (fun n => quoteName n ++ " ")).getD "" ++ "ON " ++ relationTargetSql c.target ++
    (c.method.map (" USING " ++ quoteName ·)).getD "" ++ " " ++ paren (comma (c.keys.map (indexKeySql pg))) ++
    (if c.includes.isEmpty then "" else " INCLUDE " ++ paren (comma (c.includes.map (indexKeySql pg)))) ++
    (c.nullsNotDistinct.map (fun b => if b then " NULLS NOT DISTINCT" else " NULLS DISTINCT")).getD "" ++
    (if c.storage.isEmpty then "" else " WITH " ++ indexParametersSql c.storage) ++
    (c.tablespace.map (" TABLESPACE " ++ quoteName ·)).getD "" ++
    (c.predicate.map (" WHERE " ++ exprSql pg ·)).getD ""



private def callableDefinitionSql : CallableDefinition → String
  | .operator o opts =>
    "CREATE OPERATOR " ++ operatorPathSql o ++ " " ++ definitionOptionsSql opts
  | .aggregate repl names args opts =>
    let arg := fun (a : RoutineTargetArg) =>
      (match a.mode with | .unspecified => "" | .input => "IN " | .output => "OUT "
                         | .inout => "INOUT " | .variadic => "VARIADIC ") ++
      (a.name.map (fun n => quoteName n ++ " ")).getD "" ++ signatureTypeSql a.type
    let signature := match args with
      | .legacy => ""
      | .arguments direct ordered =>
        paren (match ordered with
          | none => if direct.isEmpty then "*" else comma (direct.map arg)
          | some xs => (if direct.isEmpty then "" else comma (direct.map arg) ++ " ") ++ "ORDER BY " ++ comma (xs.map arg))
    "CREATE " ++ (if repl then "OR REPLACE " else "") ++ "AGGREGATE " ++
      String.intercalate "." (names.map quoteName) ++ signature ++ " " ++ definitionOptionsSql opts

private def structuredTypeSql (c : StructuredTypeDDL) : String :=
  let path := fun (ns : List Name) => String.intercalate "." (ns.map quoteName)
  let fieldType := fun (col : CompositeAttributeDefinition) =>
    signatureTypeSql col.type ++ (col.collation.map (" COLLATE " ++ path ·)).getD ""
  match c with
  | .alterComposite ns cmds =>
    let command := fun (c : CompositeAttributeCommand) =>
      (match c.edit with
       | .add f => "ADD ATTRIBUTE " ++ quoteName f.name ++ " " ++ fieldType f
       | .drop n g => "DROP ATTRIBUTE " ++ (if g then "IF EXISTS " else "") ++ quoteName n
       | .change f => "ALTER ATTRIBUTE " ++ quoteName f.name ++ " TYPE " ++ fieldType f) ++
      (if c.cascade then " CASCADE" else " RESTRICT")
    "ALTER TYPE " ++ path ns ++ " " ++ comma (cmds.map command)
  | .range ns opts => "CREATE TYPE " ++ path ns ++ " AS RANGE " ++ definitionOptionsSql opts
  | .composite ns cols => "CREATE TYPE " ++ path ns ++ " AS " ++ paren (comma (cols.map fun col =>
      quoteName col.name ++ " " ++ fieldType col))

private def baseTypeSql (c : BaseTypeDDL) : String :=
  let target := String.intercalate "." (c.target.map quoteName)
  match c.edit with
  | .shell => "CREATE TYPE " ++ target
  | .define opts => "CREATE TYPE " ++ target ++ " " ++ definitionOptionsSql opts
  | .settings opts => "ALTER TYPE " ++ target ++ " SET " ++ definitionOptionsSql opts

private def domainAlterSql (a : DomainAlter) : String :=
  match a with
    | .defaultValue none => "DROP DEFAULT" | .defaultValue (some v) => "SET DEFAULT " ++ domainDefaultSql v
    | .nullability b => if b then "SET NOT NULL" else "DROP NOT NULL"
    | .addCheck n p skip => "ADD " ++ checkSql n p ++ (if skip then " NOT VALID" else "")
    | .validate n => "VALIDATE CONSTRAINT " ++ quoteName n
    | .dropCheck n g cascade => "DROP CONSTRAINT " ++ (if g then "IF EXISTS " else "") ++ quoteName n ++ (if cascade then " CASCADE" else " RESTRICT")

private def typeDefinitionSql (cmd : TypeDefinition) : String :=
  let id := targetName cmd.schema cmd.name
  match cmd.action with
  | .createDomain t clauses =>
    "CREATE DOMAIN " ++ id ++ " AS " ++ t.toSql ++ String.join (clauses.map fun c => match c with
      | .nullability neg => if neg then " NOT NULL" else " NULL"
      | .defaultValue v => " DEFAULT " ++ domainDefaultSql v
      | .check n p => " " ++ checkSql n p)
  | .alterDomain a => "ALTER DOMAIN " ++ id ++ " " ++ domainAlterSql a
  | .createComposite fields => "CREATE TYPE " ++ id ++ " AS " ++ paren (comma (fields.map fun (n,t) => quoteName n ++ " " ++ t.toSql))
  | .alterComposite edit casc => "ALTER TYPE " ++ id ++ " " ++ (match edit with
    | .add n t => "ADD ATTRIBUTE " ++ quoteName n ++ " " ++ t.toSql
    | .drop n g => "DROP ATTRIBUTE " ++ (if g then "IF EXISTS " else "") ++ quoteName n
    | .change n t => "ALTER ATTRIBUTE " ++ quoteName n ++ " SET DATA TYPE " ++ t.toSql) ++ (if casc then " CASCADE" else " RESTRICT")
  | .storage n => "ALTER TYPE " ++ id ++ " SET (STORAGE = " ++ quoteName n ++ ")"

private def ftOptions (opts : List (Name × String)) :=
  if opts.isEmpty then "" else " OPTIONS " ++ paren (comma (opts.map fun (n,v) => quoteName n ++ " " ++ quoteText v))

private def opTypesSql (ts : List DataType) := paren (comma (ts.map DataType.toSql))
private def opRefSql (r : OpMemberRef) := targetName r.schema r.name

private def operatorIdentitySql (id : OperatorIdentity DataType) :=
  (id.ref.schema.map (fun ns => quoteName ns ++ ".")).getD "" ++ id.ref.name ++ " " ++
    paren (comma ([id.left,id.right].map (fun t => (t.map DataType.toSql).getD "NONE")))

private def aggregateIdentitySql (id : AggregateIdentity DataType) :=
  let args := comma (id.direct.map DataType.toSql)
  opRefSql id.ref ++ paren (match id.ordered with
    | none => if id.direct.isEmpty then "*" else args
    | some xs => (if args.isEmpty then "" else args ++ " ") ++ "ORDER BY " ++ comma (xs.map DataType.toSql))

private def writtenOperatorIdentitySql (id : WrittenOperatorIdentity) :=
  let args := [id.left,id.right].map fun t => (t.map signatureTypeSql).getD "NONE"
  operatorPathSql id.path ++ " " ++ paren (comma args)

private def operatorObjectSql : WrittenOperatorObjectDDL → String
  | .dropOperatorDefinitions g c ids =>
    "DROP OPERATOR " ++ (if g then "IF EXISTS " else "") ++ comma (ids.map writtenOperatorIdentitySql) ++
      (if c then " CASCADE" else "")
  | .alterDefinition w => "ALTER OPERATOR " ++ writtenOperatorIdentitySql w.target ++ " SET " ++ definitionOptionsSql w.options
  | .alter id options => "ALTER OPERATOR " ++ operatorIdentitySql id ++ " SET " ++ paren (comma (options.map (fun o =>
      quoteName o.name ++ " = " ++ (o.function.map opRefSql).getD "NONE")))
  | .dropOperators g c ids => "DROP OPERATOR " ++ (if g then "IF EXISTS " else "") ++ comma (ids.map operatorIdentitySql) ++ (if c then " CASCADE" else "")
  | .dropAggregateDefinitions g c ids =>
    let target := fun (id : WrittenAggregateIdentity) => routineTargetSql id.path (some id.direct) id.ordered
      (fun a => signatureArgSql a.mode a.name (signatureTypeSql a.type)) true
    "DROP AGGREGATE " ++ (if g then "IF EXISTS " else "") ++ comma (ids.map target) ++ (if c then " CASCADE" else "")
  | .dropAggregates g c ids => "DROP AGGREGATE " ++ (if g then "IF EXISTS " else "") ++ comma (ids.map aggregateIdentitySql) ++ (if c then " CASCADE" else "")

private def familyItemSql : OpFamilyItem DataType → String
  | .storage ty => "STORAGE " ++ ty.toSql
  | .search n op ts => "OPERATOR " ++ toString n ++ " " ++ (op.schema.map (fun ns => quoteName ns ++ ".")).getD "" ++
      op.name ++ (ts.map opTypesSql).getD ""
  | .support n ts fn args => "FUNCTION " ++ toString n ++ " " ++ (ts.map (fun t => opTypesSql t ++ " ")).getD "" ++ opRefSql fn ++ opTypesSql args

private def operatorFamilySql (c : OpFamilyDDL DataType) : String :=
  let name := opRefSql c.object
  let method := " USING " ++ quoteName c.method
  match c.action with
  | .createFamily => "CREATE OPERATOR FAMILY " ++ name ++ method
  | .createClass d ty family xs => "CREATE OPERATOR CLASS " ++ name ++ (if d then " DEFAULT" else "") ++ " FOR TYPE " ++
      ty.toSql ++ method ++ (family.map (fun r => " FAMILY " ++ opRefSql r)).getD "" ++ " AS " ++ comma (xs.map familyItemSql)
  | .add xs => "ALTER OPERATOR FAMILY " ++ name ++ method ++ " ADD " ++ comma (xs.map familyItemSql)
  | .remove xs => "ALTER OPERATOR FAMILY " ++ name ++ method ++ " DROP " ++ comma (xs.map (fun x =>
      (if x.isFunction then "FUNCTION " else "OPERATOR ") ++ toString x.number ++ " " ++ opTypesSql x.types))
  | .drop cls g cascade => "DROP OPERATOR " ++ (if cls then "CLASS " else "FAMILY ") ++ (if g then "IF EXISTS " else "") ++
      name ++ method ++ (if cascade then " CASCADE" else "")

private def foreignFieldSql (c : ForeignField DataType) : String := quoteName c.name ++ " " ++ c.dataType.toSql ++ ftOptions c.options ++
      (c.collation.map (fun names => " COLLATE " ++ String.intercalate "." (names.map quoteName))).getD "" ++
      (c.defaultValue.map (fun i => " DEFAULT " ++ toString i)).getD "" ++ (if c.notNull then " NOT NULL" else "")

private def foreignRelationSql (r : ForeignRelationName) : String :=
  String.intercalate "." (r.path.map quoteName) ++ String.join (r.indirection.map fun
    | .star => ".*" | .field n => "." ++ quoteName n
    | .subscripts values => String.join (values.map (subscriptSql true)))

private def foreignBoundSql : ForeignBound → String
  | .ordinary b => partitionBoundSql true b
  | .hashOptions xs => "FOR VALUES WITH " ++ paren (comma (xs.map fun (k,v) => quoteName k ++ " " ++ toString v))
  | .listWithDefault vals => "FOR VALUES IN " ++ paren (comma (vals.map fun v => (v.map (·.toSql true)).getD "DEFAULT"))
  | .rangeWithDefault a b =>
    let row := fun (xs : List (Option PartitionDatum)) => paren (comma (xs.map fun d => (d.map (partitionDatumSql true)).getD "DEFAULT"))
    "FOR VALUES FROM " ++ row a ++ " TO " ++ row b

private def foreignTableSql : ForeignTableCommand DataType → String
  | .define w =>
    let elements := w.elements.map fun
      | .field f => foreignFieldSql f
      | .table e => tableElementSql true e
      | .columnOptions col rules opts =>
        String.intercalate " " (columnSql col true (ftOptions opts) :: rules.map (tableRuleSql true))
    let declarations := paren (comma elements)
    let head := "CREATE FOREIGN TABLE " ++ (if w.guarded then "IF NOT EXISTS " else "") ++ foreignRelationSql w.target
    let body := match w.origin with
      | .ordinary parents => " " ++ declarations ++ (if parents.isEmpty then "" else " INHERITS " ++ paren (comma (parents.map foreignRelationSql)))
      | .partition parent bound => " PARTITION OF " ++ foreignRelationSql parent ++
        (if w.elements.isEmpty then "" else " " ++ declarations) ++ " " ++ foreignBoundSql bound
    head ++ body ++ " SERVER " ++ quoteName w.server ++ ftOptions w.options
  | .create ns n guarded fields srv opts =>
    let cols := fields.map foreignFieldSql
    "CREATE FOREIGN TABLE " ++ (if guarded then "IF NOT EXISTS " else "") ++ targetName ns n ++ " " ++ paren (comma cols) ++
      " SERVER " ++ quoteName srv ++ ftOptions opts
  | .importSchema remote filter srv dest opts =>
    let selection := match filter with
      | .all => "" | .except ns => " EXCEPT " ++ nameList ns | .limit ns => " LIMIT TO " ++ nameList ns
    "IMPORT FOREIGN SCHEMA " ++ quoteName remote ++ selection ++ " FROM SERVER " ++ quoteName srv ++ " INTO " ++ quoteName dest ++ ftOptions opts

private def ownerObjectSql (target : OwnerTarget) : String :=
  let path := fun (xs : List Name) => String.intercalate "." (xs.map quoteName)
  match target with
  | .named k xs => k.sql ++ " " ++ path xs
  | .typeName d xs => (if d then "DOMAIN " else "TYPE ") ++ path xs
  | .routine k f => k.sql ++ " " ++ targetName f.schema f.name ++ (f.arguments.map opTypesSql).getD ""
  | .aggregate a => "AGGREGATE " ++ aggregateIdentitySql a
  | .operator o => "OPERATOR " ++ operatorIdentitySql o
  | .operatorGroup cls n m => (if cls then "OPERATOR CLASS " else "OPERATOR FAMILY ") ++ opRefSql n ++ " USING " ++ quoteName m
  | .largeObject oid => "LARGE OBJECT " ++ toString oid
  | .writtenLargeObject n => "LARGE OBJECT " ++ n

private def objectRemovalSql (cmd : ObjectRemoval) : String :=
  let (kind,targets) := match cmd.targets with
    | .types domain names => (if domain then "DOMAIN" else "TYPE", names.map signatureTypeSql)
    | .extensions names => ("EXTENSION",names.map quoteName)
    | .named k paths => (k.sql, paths.map (fun ns => String.intercalate "." (ns.map quoteName)))
    | .attached k path n =>
      (match k with | .rule => "RULE" | .trigger => "TRIGGER" | .policy => "POLICY",
       [quoteName n ++ " ON " ++ String.intercalate "." (path.map quoteName)])
    | .relations k concurrent paths => (k.sql ++ (if concurrent then " CONCURRENTLY" else ""),paths.map (fun ns => String.intercalate "." (ns.map quoteName)))
  "DROP " ++ kind ++ (if cmd.ifExists then " IF EXISTS " else " ") ++ comma targets ++
    (if cmd.cascade then " CASCADE" else "")

private def dropTargetSql (t : RoutineTarget) :=
  let steps := String.join (t.indirection.map fun
    | .star => ".*" | .field n => "." ++ quoteName n
    | .subscripts values => String.join (values.map (subscriptSql true)))
  routineTargetSql t.path t.arguments none (fun a =>
    signatureArgSql a.mode a.name (signatureTypeSql a.type)) false steps

private def extendedPrivilegesSql (c : ExtendedPrivileges) : String :=
  let target := match c.targets with
    | .routines k ts =>
      (match k with | .function => "FUNCTION " | .procedure => "PROCEDURE " | .routine => "ROUTINE ") ++ comma (ts.map dropTargetSql)
    | .routinesInSchemas k ns =>
      (match k with | .function => "ALL FUNCTIONS" | .procedure => "ALL PROCEDURES" | .routine => "ALL ROUTINES") ++
        " IN SCHEMA " ++ comma (ns.map quoteName)
    | .parameters ns => "PARAMETER " ++ comma (ns.map fun p => String.intercalate "." (p.map quoteName))
    | .largeObjects oids => "LARGE OBJECT " ++ comma oids
  privilegeActionSql c.edit c.privileges target c.grantees c.grantor

private def writtenFamilySql (c : OperatorFamilyDefinition) : String :=
  let path := fun (ns : List Name) => String.intercalate "." (ns.map quoteName)
  let types := fun (ts : List RoutineTargetType) => paren (comma (ts.map signatureTypeSql))
  let item : OperatorFamilyMember → String
    | .storage t => "STORAGE " ++ signatureTypeSql t
    | .support n assoc f => "FUNCTION " ++ toString n ++ " " ++ (assoc.map (fun a => types a ++ " ")).getD "" ++ dropTargetSql f
    | .operator n op args family =>
      let ident := operatorPathSql op
      "OPERATOR " ++ toString n ++ " " ++ ident ++ (args.map (fun (l,r) =>
        paren ((l.map signatureTypeSql).getD "NONE" ++ ", " ++ (r.map signatureTypeSql).getD "NONE"))).getD "" ++
        (family.map (" FOR ORDER BY " ++ path ·)).getD ""
  let name := path c.name
  let am := " USING " ++ quoteName c.method
  match c.change with
  | .drop cls guarded cascade => "DROP OPERATOR " ++ (if cls then "CLASS " else "FAMILY ") ++
      (if guarded then "IF EXISTS " else "") ++ name ++ am ++ (if cascade then " CASCADE" else "")
  | .createFamily => "CREATE OPERATOR FAMILY " ++ name ++ am
  | .createClass d t fam ms => "CREATE OPERATOR CLASS " ++ name ++ (if d then " DEFAULT" else "") ++
      " FOR TYPE " ++ signatureTypeSql t ++ am ++ (fam.map (" FAMILY " ++ path ·)).getD "" ++ " AS " ++ comma (ms.map item)
  | .add ms => "ALTER OPERATOR FAMILY " ++ name ++ am ++ " ADD " ++ comma (ms.map item)
  | .remove ms => "ALTER OPERATOR FAMILY " ++ name ++ am ++ " DROP " ++ comma (ms.map fun m =>
    (if m.isFunction then "FUNCTION " else "OPERATOR ") ++ toString m.number ++ " " ++ types m.types)

private def routineRemovalSql (cmd : RoutineRemoval) :=
  let kind := match cmd.kind with | .function => "FUNCTION" | .procedure => "PROCEDURE" | .routine => "ROUTINE"
  "DROP " ++ kind ++ " " ++ (if cmd.ifExists then "IF EXISTS " else "") ++
    comma ((cmd.first :: cmd.rest).map dropTargetSql) ++ (if cmd.cascade then " CASCADE" else "")

private def conversionSql (cmd : ConversionDDL) : String := Id.run do
  let pair := fun (a b : RoutineTargetType) => paren (signatureTypeSql a ++ " AS " ++ signatureTypeSql b)
  let guardSql := fun (guarded : Bool) => if guarded then " IF EXISTS" else ""
  let behavior := fun (cascade : Bool) => if cascade then " CASCADE" else ""
  match cmd with
  | .createCast a b method ctx =>
    let how := match method with
      | .inout => " WITH INOUT" | .binary => " WITHOUT FUNCTION" | .function f => " WITH FUNCTION " ++ dropTargetSql f
    return "CREATE CAST " ++ pair a b ++ how ++ match ctx with
      | .explicit => "" | .implicit => " AS IMPLICIT" | .assignment => " AS ASSIGNMENT"
  | .dropCast g a b cascade => return "DROP CAST" ++ guardSql g ++ " " ++ pair a b ++ behavior cascade
  | .createTransform replace t lang f g =>
    let funcs := (f.map (fun x => "FROM SQL WITH FUNCTION " ++ dropTargetSql x)).toList ++
      (g.map (fun x => "TO SQL WITH FUNCTION " ++ dropTargetSql x)).toList
    return (if replace then "CREATE OR REPLACE" else "CREATE") ++ " TRANSFORM FOR " ++ signatureTypeSql t ++
      " LANGUAGE " ++ quoteName lang ++ " " ++ paren (comma funcs)
  | .dropTransform g t lang cascade =>
    return "DROP TRANSFORM" ++ guardSql g ++ " FOR " ++ signatureTypeSql t ++
      " LANGUAGE " ++ quoteName lang ++ behavior cascade

private def writtenRoutineSql (k : LabelRoutineKind) (ns : List Name) (ds os : Option (List RoutineTargetArg)) :=
  k.sql ++ " " ++ routineTargetSql ns ds os
      (fun a => signatureArgSql a.mode a.name (signatureTypeSql a.type)) (k == .aggregate)

private def objectReferenceSql (target : ObjectReference) : String :=
  let path := fun (ids : List Name) => String.intercalate "." (ids.map quoteName)
  match target with
  | .named k ns => k.sql ++ " " ++ path ns
  | .routine k ns args ordered => routineReferenceSql k ns args ordered
  | .typeName d t => (if d then "DOMAIN " else "TYPE ") ++ signatureTypeSql t
  | .writtenRoutine k ns ds os => writtenRoutineSql k ns ds os
  | .writtenOperator id => "OPERATOR " ++ writtenOperatorIdentitySql id
  | .operator id => "OPERATOR " ++ operatorIdentitySql id
  | .shortOperator ref t => "OPERATOR " ++ (ref.schema.map (fun ns => quoteName ns ++ ".")).getD "" ++ ref.name ++ " (" ++ t.toSql ++ ")"
  | .operatorGroup cls ref method => ownerObjectSql (.operatorGroup cls ref method)
  | .largeObject n => "LARGE OBJECT " ++ n
  | .cast a b => "CAST (" ++ signatureTypeSql a ++ " AS " ++ signatureTypeSql b ++ ")"
  | .transform t lang => "TRANSFORM FOR " ++ signatureTypeSql t ++ " LANGUAGE " ++ quoteName lang
  | .attached k parent n =>
    (match k with | .rule => "RULE " | .trigger => "TRIGGER " | .policy => "POLICY ") ++ quoteName n ++ " ON " ++ path parent
  | .constraint d parent n => "CONSTRAINT " ++ quoteName n ++ (if d then " ON DOMAIN " else " ON ") ++ path parent

private def renameSql : RenameCommand → String
  | .reservedRole alias old fresh =>
    let k := match alias with | .role => "ROLE" | .user => "USER" | .group => "GROUP"
    "ALTER " ++ k ++ " " ++ roleSql old ++ " RENAME TO " ++ roleSql fresh
  | .rename target fresh =>
    let path := fun (ns : List Name) => String.intercalate "." (ns.map quoteName)
    let guardSql := fun (b : Bool) => if b then " IF EXISTS " else " "
    let toName := " TO " ++ quoteName fresh
    let action := match target with
      | .catalog t => ownerObjectSql t ++ " RENAME" ++ toName
      | .writtenRoutine k ns ds os => writtenRoutineSql k ns ds os ++ " RENAME" ++ toName
      | .routine k ns args ordered => routineReferenceSql k ns args ordered ++ " RENAME" ++ toName
      | .relation k g r member =>
        let obj := match k with | .table => "TABLE" | .index => "INDEX" | .view => "VIEW"
                                | .foreignTable => "FOREIGN TABLE" | .materializedView => "MATERIALIZED VIEW" | .sequence => "SEQUENCE"
        let item := match member with | .relation => "" | .column n => " COLUMN " ++ quoteName n
                                      | .constraint n => " CONSTRAINT " ++ quoteName n
        obj ++ guardSql g ++ relationTargetSql r ++ " RENAME" ++ item ++ toName
      | .attached k g ns n =>
        let obj := match k with | .rule => "RULE" | .trigger => "TRIGGER" | .policy => "POLICY"
        obj ++ guardSql g ++ quoteName n ++ " ON " ++ path ns ++ " RENAME" ++ toName
      | .typeMember domain ns n cascade =>
        (if domain then "DOMAIN " else "TYPE ") ++ path ns ++ (if domain then " RENAME CONSTRAINT " else " RENAME ATTRIBUTE ") ++
          quoteName n ++ toName ++ (if cascade then " CASCADE" else "")
    "ALTER " ++ action

private def plRowSourceSql (pg : Bool) : PLRowSource → String
  | .mutationRows tree => mutationTreeSql pg tree
  | .statement cmd => withBodySql pg cmd
  | .withCommand cmd => withStatementSql pg cmd
  | .setting cmd => gucSql cmd
  | .dynamic cmd args => "EXECUTE " ++ plCommandSql pg cmd ++ plUsingSql pg args
  | .plan opts q => explainSql opts (q.toSql pg)

private def plCursorActionSql (pg : Bool) (name : String) : PLCursorAction → String
  | .openCursor => "OPEN " ++ name
  | .openWith actuals => "OPEN " ++ name ++ plActualSql pg actuals
  | .closeCursor => "CLOSE " ++ name
  | .move m => "MOVE " ++ plMotionSql pg m ++ " FROM " ++ name
  | .fetchFields m targets => "FETCH " ++ plMotionSql pg m ++ " FROM " ++ name ++ " INTO " ++ comma (targets.map plTargetSql)
  | .fetchQualified m targets => "FETCH " ++ plMotionSql pg m ++ " FROM " ++ name ++ " INTO " ++ comma (targets.map plLoopTargetSql)
  | .fetch m targets => "FETCH " ++ plMotionSql pg m ++ " FROM " ++ name ++ " INTO " ++ comma (targets.map quoteName)

private def plSpecifiedSql (pg : Bool) (n ty : String) (coll : Option (List Name))
    (constant notNull : Bool) (initial : Option (Expr ⊕ Query)) : String :=
  quoteName n ++ (if constant then " CONSTANT " else " ") ++ ty ++
    (coll.map (fun ns => " COLLATE " ++ String.intercalate "." (ns.map quoteName))).getD "" ++
    (if notNull then " NOT NULL" else "") ++ (initial.map (fun v => " := " ++ match v with
      | .inl e => e.toSql pg | .inr q => ((q.toSql pg).dropPrefix "SELECT ").toString)).getD "" ++ "; "

private def plCursorTypeSql : PLCursorType → String
  | .ordinary t => t.toSql
  | .rowType ns t => targetName ns t ++ "%ROWTYPE"
  | .typeRef parts => String.intercalate "." (parts.map quoteName) ++ "%TYPE"

private def plDeclarationSql (pg : Bool) : PLDeclaration → String
  | .specified n t coll constant notNull initial =>
    plSpecifiedSql pg n (objectTypeSql t) coll constant notNull initial
  | .rowSpecified n schema table coll constant notNull initial =>
    plSpecifiedSql pg n (targetName schema table ++ "%ROWTYPE") coll constant notNull initial
  | .anchoredCursor n scroll source formals =>
    quoteName n ++ (scroll.map (fun b => if b then " SCROLL" else " NO SCROLL")).getD "" ++
      " CURSOR" ++ paren (comma (formals.map fun (a,t) => quoteName a ++ " " ++ plCursorTypeSql t)) ++
      " FOR " ++ plRowSourceSql pg source ++ "; "
  | .misplacedLabel n => "<<" ++ quoteName n ++ ">> "
  | .aliasVar n parts => quoteName n ++ " ALIAS FOR " ++ String.intercalate "." (parts.map quoteName) ++ "; "
  | .rowType n schema table => quoteName n ++ " " ++ targetName schema table ++ "%ROWTYPE; "
  | .recordVar n => quoteName n ++ " RECORD; "
  | .cursorStatement n scroll source formals => quoteName n ++ (scroll.map (fun b => if b then " SCROLL" else " NO SCROLL")).getD "" ++
      " CURSOR" ++ (if formals.isEmpty then "" else paren (comma (formals.map fun (n,t) => quoteName n ++ " " ++ t.toSql))) ++
      " FOR " ++ plRowSourceSql pg source ++ "; "
  | .cursor n scroll q formals => quoteName n ++ (scroll.map (fun b => if b then " SCROLL" else " NO SCROLL")).getD "" ++
      " CURSOR" ++ (if formals.isEmpty then "" else paren (comma (formals.map fun (n,t) => quoteName n ++ " " ++ t.toSql))) ++
      " FOR " ++ q.toSql pg ++ "; "
  | .typeRef n parts constant notNull init coll => quoteName n ++ (if constant then " CONSTANT " else " ") ++
      String.intercalate "." (parts.map quoteName) ++ "%TYPE" ++ (coll.map (fun ns => " COLLATE " ++ String.intercalate "." (ns.map quoteName))).getD "" ++ (if notNull then " NOT NULL" else "") ++
      (init.map (fun e => " := " ++ e.toSql pg)).getD "" ++ "; "
  | .scalar decl => quoteName decl.name ++ (if decl.constant then " CONSTANT " else " ") ++ decl.type.toSql ++
    (if decl.notNull then " NOT NULL" else "") ++
    (decl.initializer.map (fun expr => " := " ++ expr.toSql pg)).getD "" ++ "; "

private def declarationOptionsSql (clauses : List RoutineClause) (body : Option String) : String :=
  let opts := clauses.map fun
    | .source b => " AS " ++ quoteText (body.getD b.first) ++ (b.second.map (fun v => ", " ++ quoteText v)).getD ""
    | .language n => " LANGUAGE " ++ quoteName n
    | .window => " WINDOW"
    | .property p => routineOptionSql p
    | .transforms ts => " TRANSFORM " ++ comma (ts.map (fun t => "FOR TYPE " ++ t.toSql))
    | .writtenTransforms ts => " TRANSFORM " ++ comma (ts.map (fun t => "FOR TYPE " ++ signatureTypeSql t))
  String.join opts

private def sqlRoutineBodySql (pg : Bool) : SQLRoutineBody → String
  | .directReturn e => "RETURN " ++ e.toSql pg
  | .atomic qs ret => "BEGIN ATOMIC " ++
    String.join (qs.map (fun q => routineCommandSql pg q ++ "; ")) ++
    (ret.map (fun e => "RETURN " ++ e.toSql pg ++ "; ")).getD "" ++ "END"
  | .quoted qs => "AS " ++ quoteText (String.intercalate "; " (qs.map (routineCommandSql pg)))

mutual
  private def plSql (pg : Bool) : PLProgram → String
    | .done => ""
    | .configured opts body => compiledBlock opts (plSql pg body)
    | .installRoutine h body next =>
      routineHeader h.schema h.name h.arguments h.result h.replace h.properties h.typeColumns h.writtenTypes h.defaults ++
      " LANGUAGE plpgsql AS " ++ quoteText (if body.options.isEmpty then compiledBlock [] (plSql pg body) else plSql pg body) ++ "; " ++ plSql pg next
    | .sqlStatement cmd next =>
      (match cmd with
       | .sqlRoutine h body =>
         routineHeader h.schema h.name h.arguments h.result h.replace h.properties h.typeColumns h.writtenTypes h.defaults ++
           " LANGUAGE sql " ++ sqlRoutineBodySql pg body
       | .privileges c => privilegesSql c
       | .tablespace c => tablespaceSql c
       | .linkRoutine h clauses =>
         routineHeader h.schema h.name h.arguments h.result h.replace [] h.typeColumns h.writtenTypes h.defaults ++
           declarationOptionsSql clauses none
       | .conversion c => conversionSql c
       | .rejectedSQL sql => sql
       | .foreignTable cmd => foreignTableSql cmd
       | .extension c => extensionSql c
       | .callable c => callableDefinitionSql c
       | .catalog (.extensionMember n add target) => "ALTER EXTENSION " ++ quoteName n ++
           (if add then " ADD " else " DROP ") ++ objectReferenceSql target
       | .catalog (.comment target value) => "COMMENT ON " ++ objectReferenceSql target ++ " IS " ++ (value.map quoteText).getD "NULL"
       | .deallocate n => "DEALLOCATE " ++ (n.map quoteName).getD "ALL"
       | .dropView ns n guard cascade =>
         "DROP VIEW " ++ (if guard then "IF EXISTS " else "") ++ targetName ns n ++
           (if cascade then " CASCADE" else "")
       | .view d => viewDefinitionSql pg d
       | .index c => columnIndexSql c
       | .key c => "ALTER TABLE " ++ targetName c.table.schema c.table.name ++ " ADD " ++
           (c.label.map (fun n => "CONSTRAINT " ++ quoteName n ++ " ")).getD "" ++
           (match c.key with | .primaryKey cols => "PRIMARY KEY " ++ nameList cols | .unique cols => "UNIQUE " ++ nameList cols)
       | .table (.create c) => createTableSql pg c
       | .table (.drop n guard cascade) => "DROP TABLE " ++ (if guard then "IF EXISTS " else "") ++ quoteName n ++ (if cascade then " CASCADE" else "")
       | .truncate c => truncateSql c
       | .maintenance c => maintenanceSql c
       | .queryInto c => queryIntoSql pg c
       | .materialization c => materializationSql pg c
       | .merge m => mergeSql pg m
       | .alterTable name actions => "ALTER TABLE " ++ quoteName name ++ " " ++ comma (actions.map (fun a => alterSql a pg))
       | .setting cmd => gucSql cmd) ++ "; " ++ plSql pg next
    | .routineComment c next =>
      "COMMENT ON " ++ routineReferenceSql c.kind c.path c.arguments c.ordered ++ " IS " ++
        (c.value.map quoteText).getD "NULL" ++ "; " ++ plSql pg next
    | .mutationRows tree dest next =>
      (if dest == .returnRows then "RETURN QUERY " else "") ++ mutationTreeSql pg tree ++
        plDestinationSql dest ++ "; " ++ plSql pg next
    | .writeTree tree into next =>
      mutationTreeSql pg tree ++
        (into.map (fun (strict,targets) =>
          " INTO " ++ (if strict then "STRICT " else "") ++ comma (targets.map plTargetSql))).getD "" ++
        "; " ++ plSql pg next
    | .positioned write cursor next =>
      withBodyTargetSql pg write.clauses.inheritance (write.command false) ++ " WHERE CURRENT OF " ++ quoteName cursor ++
        returningSql write.clauses.returning pg ++
        (write.clauses.into.map (fun (strict,targets) =>
          " INTO " ++ (if strict then "STRICT " else "") ++ comma (targets.map plTargetSql))).getD "" ++
        "; " ++ plSql pg next
    | .fieldInto cmd strict targets next =>
      (match cmd with | .query q => plSelectSql pg q | _ => withBodySql pg cmd) ++ " INTO " ++ (if strict then "STRICT " else "") ++
        comma (targets.map plTargetSql) ++ "; " ++ plSql pg next
    | .qualifiedInto cmd strict targets next =>
      (match cmd with | .query q => plSelectSql pg q | _ => withBodySql pg cmd) ++
        plDestinationSql (.qualifiedInto strict targets) ++ "; " ++ plSql pg next
    | .mutation cmd into next =>
      withBodySql pg cmd ++ (into.map (fun (strict,targets) =>
        " INTO " ++ (if strict then "STRICT " else "") ++ comma (targets.map quoteName))).getD "" ++ "; " ++ plSql pg next
    | .executeSQL cmd args dest next =>
      (if dest == .returnRows then "RETURN QUERY EXECUTE " else "EXECUTE ") ++ plCommandSql pg cmd ++
        plDestinationSql dest ++ plUsingSql pg args ++ "; " ++ plSql pg next
    | .forExecute label targets cmd args body next =>
      (label.map (fun n => "<<" ++ quoteName n ++ ">> ")).getD "" ++ "FOR " ++ comma (targets.map quoteName) ++
        " IN EXECUTE " ++ plCommandSql pg cmd ++ plUsingSql pg args ++ " LOOP " ++ plSql pg body ++ "END LOOP; " ++ plSql pg next
    | .rethrow next => "RAISE; " ++ plSql pg next
    | .handled ds body hs next =>
        (if ds.isEmpty then "" else "DECLARE " ++ String.join (ds.map (plDeclarationSql pg))) ++
          "BEGIN " ++ plSql pg body ++ "EXCEPTION " ++ plHandlersSql pg hs ++ "END; " ++ plSql pg next
    | .diagnosticFields stacked entries next =>
      (if stacked then "GET STACKED DIAGNOSTICS " else "GET DIAGNOSTICS ") ++
        comma (entries.map (fun (dest,d) => plTargetSql dest ++ " = " ++ d.keyword.toUpper)) ++ "; " ++ plSql pg next
    | .qualifiedDiagnostics stacked entries next =>
      (if stacked then "GET STACKED DIAGNOSTICS " else "GET DIAGNOSTICS ") ++
        comma (entries.map (fun (dest,d) => plLoopTargetSql dest ++ " = " ++ d.keyword.toUpper)) ++ "; " ++ plSql pg next
    | .diagnostics stacked entries next =>
      (if stacked then "GET STACKED DIAGNOSTICS " else "GET DIAGNOSTICS ") ++
        String.intercalate ", " (entries.map (fun (n,d) => quoteName n ++ " = " ++ d.keyword.toUpper)) ++ "; " ++ plSql pg next
    | .openRows name scroll source next => "OPEN " ++ quoteName name ++
        (scroll.map (fun v => if v then " SCROLL" else " NO SCROLL")).getD "" ++ " FOR " ++
        plRowSourceSql pg source ++ "; " ++ plSql pg next
    | .openQuery name scroll q next => "OPEN " ++ quoteName name ++
        (scroll.map (fun v => if v then " SCROLL" else " NO SCROLL")).getD "" ++ " FOR " ++
        q.toSql pg ++ "; " ++ plSql pg next
    | .openExecute name scroll cmd args next => "OPEN " ++ quoteName name ++
        (scroll.map (fun v => if v then " SCROLL" else " NO SCROLL")).getD "" ++ " FOR EXECUTE " ++
        plCommandSql pg cmd ++ plUsingSql pg args ++ "; " ++ plSql pg next
    | .qualifiedCursor label n cmd next =>
      let name := quoteName label ++ "." ++ quoteName n
      (match cmd with
       | .action action => plCursorActionSql pg name action
       | .openFor scroll source => "OPEN " ++ name ++ (scroll.map (fun v => if v then " SCROLL" else " NO SCROLL")).getD "" ++
          " FOR " ++ plRowSourceSql pg source) ++ "; " ++ plSql pg next
    | .cursorAction n action next => plCursorActionSql pg (quoteName n) action ++ "; " ++ plSql pg next
    | .forCursor label recordName cursor body next actuals =>
      (label.map (fun n => "<<" ++ quoteName n ++ ">> ")).getD "" ++ "FOR " ++ quoteName recordName ++
         " IN " ++ quoteName cursor ++ plActualSql pg actuals ++ " LOOP " ++ plSql pg body ++ "END LOOP; " ++ plSql pg next
    | .forQualifiedCursor label recordName blockName cursor body next actuals =>
      (label.map (fun n => "<<" ++ quoteName n ++ ">> ")).getD "" ++ "FOR " ++ quoteName recordName ++
         " IN " ++ quoteName blockName ++ "." ++ quoteName cursor ++ plActualSql pg actuals ++ " LOOP " ++ plSql pg body ++ "END LOOP; " ++ plSql pg next
    | .rejectedForQuery label targets sql body next =>
      (label.map (fun n => "<<" ++ quoteName n ++ ">> ")).getD "" ++ "FOR " ++ comma (targets.map quoteName) ++
        " IN " ++ sql ++ " LOOP " ++ plSql pg body ++ "END LOOP; " ++ plSql pg next
    | .forExplain label targets opts q body next =>
      (label.map (fun n => "<<" ++ quoteName n ++ ">> ")).getD "" ++ "FOR " ++ comma (targets.map quoteName) ++
        " IN EXPLAIN " ++ (if opts.isEmpty then "" else paren (comma (opts.map ExplainOption.sql)) ++ " ") ++
        q.toSql pg ++ " LOOP " ++ plSql pg body ++ "END LOOP; " ++ plSql pg next
    | .forRows label targets source body next =>
      let sql := plRowSourceSql pg source
      (label.map (fun n => "<<" ++ quoteName n ++ ">> ")).getD "" ++ "FOR " ++ comma (targets.map plTargetSql) ++
        " IN " ++ sql ++ " LOOP " ++ plSql pg body ++ "END LOOP; " ++ plSql pg next
    | .forQualifiedRows label targets source body next =>
      let sql := plRowSourceSql pg source
      (label.map (fun n => "<<" ++ quoteName n ++ ">> ")).getD "" ++ "FOR " ++ comma (targets.map plLoopTargetSql) ++
        " IN " ++ sql ++ " LOOP " ++ plSql pg body ++ "END LOOP; " ++ plSql pg next
    | .forEachTargets label targets slice array body next =>
      (label.map (fun n => "<<" ++ quoteName n ++ ">> ")).getD "" ++ "FOREACH " ++ comma (targets.map plTargetSql) ++
        (if slice == 0 then "" else " SLICE " ++ toString slice) ++ " IN ARRAY " ++ array.toSql pg ++
        " LOOP " ++ plSql pg body ++ "END LOOP; " ++ plSql pg next
    | .forQualifiedEach label targets slice array body next =>
      (label.map (fun n => "<<" ++ quoteName n ++ ">> ")).getD "" ++ "FOREACH " ++ comma (targets.map plLoopTargetSql) ++
        (if slice == 0 then "" else " SLICE " ++ toString slice) ++ " IN ARRAY " ++ array.toSql pg ++
        " LOOP " ++ plSql pg body ++ "END LOOP; " ++ plSql pg next
    | .forQuery label targets q body next =>
      (label.map (fun n => "<<" ++ quoteName n ++ ">> ")).getD "" ++ "FOR " ++ comma (targets.map quoteName) ++
        " IN " ++ q.toSql pg ++ " LOOP " ++ plSql pg body ++ "END LOOP; " ++ plSql pg next
    | .forEach label target slice array body next remaining =>
      (label.map (fun n => "<<" ++ quoteName n ++ ">> ")).getD "" ++ "FOREACH " ++ comma ((target :: remaining).map quoteName) ++
        (if slice == 0 then "" else " SLICE " ++ toString slice) ++ " IN ARRAY " ++ array.toSql pg ++
        " LOOP " ++ plSql pg body ++ "END LOOP; " ++ plSql pg next
    | .forRange label indexName reverse first last step body next =>
      (label.map (fun n => "<<" ++ quoteName n ++ ">> ")).getD "" ++
        "FOR " ++ quoteName indexName ++ " IN " ++ (if reverse then "REVERSE " else "") ++
        first.toSql pg ++ " .. " ++ last.toSql pg ++ (step.map (fun e => " BY " ++ e.toSql pg)).getD "" ++
        " LOOP " ++ plSql pg body ++ "END LOOP; " ++ plSql pg next
    | .loopStmt label condition body next =>
      (label.map (fun name => "<<" ++ quoteName name ++ ">> ")).getD "" ++
        (condition.map (fun e => "WHILE " ++ e.toSql pg ++ " ")).getD "" ++
        "LOOP " ++ plSql pg body ++ "END LOOP; " ++ plSql pg next
    | .transfer continuing target condition next =>
      (if continuing then "CONTINUE" else "EXIT") ++ (target.map (fun n => " " ++ quoteName n)).getD "" ++
        (condition.map (fun e => " WHEN " ++ e.toSql pg)).getD "" ++ "; " ++ plSql pg next
    | .skip next => "NULL; " ++ plSql pg next
    | .assignPath target e next =>
      mutationColumnSql pg target ++ " := " ++ e.toSql pg ++ "; " ++ plSql pg next
    | .assignSubscript n f indices e next =>
      quoteName n ++
        (f.map (fun field => "." ++ quoteName field)).getD "" ++ String.join (indices.map (subscriptSql pg)) ++
        " := " ++ e.toSql pg ++ "; " ++ plSql pg next
    | .assignField n f e next => quoteName n ++ "." ++ quoteName f ++ " := " ++ e.toSql pg ++ "; " ++ plSql pg next
    | .assign name value next => quoteName name ++ " := " ++ value.toSql pg ++ "; " ++ plSql pg next
    | .declared locals body next =>
      "DECLARE " ++ String.join (locals.map (plDeclarationSql pg)) ++ "BEGIN " ++ plSql pg body ++
        "END; " ++ plSql pg next
    | .raiseStructured level form options next =>
      let head := match form with
        | .named n => " " ++ quoteName n
        | .sqlstate code => " SQLSTATE " ++ quoteText code
        | .format message args => " " ++ quoteText message ++ String.join (args.map (fun e => ", " ++ e.toSql pg))
        | .optionsOnly => ""
      let opts := options.map fun (k,e) => k.keyword ++ " = " ++ e.toSql pg
      "RAISE " ++ level.keyword ++ head ++ (if opts.isEmpty then "" else " USING " ++ comma opts) ++ "; " ++ plSql pg next
    | .raiseMessage level message args next =>
      "RAISE " ++ level.keyword ++ " " ++ quoteText message ++
        String.join (args.map (fun e => ", " ++ e.toSql pg)) ++ "; " ++ plSql pg next
    | .assertion condition message next =>
      "ASSERT " ++ condition.toSql pg ++ (message.map (fun e => ", " ++ e.toSql pg)).getD "" ++ "; " ++ plSql pg next
    | .returnNextOutputs next => "RETURN NEXT; " ++ plSql pg next
    | .returnNext value next => "RETURN NEXT " ++ value.toSql pg ++ "; " ++ plSql pg next
    | .returnIntoRelation target q next => "RETURN QUERY " ++ intoQuerySql pg target q ++ "; " ++ plSql pg next
    | .returnRows q next => "RETURN QUERY " ++ q.toSql pg ++ "; " ++ plSql pg next
    | .intoRows q strict targets next => plSelectSql pg q ++ " INTO " ++ (if strict then "STRICT " else "") ++
        comma (targets.map quoteName) ++ "; " ++ plSql pg next
    | .returnQuery value condition next => "RETURN QUERY SELECT " ++ value.toSql pg ++
        (condition.map (fun e => " WHERE " ++ e.toSql pg)).getD "" ++ "; " ++ plSql pg next
    | .returnSource q next => "RETURN " ++ ((q.toSql pg).dropPrefix "SELECT ").toString ++ "; " ++ plSql pg next
    | .returnValue value next => "RETURN " ++ value.toSql pg ++ "; " ++ plSql pg next
    | .returnVoid next => "RETURN; " ++ plSql pg next
    | .selectInto values strict targets predicate next =>
      "SELECT " ++ comma (values.map (·.toSql pg)) ++ " INTO " ++ (if strict then "STRICT " else "") ++
        comma (targets.map quoteName) ++ (predicate.map (fun e => " WHERE " ++ e.toSql pg)).getD "" ++
        "; " ++ plSql pg next
    | .performRows q next => performSql pg q ++ "; " ++ plSql pg next
    | .perform value next => "PERFORM " ++ value.toSql pg ++ "; " ++ plSql pg next
    | .namedBlock label ds body next => "<<" ++ quoteName label ++ ">> " ++
        (if ds.isEmpty then "" else "DECLARE " ++ String.join (ds.map (plDeclarationSql pg))) ++
        "BEGIN " ++ plSql pg body ++ "END " ++ quoteName label ++ "; " ++ plSql pg next
    | .block body next => "BEGIN " ++ plSql pg body ++ "END; " ++ plSql pg next
    | .procedureCall cmd next => "CALL " ++ targetName cmd.schema cmd.name ++
        procedureArgsSql pg cmd ++ "; " ++ plSql pg next
    | .anonymous (.configured opts body) next => "DO LANGUAGE plpgsql " ++ quoteText (compiledBlock opts (plSql pg body)) ++
        "; " ++ plSql pg next
    | .anonymous body next => "DO LANGUAGE plpgsql " ++ quoteText (compiledBlock [] (plSql pg body)) ++
        "; " ++ plSql pg next
    | .transaction commit chain next =>
      (if commit then "COMMIT" else "ROLLBACK") ++
        (chain.map (fun c => if c then " AND CHAIN" else " AND NO CHAIN")).getD "" ++ "; " ++ plSql pg next
    | .caseStmt subject arms next => "CASE " ++ (subject.map (fun e => e.toSql pg ++ " ")).getD "" ++
        plCaseSql pg arms ++ "END CASE; " ++ plSql pg next
    | .assignQuery n f q next => quoteName n ++ (f.map (fun field => "." ++ quoteName field)).getD "" ++
        " := " ++ ((querySql pg q).dropPrefix "SELECT ").toString ++ "; " ++ plSql pg next
    | .branchQuery q yes no next =>
      "IF " ++ ((querySql pg q).dropPrefix "SELECT ").toString ++ " THEN " ++ plSql pg yes ++
        (match no with | .done => "" | _ => "ELSE " ++ plSql pg no) ++ "END IF; " ++ plSql pg next
    | .branch condition yes no next =>
      "IF " ++ condition.toSql pg ++ " THEN " ++ plSql pg yes ++
        (match no with | .done => "" | _ => "ELSE " ++ plSql pg no) ++ "END IF; " ++ plSql pg next

  private def plCaseSql (pg : Bool) : PLCaseArms → String
    | .missing => ""
    | .elseArm action => "ELSE " ++ plSql pg action
    | .whenArm terms action rest => "WHEN " ++ comma (terms.map (·.toSql pg)) ++ " THEN " ++
        plSql pg action ++ plCaseSql pg rest

  private def plHandlersSql (pg : Bool) : PLHandlers → String
    | .last cs body => conditionsSql cs ++ plSql pg body
    | .more cs body rest => conditionsSql cs ++ plSql pg body ++ plHandlersSql pg rest
end

private def plBlockSql (pg : Bool) : PLProgram → String
  | .configured opts body => compiledBlock opts (plSql pg body)
  | body => compiledBlock [] (plSql pg body)

private def routineBodySql (pg : Bool) : RoutineBody → String
    | .directReturn e => "RETURN " ++ e.toSql pg
    | .atomic qs r => "BEGIN ATOMIC " ++
      String.join (qs.map (fun q => withBodySql pg q ++ "; ")) ++
      (r.map (fun e => "RETURN " ++ e.toSql pg ++ "; ")).getD "" ++ "END"
    | .atomicCommands qs ret => "BEGIN ATOMIC " ++
      String.join (qs.map (fun q => routineCommandSql pg q ++ "; ")) ++
      (ret.map (fun e => "RETURN " ++ e.toSql pg ++ "; ")).getD "" ++ "END"
    | .quotedCommands qs => "AS " ++ quoteText (String.intercalate "; " (qs.map (routineCommandSql pg)))
    | .quoted qs => "AS " ++ quoteText (String.intercalate "; " (qs.map (fun q => withBodySql pg q)))
    | .plpgsql block => "AS " ++ quoteText (plBlockSql pg block)

private def routineSql (pg : Bool) (r : Routine) : String :=
  let lang := if r.body matches .plpgsql _ then "plpgsql" else "sql"
  routineHeader r.schema r.name r.arguments r.result r.replace r.properties r.typeColumns r.writtenTypes r.defaults ++ " LANGUAGE " ++ lang ++ " " ++ routineBodySql pg r.body

private def schemaHeaderSql (cmd : CreateSchema) : String :=
    "CREATE SCHEMA " ++ (if cmd.ifNotExists then "IF NOT EXISTS " else "") ++ match cmd.target with
      | .named n auth => quoteName n ++ (auth.map (fun r => " AUTHORIZATION " ++ roleSql r)).getD ""
      | .authorization r => "AUTHORIZATION " ++ roleSql r

private def schemaElementSql (pg : Bool) : SchemaElement → String
  | .indexDefinition c => writtenIndexSql pg c
  | .trigger c =>
    let timing := match c.timing with | .before => " BEFORE " | .after => " AFTER " | .insteadOf => " INSTEAD OF "
    let events := c.events.map fun
      | .insert => "INSERT" | .delete => "DELETE" | .truncate => "TRUNCATE"
      | .update ns => if ns.isEmpty then "UPDATE" else "UPDATE OF " ++ comma (ns.map quoteName)
    let attributes := c.attributes.map fun
      | .deferrable true => " DEFERRABLE" | .deferrable false => " NOT DEFERRABLE"
      | .initiallyDeferred true => " INITIALLY DEFERRED" | .initiallyDeferred false => " INITIALLY IMMEDIATE"
      | .notValid => " NOT VALID" | .noInherit => " NO INHERIT"
    let transition := c.transitions.map fun x =>
      (if x.old then " OLD" else " NEW") ++ (if x.table then " TABLE" else " ROW") ++ " AS " ++ quoteName x.name
    let condition := c.condition.map fun w => " WHEN " ++ paren (match w with
      | .expression e => e.toSql pg
      | .rowNull old neg => (if old then "OLD" else "NEW") ++ ".* IS " ++ (if neg then "NOT " else "") ++ "NULL"
      | .compareRows first neg => (if first then "OLD" else "NEW") ++ ".* IS " ++
        (if neg then "NOT " else "") ++ "DISTINCT FROM " ++ (if first then "NEW" else "OLD") ++ ".*")
    "CREATE " ++ (if c.replace then "OR REPLACE " else "") ++ (if c.constraint then "CONSTRAINT " else "") ++
      "TRIGGER " ++ quoteName c.name ++ timing ++ String.intercalate " OR " events ++ " ON " ++ refSql c.relation ++
      (c.fromRelation.map (fun r => " FROM " ++ refSql r)).getD "" ++ String.join attributes ++
      (if transition.isEmpty then "" else " REFERENCING" ++ String.join transition) ++
      (if c.rowLevel then " FOR EACH ROW" else " FOR EACH STATEMENT") ++ condition.getD "" ++
      " EXECUTE FUNCTION " ++ refSql c.function ++ paren (comma (c.arguments.map quoteText))
  | .index cmd => columnIndexSql cmd
  | .view d => viewDefinitionSql pg d
  | .sequence c => c.sql
  | .grant c => privilegesSql c
  | .extendedGrant c => extendedPrivilegesSql c
  | .table c => createTableSql pg c

private def writtenDomainClauseSql (pg : Bool) : WrittenDomainClause → String
  | .rule r => tableRuleSql pg r
  | .key label primary distinct target attrs includes tsp options =>
    let parts := (label.map (fun n => "CONSTRAINT " ++ quoteName n ++ " ")).getD "" ++
      (if primary then "PRIMARY KEY" else "UNIQUE") ++
      (distinct.map (fun b => if b then " NULLS DISTINCT" else " NULLS NOT DISTINCT")).getD ""
    let body := match target with
      | .column => ""
      | .columns ns => " " ++ nameList ns
      | .usingIndex n => " USING INDEX " ++ quoteName n
    parts ++ body ++ constraintIndexSql ⟨includes,options,tsp⟩ ++ (if attrs.isEmpty then "" else " " ++ tableRuleSql pg ⟨none,.keyAttributes,attrs⟩)

private def writtenDomainSql (pg : Bool) (d : WrittenDomain) : String :=
  let name := String.intercalate "." (d.path.map quoteName)
  match d.edit with
  | .create t cs => "CREATE DOMAIN " ++ name ++ " AS " ++ signatureTypeSql t ++
      String.join (cs.map fun c => " " ++ writtenDomainClauseSql pg c)
  | .setDefault e => "ALTER DOMAIN " ++ name ++ " SET DEFAULT " ++ e.toSql pg
  | .add c => "ALTER DOMAIN " ++ name ++ " ADD " ++ writtenDomainClauseSql pg c
  | .alter a => "ALTER DOMAIN " ++ name ++ " " ++ domainAlterSql a

private def columnIdentitySql : ColumnIdentityEdit → String
  | .generated b => "GENERATED " ++ (if b then "ALWAYS" else "BY DEFAULT")
  | .numericRestart v => "RESTART WITH " ++ v
  | .numericLiteral k v => k.sql ++ " " ++ v
  | .logged on => if on then "LOGGED" else "UNLOGGED"
  | .sequenceName path => "SEQUENCE NAME " ++ String.intercalate "." (path.map quoteName)
  | .restart v => "RESTART" ++ (v.map fun n => " WITH " ++ toString n).getD ""
  | .increment n => "INCREMENT BY " ++ toString n | .start n => "START WITH " ++ toString n
  | .cache n => "CACHE " ++ toString n
  | .minimum none => "NO MINVALUE" | .minimum (some n) => "MINVALUE " ++ toString n
  | .maximum none => "NO MAXVALUE" | .maximum (some n) => "MAXVALUE " ++ toString n
  | .cycle b => if b then "CYCLE" else "NO CYCLE"

private def relationConstraintSql (pg : Bool) (c : RelationConstraint) : String := Id.run do
  let label := fun (n : Option Name) => (n.map fun x => "CONSTRAINT " ++ quoteName x ++ " ").getD ""
  let attrs := fun (xs : List AssertionAttribute) => if xs.isEmpty then "" else " " ++ tableRuleSql pg ⟨none,.keyAttributes,xs⟩
  match c with
  | .check r => return tableRuleSql pg r
  | .key n primary distinct target inc atts opts tsp =>
    return writtenDomainClauseSql pg (.key n primary distinct target []) ++
      constraintIndexSql ⟨inc,opts,tsp⟩ ++ attrs atts
  | .foreignKey n cols target keys mode actions atts =>
    return label n ++ "FOREIGN KEY " ++ nameList cols ++ " REFERENCES " ++ foreignRelationSql target ++
      (if keys.isEmpty then "" else " " ++ nameList keys) ++ (mode.map fun v => " MATCH " ++ v.toSql).getD "" ++
      String.join (actions.map fun (d,a) => (if d then " ON DELETE " else " ON UPDATE ") ++ referenceActionSql a) ++ attrs atts
  | .exclusion n am es index pred atts =>
    return label n ++ "EXCLUDE" ++ (am.map fun x => " USING " ++ quoteName x).getD "" ++ " " ++
      paren (comma (es.map (exclusionElementSql pg))) ++ constraintIndexSql index ++
      (pred.map fun e => " WHERE " ++ paren (e.toSql pg)).getD "" ++ attrs atts

private def columnStatisticsSql (a : StatisticColumn) (n : Int) : String :=
  "ALTER COLUMN " ++ (match a with | .named k => quoteName k | .numbered i => toString i) ++
    " SET STATISTICS " ++ toString n

private def relationSettingSql (setting : RelationSetting) : String :=
  let switch := fun (m : EventEnable) => match m with
    | .origin => "ENABLE" | .always => "ENABLE ALWAYS" | .replica => "ENABLE REPLICA" | .disabled => "DISABLE"
  match setting with
  | .trigger sel m => switch m ++ " TRIGGER " ++ (match sel with | .all => "ALL" | .user => "USER" | .named n => quoteName n)
  | .rule n m => switch m ++ " RULE " ++ quoteName n
  | .rowSecurity force enabled => (if force then (if enabled then "FORCE" else "NO FORCE") else
      (if enabled then "ENABLE" else "DISABLE")) ++ " ROW LEVEL SECURITY"
  | .replicaIdentity id => "REPLICA IDENTITY " ++ (match id with
      | .standard => "DEFAULT" | .nothing => "NOTHING" | .full => "FULL" | .index n => "USING INDEX " ++ quoteName n)
  | .withoutOids => "SET WITHOUT OIDS"
  | .logged b => if b then "SET LOGGED" else "SET UNLOGGED"
  | .statistics a n => columnStatisticsSql a n
  | .storage n v => "ALTER COLUMN " ++ quoteName n ++ " SET STORAGE " ++ (v.map quoteName).getD "DEFAULT"
  | .compression n v => "ALTER COLUMN " ++ quoteName n ++ " SET COMPRESSION " ++ (v.map quoteName).getD "DEFAULT"

private def relationAlterStepSql (pg : Bool) (step : RelationAlterStep) : String := Id.run do
  let col := fun (n : Name) => "ALTER COLUMN " ++ quoteName n ++ " "
  match step with
  | .setting value => return relationSettingSql value
  | .statistics a n => return columnStatisticsSql a n
  | .logged enabled => return if enabled then "SET LOGGED" else "SET UNLOGGED"
  | .cluster none => return "SET WITHOUT CLUSTER"
  | .cluster (some index) => return "CLUSTER ON " ++ quoteName index
  | .inherit add parent => return (if add then "INHERIT " else "NO INHERIT ") ++ foreignRelationSql parent
  | .ofType none => return "NOT OF"
  | .ofType (some ns) => return "OF " ++ String.intercalate "." (ns.map quoteName)
  | .column guard el =>
    return "ADD COLUMN " ++ (if guard then "IF NOT EXISTS " else "") ++ match el with
      | .field f => foreignFieldSql f
      | .table e => tableElementSql pg e
      | .columnOptions c rules opts => String.intercalate " " (columnSql c pg (ftOptions opts) :: rules.map (tableRuleSql pg))
  | .changeType n typ coll use =>
    return col n ++ "TYPE " ++ signatureTypeSql typ ++ (coll.map fun ns => " COLLATE " ++ String.intercalate "." (ns.map quoteName)).getD "" ++
      (use.map fun e => " USING " ++ e.toSql pg).getD ""
  | .dropExpression n g => return col n ++ "DROP EXPRESSION" ++ (if g then " IF EXISTS" else "")
  | .addIdentity n b opts => return col n ++ "ADD GENERATED " ++ (if b then "ALWAYS" else "BY DEFAULT") ++ " AS IDENTITY" ++
      (if opts.isEmpty then "" else " " ++ paren (String.intercalate " " (opts.map columnIdentitySql)))
  | .changeIdentity n opts => return col n ++ String.intercalate " " (opts.map fun o =>
      (match o with | .restart _ | .numericRestart _ => "" | _ => "SET ") ++ columnIdentitySql o)
  | .dropIdentity n g => return col n ++ "DROP IDENTITY" ++ (if g then " IF EXISTS" else "")
  | .reloptions n reset opts => return (n.map col).getD "" ++ (if reset then "RESET " else "SET ") ++ paren (comma (opts.map relationOptionSql))
  | .foreignOptions n opts => return (n.map col).getD "" ++ (foreignOptionsSql opts).trimAscii.toString
  | .constraint c => return "ADD " ++ relationConstraintSql pg c
  | .alterConstraint n attrs => return "ALTER CONSTRAINT " ++ quoteName n ++ (if attrs.isEmpty then "" else " " ++ tableRuleSql pg ⟨none,.keyAttributes,attrs⟩)
  | .validateConstraint n => return "VALIDATE CONSTRAINT " ++ quoteName n
  | .dropConstraint n g cascade => return "DROP CONSTRAINT " ++ (if g then "IF EXISTS " else "") ++ quoteName n ++ (if cascade then " CASCADE" else " RESTRICT")
  | .attach child bound => return "ATTACH PARTITION " ++ foreignRelationSql child ++ (bound.map fun b => " " ++ foreignBoundSql b).getD ""
  | .detach child conc fin => return "DETACH PARTITION " ++ foreignRelationSql child ++ (if conc then " CONCURRENTLY" else if fin then " FINALIZE" else "")
  | .owner r => return "OWNER TO " ++ roleSql r
  | .accessMethod n => return "SET ACCESS METHOD " ++ quoteName n
  | .tablespace n => return "SET TABLESPACE " ++ quoteName n
  | .legacy a => return alterSql a pg

private def relationAlterationSql (pg : Bool) (cmd : RelationAlteration) : String :=
  let obj := match cmd.kind with
    | .table => "TABLE" | .foreignTable => "FOREIGN TABLE" | .materializedView => "MATERIALIZED VIEW"
    | .sequence => "SEQUENCE" | .index => "INDEX" | .view => "VIEW"
  "ALTER " ++ obj ++ " " ++ match cmd.target with
  | .allInTablespace src roles dest nowait =>
    "ALL IN TABLESPACE " ++ quoteName src ++ (if roles.isEmpty then "" else " OWNED BY " ++ comma (roles.map roleSql)) ++
      " SET TABLESPACE " ++ quoteName dest ++ (if nowait then " NOWAIT" else "")
  | .relation guard inh name steps =>
    (if guard then "IF EXISTS " else "") ++ (if inh == .only then "ONLY " else "") ++ foreignRelationSql name ++
      (if inh == .explicitDescendants then " *" else "") ++ " " ++ comma (steps.map (relationAlterStepSql pg))

private def routineDeclarationSql (pg : Bool) (r : RoutineDeclaration) (body : Option String := none) : String :=
  routineHeader r.schema r.name r.arguments r.result r.replace [] r.typeColumns r.writtenTypes r.defaults ++ declarationOptionsSql r.clauses body ++
    (if r.hasInlineBody then r.parsedBody.map (fun b => " " ++ routineBodySql pg b) |>.getD "" else "")

private def shallowStatementSql (statement : Statement) (pg : Bool) : String :=
  match statement with
  | .schemaMove cmd =>
    let ref := match cmd.target with
      | .typePath dom path => (if dom then "DOMAIN " else "TYPE ") ++ String.intercalate "." (path.map quoteName)
      | .catalog target => objectReferenceSql target
    "ALTER " ++ ref ++ " SET SCHEMA " ++ quoteName cmd.destination
  | .catalogObject (.comment t v) => "COMMENT ON " ++ objectReferenceSql t ++ " IS " ++ (v.map quoteText).getD "NULL"
  | .catalogObject (.extensionMember n add t) =>
    "ALTER EXTENSION " ++ quoteName n ++ (if add then " ADD " else " DROP ") ++ objectReferenceSql t
  | .sequenceDDL command => command.sql
  | .databaseDDL command => command.sql
  | .callableDefinition cmd => callableDefinitionSql cmd
  | .createCollation c =>
    let path := fun (xs : List Name) => String.intercalate "." (xs.map quoteName)
    "CREATE COLLATION " ++ (if c.ifNotExists then "IF NOT EXISTS " else "") ++ path c.name ++ match c.source with
      | .copy ns => " FROM " ++ path ns
      | .options os => " " ++ definitionOptionsSql os
  | .searchDefinition c => "CREATE TEXT SEARCH " ++ c.kind.sql ++ " " ++
      String.intercalate "." (c.name.map quoteName) ++ " " ++ definitionOptionsSql c.options
  | .structuredType cmd => structuredTypeSql cmd
  | .baseType cmd => baseTypeSql cmd
  | .mutationTree cmd => mutationTreeSql pg cmd
  | .relationAlteration cmd => relationAlterationSql pg cmd
  | .writtenDomain cmd => writtenDomainSql pg cmd
  | .typeDefinition cmd => typeDefinitionSql cmd
  | .executeInto c => executeIntoSql pg c
  | .queryInto c => queryIntoSql pg c
  | .materialization cmd => materializationSql pg cmd
  | .conversionDDL c => conversionSql c
  | .extensionDDL command => extensionSql command
  | .tablespaceDDL command => tablespaceSql command
  | .commentOn command => "COMMENT ON " ++ command.kind.sql ++ " " ++ String.intercalate "." (command.path.map quoteName) ++
      " IS " ++ (command.text.map quoteText).getD "NULL"
  | .defaultPrivileges command => defaultPrivilegesSql command
  | .systemConfig cmd =>
    let name := fun (ns : List Name) => String.intercalate "." (ns.map quoteName)
    match cmd with
    | .resetAll => "ALTER SYSTEM RESET ALL"
    | .reset ns => "ALTER SYSTEM RESET " ++ name ns
    | .set ns values =>
      "ALTER SYSTEM SET " ++ name ns ++ " TO " ++ (values.map (fun vs => comma (vs.map fun
        | .text t => quoteText t | .integer i => toString i | .numeric s => s))).getD "DEFAULT"
  | .statistics cmd => statisticsSql cmd
  | .rowPolicy cmd => policySql cmd
  | .eventTrigger cmd => eventSql cmd
  | .replicationDDL command => replicationSql (·.toSql pg) command
  | .operatorObject c => operatorObjectSql c
  | .writtenOpFamily c => writtenFamilySql c
  | .opFamily c => operatorFamilySql c
  | .foreignTable c => foreignTableSql c
  | .foreignDDL command => foreignSql command
  | .indexMaintenance command => indexMaintenanceSql command
  | .maintenance command => maintenanceSql command
  | .objectPrivileges command => privilegesSql command
  | .extendedPrivileges c => extendedPrivilegesSql c
  | .refreshCollation ref => "ALTER COLLATION " ++ refSql ref ++ " REFRESH VERSION"
  | .loadLibrary filename => "LOAD " ++ quoteText filename
  | .routineProperties cmd => routinePropertySql cmd
  | .alterObject cmd => alterObjectSql cmd
  | .ownedCommand c =>
    let owners := comma (c.sources.map roleSql)
    match c.edit with
    | .reassign recipient => "REASSIGN OWNED BY " ++ owners ++ " TO " ++ roleSql recipient
    | .drop cascade => "DROP OWNED BY " ++ owners ++ (if cascade then " CASCADE" else " RESTRICT")
  | .roleDDL command => command.sql
  | .enumDDL command => command.sql
  | .routineDeclaration r => routineDeclarationSql pg r
  | .quotedRoutine r _ | .atomicRoutine r _ => routineDeclarationSql pg r
  | .doOptions opts => "DO " ++ String.intercalate " " (opts.map fun
    | .language n => "LANGUAGE " ++ quoteName n | .body s => quoteText s)
  | .routine r => routineSql pg r
  | .prepared (.prepare d) =>
    "PREPARE " ++ quoteName d.name ++ (if !d.writtenTypes.isEmpty then paren (comma (d.writtenTypes.map signatureTypeSql))
      else if d.types.isEmpty then "" else paren (comma (d.types.map DataType.toSql))) ++
      " AS " ++ (match d.body with
        | .query q => q.toSql pg | .mutation t => mutationTreeSql pg t | .selectInto dest q => intoQuerySql pg dest q)
  | .prepared (.execute name args) => executeSql pg name args
  | .prepared (.deallocate name) => "DEALLOCATE " ++ (name.map quoteName).getD "ALL"
  | .guc cmd => routineCommandSql pg (.guc cmd)
  | .transactionControl cmd => routineCommandSql pg (.transactionControl cmd)
  | .truncate cmd => routineCommandSql pg (.truncate cmd)
  | .explain options query => routineCommandSql pg (.explain options query)
  | .explainCommand opts child => explainSql opts (explainChildSql pg child)
  | .createAssertion a =>
    let attributes := a.attributes.map fun
      | .deferrable true => " DEFERRABLE" | .deferrable false => " NOT DEFERRABLE"
      | .initiallyDeferred true => " INITIALLY DEFERRED" | .initiallyDeferred false => " INITIALLY IMMEDIATE"
      | .notValid => " NOT VALID" | .noInherit => " NO INHERIT"
    "CREATE ASSERTION " ++ String.intercalate "." ((a.name :: a.remainingNames).map quoteName) ++
      " CHECK " ++ paren (a.condition.toSql pg) ++ String.join attributes
  | .doBlock body => "DO LANGUAGE plpgsql " ++ quoteText (plBlockSql pg body)
  | .query query => query.toSql pg
  | .securityLabel c =>
    let target := match c.target with
      | .named k path => k.sql ++ " " ++ String.intercalate "." (path.map quoteName)
      | .writtenLargeObject n => "LARGE OBJECT " ++ n
      | .writtenType d t => (if d then "DOMAIN " else "TYPE ") ++ signatureTypeSql t
      | .largeObject oid => "LARGE OBJECT " ++ toString oid
      | .typeName d t => (if d then "DOMAIN " else "TYPE ") ++ t.toSql
      | .writtenRoutine k ns ds os => writtenRoutineSql k ns ds os
      | .routine k id => k.sql ++ " " ++ targetName id.schema id.name ++
          (if k == .aggregate && id.arguments == some [] then "(*)" else
            (id.arguments.map (fun ts => paren (comma (ts.map DataType.toSql)))).getD "")
    "SECURITY LABEL" ++ (c.provider.map (fun p => " FOR " ++ quoteText p)).getD "" ++
      " ON " ++ target ++ " IS " ++ (c.label.map quoteText).getD "NULL"
  | .rule c =>
    let acts := c.actions.map fun
      | .statement b => withBodySql pg b
      | .mutation t => mutationTreeSql pg t
      | .notify n payload => "NOTIFY " ++ quoteName n ++ (payload.map (fun v => ", " ++ quoteText v)).getD ""
    let body := match acts with | [] => "NOTHING" | [a] => a | _ => paren (String.intercalate "; " acts)
    "CREATE " ++ (if c.replace then "OR REPLACE " else "") ++ "RULE " ++ quoteName c.name ++ " AS ON " ++
      c.event.sql ++ " TO " ++ refSql c.relation ++ (c.predicate.map (fun e => " WHERE " ++ e.toSql pg)).getD "" ++
      (if c.instead then " DO INSTEAD " else " DO ALSO ") ++ body
  | .relationSettings c =>
    let obj := match c.kind with
      | .table => "TABLE" | .index => "INDEX" | .sequence => "SEQUENCE"
      | .view => "VIEW" | .materializedView => "MATERIALIZED VIEW" | .foreignTable => "FOREIGN TABLE"
    let cmds := c.settings.map relationSettingSql
    let r := c.relation
    "ALTER " ++ obj ++ (if c.ifExists then " IF EXISTS " else " ") ++ (if r.inheritance == .only then "ONLY " else "") ++
      refSql ⟨r.name,r.schema,r.database⟩ ++ (if r.inheritance == .explicitDescendants then " * " else " ") ++ comma cmds
  | .objectRename c => renameSql c
  | .objectOwner c => "ALTER " ++ ownerObjectSql c.target ++ " OWNER TO " ++ roleSql c.recipient
  | .createTrigger c => schemaElementSql pg (.trigger c)
  | .handlerDDL (.language replace trusted n call inlineFn validator) =>
    "CREATE " ++ (if replace then "OR REPLACE " else "") ++ (if trusted then "TRUSTED " else "") ++
      "LANGUAGE " ++ quoteName n ++ " HANDLER " ++ refSql call ++
      (inlineFn.map (fun f => " INLINE " ++ refSql f)).getD "" ++ (validator.map (fun f => " VALIDATOR " ++ refSql f)).getD ""
  | .handlerDDL (.accessMethod table n handler) =>
    "CREATE ACCESS METHOD " ++ quoteName n ++ (if table then " TYPE TABLE" else " TYPE INDEX") ++ " HANDLER " ++ refSql handler
  | .handlerDDL (.conversion preferred n src dst handler) =>
    "CREATE " ++ (if preferred then "DEFAULT " else "") ++ "CONVERSION " ++ refSql n ++ " FOR " ++
      quoteText src ++ " TO " ++ quoteText dst ++ " FROM " ++ refSql handler
  | .textSearch cmd => textSearchSql cmd
  | .copyCommand cmd => copySql pg cmd
  | .merge m => mergeSql pg m
  | .cursor cmd => cursorCommandSql pg cmd
  | .indexDefinition cmd => writtenIndexSql pg cmd
  | .createIndex cmd => schemaElementSql pg (.index cmd)
  | .dropRoutine cmd => routineRemovalSql cmd.asRemoval
  | .objectRemoval cmd => objectRemovalSql cmd
  | .routineRemoval cmd => routineRemovalSql cmd
  | .procedureCall cmd =>
    "CALL " ++ targetName cmd.schema cmd.name ++ procedureArgsSql pg cmd
  | .createSchema cmd => schemaHeaderSql cmd
  | .schemaElements header elements =>
    String.intercalate " " (schemaHeaderSql header :: elements.map (schemaElementSql pg))
  | .misplacedInto (.scalar alias) t q =>
    "SELECT " ++ paren (intoQuerySql pg t q) ++ (alias.map fun n => " AS " ++ quoteName n).getD ""
  | .misplacedInto (.right l op all) t q =>
    paren (querySql pg l) ++ " " ++ setSql op ++ (if all then " ALL " else " ") ++
      paren (intoQuerySql pg t q)
  | .selectInto t q => intoQuerySql pg t q
  | .view (.define d) => schemaElementSql pg (.view d)
  | .view (.create schema name aliases query) =>
    "CREATE VIEW " ++ targetName schema name ++
      (if aliases.isEmpty then "" else " " ++ nameList aliases) ++ " AS " ++ query.toSql pg
  | .view (.drop schema name ifExists cascade) =>
    "DROP VIEW " ++ (if ifExists then "IF EXISTS " else "") ++ targetName schema name ++
      (if cascade then " CASCADE" else "")
  | .twoPhase (.prepare gid) => "PREPARE TRANSACTION " ++ quoteText gid
  | .twoPhase (.finish commit gid) => (if commit then "COMMIT PREPARED " else "ROLLBACK PREPARED ") ++ quoteText gid
  | .transaction cmd => transactionSql cmd
  | .utility cmd => routineCommandSql pg (.utility cmd)
  | .insert i => withBodySql pg (.insert i)
  | .update u => withBodySql pg (.update u)
  | .delete d => withBodySql pg (.delete d)
  | .withStatement cmd => withStatementSql pg cmd
  | .createTable create => routineCommandSql pg (.createTable create)
  | .alterTable name actions => routineCommandSql pg (.alterTable name actions)
  | .dropTable name ifExists cascade => routineCommandSql pg (.dropTable name ifExists cascade)

private def nestedSql (pg : Bool) : Statement → String
  | .quotedRoutine r children => routineDeclarationSql pg r (some (String.intercalate "; " (children.attach.map fun child =>
    have := List.sizeOf_lt_of_mem child.property
    nestedSql pg child.val)))
  | .atomicRoutine r children =>
    routineDeclarationSql pg r ++ " BEGIN ATOMIC " ++ String.join (children.attach.map fun
      | ⟨.command child, h⟩ =>
        have := List.sizeOf_lt_of_mem h
        nestedSql pg child ++ "; "
      | ⟨.returnValue expr, _⟩ => "RETURN " ++ expr.toSql pg ++ "; ") ++ "END"
  | other => shallowStatementSql other pg
termination_by s => sizeOf s
decreasing_by all_goals (simp_all <;> omega)

/-- Keep the non-recursive cases definitionally transparent for the
parameter translation and transaction rendering theorems. -/
private def statementSql (statement : Statement) (pg : Bool) : String :=
  match statement with
  | .quotedRoutine .. | .atomicRoutine .. => nestedSql pg statement
  | other => shallowStatementSql other pg

/-- Canonical SQL retaining the source parameter style. -/
def render (statement : Statement) : String := statementSql statement false ++ ";"
/-- Canonical PostgreSQL SQL: anonymous `?` parameters become numbered `$n`. -/
def renderPostgres (statement : Statement) : String := statementSql statement true ++ ";"

end SQLean.Advanced
