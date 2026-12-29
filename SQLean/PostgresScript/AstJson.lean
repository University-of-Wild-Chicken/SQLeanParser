import SQLean.PostgresGrammar.TypedModes.AstJson

/-! Structured JSON for PostgreSQL statements and embedded language bodies. -/
namespace SQLean.PostgresScript
open Lean Advanced
set_option maxRecDepth 8192

private instance : ToJson (Sum Advanced.Expr Advanced.Query) where
  toJson
    | .inl e => Json.mkObj [("expression",toJson e)]
    | .inr q => Json.mkObj [("query",toJson q)]

deriving instance ToJson for Advanced.OpMemberRef, Advanced.OpFamilyItem, Advanced.DropFamilyItem
deriving instance ToJson for Advanced.OpFamilyAction, Advanced.OpFamilyDDL

deriving instance ToJson for Advanced.OperatorIdentity, Advanced.AggregateIdentity, Advanced.EstimatorSetting
deriving instance ToJson for Advanced.OperatorObjectDDL

deriving instance ToJson for Advanced.ForeignField, Advanced.ImportFilter

deriving instance ToJson for Advanced.TransactionStart, Advanced.IsolationLevel, Advanced.TransactionMode
deriving instance ToJson for Advanced.TwoPhaseCommand, Advanced.TransactionStatement

deriving instance ToJson for Advanced.GucScope, Advanced.ConfigValue, Advanced.GucAssignment
deriving instance ToJson for Advanced.ZoneIntervalField, Advanced.GucZone, Advanced.GucSpecial, Advanced.GucCommand
deriving instance ToJson for Advanced.SystemConfig

deriving instance ToJson for Advanced.ExplainFlag, Advanced.ExplainFormat, Advanced.ExplainArgument
deriving instance ToJson for Advanced.ExplainOption

deriving instance ToJson for Advanced.EventEnable, Advanced.EventFilter, Advanced.EventTriggerDDL

deriving instance ToJson for Advanced.TablePersistence, Advanced.SequenceType, Advanced.SequenceName
deriving instance ToJson for Advanced.SequenceColumn, Advanced.SequenceNumberKind, Advanced.SequenceOption
deriving instance ToJson for Advanced.SequenceDDL

deriving instance ToJson for Advanced.SchemaRole, Advanced.SchemaTarget, Advanced.CreateSchema

deriving instance ToJson for Advanced.PersistentEdit, Advanced.RoleSetting

deriving instance ToJson for Advanced.DatabaseArgument, Advanced.DatabaseOption, Advanced.DatabaseEdit
deriving instance ToJson for Advanced.DatabaseDDL

deriving instance ToJson for Advanced.MembershipFlag, Advanced.MembershipEdit, Advanced.MembershipCommand
deriving instance ToJson for Advanced.MembershipTarget, Advanced.MembershipOptions, Advanced.MembershipList

deriving instance ToJson for Advanced.RoleAlias, Advanced.RoleFlag, Advanced.OwnedEdit, Advanced.OwnedCommand
deriving instance ToJson for Advanced.RoleMemberOption, Advanced.RolePasswordStyle, Advanced.RoleAttribute
deriving instance ToJson for Advanced.RoleEdit, Advanced.RoleDDL

deriving instance ToJson for Advanced.EnumPlacement, Advanced.EnumEdit, Advanced.EnumDDL

deriving instance ToJson for Advanced.IndexColumn, Advanced.CreateIndex

deriving instance ToJson for Advanced.RuleEvent, Advanced.RuleAction, Advanced.RuleDefinition

deriving instance ToJson for Advanced.Assignment, Advanced.InsertSource, Advanced.ConflictTarget
deriving instance ToJson for Advanced.ConflictAction, Advanced.OnConflict, Advanced.IdentityOverride
deriving instance ToJson for Advanced.Insert, Advanced.Update, Advanced.Delete, Advanced.MutationColumnTarget
deriving instance ToJson for Advanced.MutationSet, Advanced.ArrayWriteTarget, Advanced.MergeAction
deriving instance ToJson for Advanced.MergeWhen, Advanced.Merge, Advanced.Column, Advanced.TableConstraint
deriving instance ToJson for Advanced.TableDefinitionRef, Advanced.AssertionAttribute, Advanced.ReferenceAction
deriving instance ToJson for Advanced.IdentityOption, Advanced.ForeignKeyMatch, Advanced.DomainKeyTarget
deriving instance ToJson for Advanced.RelationOptionAtom, Advanced.RelationOption, Advanced.ConstraintIndexOptions
deriving instance ToJson for Advanced.IndexKeyTerm, Advanced.DefinitionValue, Advanced.DefinitionOption
deriving instance ToJson for Advanced.IndexParameter, Advanced.WrittenIndexKey, Advanced.TableClause
deriving instance ToJson for Advanced.TableRule, Advanced.CreateTableElement, Advanced.PartitionDatum
deriving instance ToJson for Advanced.TablePartitionBound, Advanced.ForeignRelationName
deriving instance ToJson for Advanced.ForeignTableElement, Advanced.ForeignBound, Advanced.ForeignTableOrigin
deriving instance ToJson for Advanced.ForeignTableDefinition, Advanced.ForeignTableCommand, Advanced.TableOrigin
deriving instance ToJson for Advanced.TableOnCommit, Advanced.WrittenPartitionKey, Advanced.CreateTableOptions
deriving instance ToJson for Advanced.CreateTable, Advanced.ColumnConstraintKind, Advanced.AlterAction
deriving instance ToJson for Advanced.DiscardTarget, Advanced.UtilityStatement, Advanced.PLLocalDecl
deriving instance ToJson for Advanced.PLConflict, Advanced.PLDirective, Advanced.PLCursorMotion
deriving instance ToJson for Advanced.PLLoopTarget
deriving instance ToJson for Advanced.PLCursorAction, Advanced.PLSeverity, Advanced.PLRaiseOption
deriving instance ToJson for Advanced.PLRaiseForm, Advanced.PLDiagnostic, Advanced.PLCondition, Advanced.WithBody
deriving instance ToJson for Advanced.ConstraintRef, Advanced.IntoPersistence, Advanced.SelectIntoTarget
deriving instance ToJson for Advanced.LabelRoutineKind, Advanced.RenameArgumentMode, Advanced.RenameArgument
deriving instance ToJson for Advanced.TruncateInheritance, Advanced.TruncateTarget, Advanced.MaintenanceValue
deriving instance ToJson for Advanced.MaintenanceOption, Advanced.MaintenanceTarget, Advanced.Maintenance
deriving instance ToJson for Advanced.TruncateTable, Advanced.ViewOptionValue, Advanced.ViewOption
deriving instance ToJson for Advanced.IntoDestination, Advanced.QueryInto, Advanced.MaterializationDDL
deriving instance ToJson for Advanced.ViewCheckOption, Advanced.ViewDefinition, Advanced.ViewStatement
deriving instance ToJson for Advanced.RoutineMode, Advanced.RoutineArgument, Advanced.RoutineResult
deriving instance ToJson for Advanced.TableLockMode, Advanced.RebuildTarget, Advanced.IndexMaintenance
deriving instance ToJson for Advanced.ForeignOption, Advanced.ForeignFunction, Advanced.ForeignDDL
deriving instance ToJson for Advanced.PrivilegeObjectKind, Advanced.AccessPrivilege, Advanced.PrivilegeSelection
deriving instance ToJson for Advanced.PrivilegeTargets, Advanced.PrivilegeEdit, Advanced.ObjectPrivileges
deriving instance ToJson for Advanced.TablespaceOption, Advanced.TablespaceEdit, Advanced.TablespaceDDL
deriving instance ToJson for Advanced.CommentKind, Advanced.ConversionFunction, Advanced.LabelNamedKind
deriving instance ToJson for Advanced.RoutineTargetArg
deriving instance ToJson for Advanced.LabelTarget, Advanced.SecurityLabel, Advanced.OwnerTarget
deriving instance ToJson for Advanced.AlterOwner, Advanced.ExtensionOption, Advanced.ExtensionEdit
deriving instance ToJson for Advanced.ExtensionDDL, Advanced.CommentOn, Advanced.DefaultPrivilegeKind
deriving instance ToJson for Advanced.DefaultPrivilegeScope, Advanced.DefaultPrivileges
deriving instance ToJson for Advanced.TransactionControl, Advanced.WithBinding, Advanced.WithStatement
deriving instance ToJson for Advanced.DomainDefault, Advanced.DomainPredicate, Advanced.DomainClause
deriving instance ToJson for Advanced.DomainAlter, Advanced.CompositeAlter, Advanced.TypeDefinitionAction
deriving instance ToJson for Advanced.TypeDefinition, Advanced.ExecuteInto, Advanced.CursorOption
deriving instance ToJson for Advanced.CursorDeclaration, Advanced.MutationRelation, Advanced.MutationFilter
deriving instance ToJson for Advanced.WrittenConflictTarget, Advanced.WrittenConflictAction, Advanced.WrittenInsert
deriving instance ToJson for Advanced.MutationCTE, Advanced.MutationTree, Advanced.ExplainChild
deriving instance ToJson for Advanced.CursorDirection, Advanced.CursorCommand, Advanced.PublicationFilter
deriving instance ToJson for Advanced.PublicationObject, Advanced.ReplicationMembershipEdit
deriving instance ToJson for Advanced.ReplicationOption, Advanced.ReplicationDDL, Advanced.CallModifier
deriving instance ToJson for Advanced.ProcedureCall, Advanced.RoutineCommand, Advanced.RoutineProperty
deriving instance ToJson for Advanced.DroppedRelationKind, Advanced.RenameAttachment, Advanced.ObjectRemovalTargets
deriving instance ToJson for Advanced.ObjectRemoval, Advanced.RoutineTypePosition, Advanced.RoutineSource
deriving instance ToJson for Advanced.RoutineClause, Advanced.DroppedRoutineKind, Advanced.AlterIdentity
deriving instance ToJson for Advanced.ObjectAlteration, Advanced.AlterRoutineProperties, Advanced.AlterObject
deriving instance ToJson for Advanced.DropRoutine, Advanced.PreparedBody, Advanced.PreparedQuery
deriving instance ToJson for Advanced.PreparedCommand, Advanced.CreateAssertion, Advanced.StatisticsElement
deriving instance ToJson for Advanced.StatisticsSample, Advanced.StatisticsSource, Advanced.StatisticsDDL
deriving instance ToJson for Advanced.PolicyCommand, Advanced.PolicyDDL, Advanced.CopyEndpoint
deriving instance ToJson for Advanced.CopySubject, Advanced.CopyValue, Advanced.CopyCommand, Advanced.MappingEdit
deriving instance ToJson for Advanced.TextSearchEdit, Advanced.HandlerDDL, Advanced.TriggerTiming
deriving instance ToJson for Advanced.TriggerEvent, Advanced.TriggerTransition, Advanced.TriggerWhen
deriving instance ToJson for Advanced.TriggerDefinition, Advanced.RelationCommandKind, Advanced.RenameMember
deriving instance ToJson for Advanced.RenameTarget, Advanced.RoutineTarget
deriving instance ToJson for Advanced.ExtendedPrivilegeTargets, Advanced.ExtendedPrivileges
deriving instance ToJson for Advanced.OperatorFamilyMember, Advanced.OperatorFamilyChange
deriving instance ToJson for Advanced.OperatorFamilyDefinition, Advanced.CastMethod, Advanced.CastContext
deriving instance ToJson for Advanced.WrittenOperatorIdentity
deriving instance ToJson for Advanced.ConversionDDL, Advanced.RoutineRemoval, Advanced.ObjectReference
deriving instance ToJson for Advanced.SchemaMoveTarget, Advanced.SchemaMove, Advanced.CatalogObjectCommand
deriving instance ToJson for Advanced.RenameCommand, Advanced.TriggerSelection, Advanced.ReplicaIdentity
deriving instance ToJson for Advanced.StatisticColumn, Advanced.RelationSetting, Advanced.AlterRelationSettings
deriving instance ToJson for Advanced.CreateIndexDefinition, Advanced.WrittenAggregateIdentity
deriving instance ToJson for Advanced.WrittenOperatorAlter, Advanced.BaseTypeEdit, Advanced.BaseTypeDDL
deriving instance ToJson for Advanced.AggregateDeclaration, Advanced.CallableDefinition, Advanced.SchemaElement
deriving instance ToJson for Advanced.CompositeAttributeDefinition, Advanced.CompositeAttributeEdit
deriving instance ToJson for Advanced.CompositeAttributeCommand, Advanced.StructuredTypeDDL
deriving instance ToJson for Advanced.SearchDefinitionKind, Advanced.CollationSource, Advanced.CreateCollation
deriving instance ToJson for Advanced.SearchDefinition, Advanced.WrittenDomainClause, Advanced.WrittenDomainEdit
deriving instance ToJson for Advanced.WrittenDomain, Advanced.ColumnIdentityEdit, Advanced.RelationConstraint
deriving instance ToJson for Advanced.RelationAlterStep, Advanced.RelationAlterTarget, Advanced.RelationAlteration
deriving instance ToJson for Advanced.PLRoutineHeader, Advanced.PLTableCommand, Advanced.PLKeyConstraint
deriving instance ToJson for Advanced.SQLRoutineBody
deriving instance ToJson for Advanced.PLSQLStatement, Advanced.PLRoutineComment, Advanced.PLPositionedClauses,
  Advanced.PLPositionedWrite
deriving instance ToJson for Advanced.PLCommand, Advanced.PLRowSource, Advanced.PLQualifiedCursor
deriving instance ToJson for Advanced.PLCursorType
deriving instance ToJson for Advanced.PLDeclaration, Advanced.PLDestination

mutual
  private def encodePLProgram : Advanced.PLProgram → Json
    | .done =>
      Json.mkObj [("constructor",toJson "done")]
    | .namedBlock label decls body next =>
      Json.mkObj [("constructor",toJson "namedBlock"),
                  ("label",toJson label),
                  ("decls",toJson decls),
                  ("body",encodePLProgram body),
                  ("next",encodePLProgram next)]
    | .configured options body =>
      Json.mkObj [("constructor",toJson "configured"), ("options",toJson options), ("body",encodePLProgram body)]
    | .handled declarations body handlers next =>
      Json.mkObj [("constructor",toJson "handled"),
                  ("declarations",toJson declarations),
                  ("body",encodePLProgram body),
                  ("handlers",encodePLHandlers handlers),
                  ("next",encodePLProgram next)]
    | .installRoutine header block next =>
      Json.mkObj [("constructor",toJson "installRoutine"),
                  ("header",toJson header),
                  ("block",encodePLProgram block),
                  ("next",encodePLProgram next)]
    | .sqlStatement command next =>
      Json.mkObj [("constructor",toJson "sqlStatement"), ("command",toJson command), ("next",encodePLProgram next)]
    | .routineComment comment next =>
      Json.mkObj [("constructor",toJson "routineComment"), ("comment",toJson comment), ("next",encodePLProgram next)]
    | .mutationRows tree dest next =>
      Json.mkObj [("constructor",toJson "mutationRows"),
                  ("tree",toJson tree),
                  ("dest",toJson dest),
                  ("next",encodePLProgram next)]
    | .writeTree command into next =>
      Json.mkObj [("constructor",toJson "writeTree"),
                  ("command",toJson command),
                  ("into",toJson into),
                  ("next",encodePLProgram next)]
    | .positioned write cursor next =>
      Json.mkObj [("constructor",toJson "positioned"),
                  ("write",toJson write),
                  ("cursor",toJson cursor),
                  ("next",encodePLProgram next)]
    | .fieldInto command strict targets next =>
      Json.mkObj [("constructor",toJson "fieldInto"),
                  ("command",toJson command),
                  ("strict",toJson strict),
                  ("targets",toJson targets),
                  ("next",encodePLProgram next)]
    | .qualifiedInto command strict targets next =>
      Json.mkObj [("constructor",toJson "qualifiedInto"),
                  ("command",toJson command),
                  ("strict",toJson strict),
                  ("targets",toJson targets),
                  ("next",encodePLProgram next)]
    | .mutation command into next =>
      Json.mkObj [("constructor",toJson "mutation"),
                  ("command",toJson command),
                  ("into",toJson into),
                  ("next",encodePLProgram next)]
    | .executeSQL command args dest next =>
      Json.mkObj [("constructor",toJson "executeSQL"),
                  ("command",toJson command),
                  ("args",toJson args),
                  ("dest",toJson dest),
                  ("next",encodePLProgram next)]
    | .forExecute label targets command args body next =>
      Json.mkObj [("constructor",toJson "forExecute"),
                  ("label",toJson label),
                  ("targets",toJson targets),
                  ("command",toJson command),
                  ("args",toJson args),
                  ("body",encodePLProgram body),
                  ("next",encodePLProgram next)]
    | .rethrow next =>
      Json.mkObj [("constructor",toJson "rethrow"), ("next",encodePLProgram next)]
    | .diagnosticFields stacked entries next =>
      Json.mkObj [("constructor",toJson "diagnosticFields"),
                  ("stacked",toJson stacked),
                  ("entries",toJson entries),
                  ("next",encodePLProgram next)]
    | .qualifiedDiagnostics stacked entries next =>
      Json.mkObj [("constructor",toJson "qualifiedDiagnostics"),
                  ("stacked",toJson stacked),
                  ("entries",toJson entries),
                  ("next",encodePLProgram next)]
    | .diagnostics stacked entries next =>
      Json.mkObj [("constructor",toJson "diagnostics"),
                  ("stacked",toJson stacked),
                  ("entries",toJson entries),
                  ("next",encodePLProgram next)]
    | .openRows name scroll source next =>
      Json.mkObj [("constructor",toJson "openRows"),
                  ("name",toJson name),
                  ("scroll",toJson scroll),
                  ("source",toJson source),
                  ("next",encodePLProgram next)]
    | .openQuery name scroll query next =>
      Json.mkObj [("constructor",toJson "openQuery"),
                  ("name",toJson name),
                  ("scroll",toJson scroll),
                  ("query",toJson query),
                  ("next",encodePLProgram next)]
    | .openExecute name scroll command usingArgs next =>
      Json.mkObj [("constructor",toJson "openExecute"),
                  ("name",toJson name),
                  ("scroll",toJson scroll),
                  ("command",toJson command),
                  ("usingArgs",toJson usingArgs),
                  ("next",encodePLProgram next)]
    | .qualifiedCursor label name command next =>
      Json.mkObj [("constructor",toJson "qualifiedCursor"),
                  ("label",toJson label),
                  ("name",toJson name),
                  ("command",toJson command),
                  ("next",encodePLProgram next)]
    | .cursorAction name action next =>
      Json.mkObj [("constructor",toJson "cursorAction"),
                  ("name",toJson name),
                  ("action",toJson action),
                  ("next",encodePLProgram next)]
    | .forCursor label recordName cursor body next actuals =>
      Json.mkObj [("constructor",toJson "forCursor"),
                  ("label",toJson label),
                  ("recordName",toJson recordName),
                  ("cursor",toJson cursor),
                  ("body",encodePLProgram body),
                  ("next",encodePLProgram next),
                  ("actuals",toJson actuals)]
    | .forQualifiedCursor label recordName blockName cursor body next actuals =>
      Json.mkObj [("constructor",toJson "forQualifiedCursor"),
                  ("label",toJson label),
                  ("recordName",toJson recordName),
                  ("blockName",toJson blockName),
                  ("cursor",toJson cursor),
                  ("body",encodePLProgram body),
                  ("next",encodePLProgram next),
                  ("actuals",toJson actuals)]
    | .rejectedForQuery label targets source body next =>
      Json.mkObj [("constructor",toJson "rejectedForQuery"),
                  ("label",toJson label),
                  ("targets",toJson targets),
                  ("source",toJson source),
                  ("body",encodePLProgram body),
                  ("next",encodePLProgram next)]
    | .forExplain label targets options query body next =>
      Json.mkObj [("constructor",toJson "forExplain"),
                  ("label",toJson label),
                  ("targets",toJson targets),
                  ("options",toJson options),
                  ("query",toJson query),
                  ("body",encodePLProgram body),
                  ("next",encodePLProgram next)]
    | .forRows label targets source body next =>
      Json.mkObj [("constructor",toJson "forRows"),
                  ("label",toJson label),
                  ("targets",toJson targets),
                  ("source",toJson source),
                  ("body",encodePLProgram body),
                  ("next",encodePLProgram next)]
    | .forQualifiedRows label targets source body next =>
      Json.mkObj [("constructor",toJson "forQualifiedRows"),
                  ("label",toJson label),
                  ("targets",toJson targets),
                  ("source",toJson source),
                  ("body",encodePLProgram body),
                  ("next",encodePLProgram next)]
    | .forEachTargets label targets slice array body next =>
      Json.mkObj [("constructor",toJson "forEachTargets"),
                  ("label",toJson label),
                  ("targets",toJson targets),
                  ("slice",toJson slice),
                  ("array",toJson array),
                  ("body",encodePLProgram body),
                  ("next",encodePLProgram next)]
    | .forQualifiedEach label targets slice array body next =>
      Json.mkObj [("constructor",toJson "forQualifiedEach"),
                  ("label",toJson label),
                  ("targets",toJson targets),
                  ("slice",toJson slice),
                  ("array",toJson array),
                  ("body",encodePLProgram body),
                  ("next",encodePLProgram next)]
    | .forQuery label targets query body next =>
      Json.mkObj [("constructor",toJson "forQuery"),
                  ("label",toJson label),
                  ("targets",toJson targets),
                  ("query",toJson query),
                  ("body",encodePLProgram body),
                  ("next",encodePLProgram next)]
    | .forEach label target slice array body next remaining =>
      Json.mkObj [("constructor",toJson "forEach"),
                  ("label",toJson label),
                  ("target",toJson target),
                  ("slice",toJson slice),
                  ("array",toJson array),
                  ("body",encodePLProgram body),
                  ("next",encodePLProgram next),
                  ("remaining",toJson remaining)]
    | .forRange label indexName reverse first last step body next =>
      Json.mkObj [("constructor",toJson "forRange"),
                  ("label",toJson label),
                  ("indexName",toJson indexName),
                  ("reverse",toJson reverse),
                  ("first",toJson first),
                  ("last",toJson last),
                  ("step",toJson step),
                  ("body",encodePLProgram body),
                  ("next",encodePLProgram next)]
    | .loopStmt label condition body next =>
      Json.mkObj [("constructor",toJson "loopStmt"),
                  ("label",toJson label),
                  ("condition",toJson condition),
                  ("body",encodePLProgram body),
                  ("next",encodePLProgram next)]
    | .transfer continuing target condition next =>
      Json.mkObj [("constructor",toJson "transfer"),
                  ("continuing",toJson continuing),
                  ("target",toJson target),
                  ("condition",toJson condition),
                  ("next",encodePLProgram next)]
    | .skip next =>
      Json.mkObj [("constructor",toJson "skip"), ("next",encodePLProgram next)]
    | .performRows query next =>
      Json.mkObj [("constructor",toJson "performRows"), ("query",toJson query), ("next",encodePLProgram next)]
    | .perform value next =>
      Json.mkObj [("constructor",toJson "perform"), ("value",toJson value), ("next",encodePLProgram next)]
    | .selectInto values strict targets predicate next =>
      Json.mkObj [("constructor",toJson "selectInto"),
                  ("values",toJson values),
                  ("strict",toJson strict),
                  ("targets",toJson targets),
                  ("predicate",toJson predicate),
                  ("next",encodePLProgram next)]
    | .raiseStructured level form options next =>
      Json.mkObj [("constructor",toJson "raiseStructured"),
                  ("level",toJson level),
                  ("form",toJson form),
                  ("options",toJson options),
                  ("next",encodePLProgram next)]
    | .raiseMessage level message args next =>
      Json.mkObj [("constructor",toJson "raiseMessage"),
                  ("level",toJson level),
                  ("message",toJson message),
                  ("args",toJson args),
                  ("next",encodePLProgram next)]
    | .procedureCall cmd next =>
      Json.mkObj [("constructor",toJson "procedureCall"), ("cmd",toJson cmd), ("next",encodePLProgram next)]
    | .anonymous body next =>
      Json.mkObj [("constructor",toJson "anonymous"), ("body",encodePLProgram body), ("next",encodePLProgram next)]
    | .caseStmt subject arms next =>
      Json.mkObj [("constructor",toJson "caseStmt"),
                  ("subject",toJson subject),
                  ("arms",encodePLCaseArms arms),
                  ("next",encodePLProgram next)]
    | .transaction commit chain next =>
      Json.mkObj [("constructor",toJson "transaction"),
                  ("commit",toJson commit),
                  ("chain",toJson chain),
                  ("next",encodePLProgram next)]
    | .assignQuery name field query next =>
      Json.mkObj [("constructor",toJson "assignQuery"),
                  ("name",toJson name),
                  ("field",toJson field),
                  ("query",toJson query),
                  ("next",encodePLProgram next)]
    | .branchQuery query yes no next =>
      Json.mkObj [("constructor",toJson "branchQuery"),
                  ("query",toJson query),
                  ("yes",encodePLProgram yes),
                  ("no",encodePLProgram no),
                  ("next",encodePLProgram next)]
    | .branch condition yes no next =>
      Json.mkObj [("constructor",toJson "branch"),
                  ("condition",toJson condition),
                  ("yes",encodePLProgram yes),
                  ("no",encodePLProgram no),
                  ("next",encodePLProgram next)]
    | .block body next =>
      Json.mkObj [("constructor",toJson "block"), ("body",encodePLProgram body), ("next",encodePLProgram next)]
    | .declared locals body next =>
      Json.mkObj [("constructor",toJson "declared"),
                  ("locals",toJson locals),
                  ("body",encodePLProgram body),
                  ("next",encodePLProgram next)]
    | .assign name value next =>
      Json.mkObj [("constructor",toJson "assign"),
                  ("name",toJson name),
                  ("value",toJson value),
                  ("next",encodePLProgram next)]
    | .assignPath target value next =>
      Json.mkObj [("constructor",toJson "assignPath"),
                  ("target",toJson target),
                  ("value",toJson value),
                  ("next",encodePLProgram next)]
    | .assignSubscript name field indices value next =>
      Json.mkObj [("constructor",toJson "assignSubscript"),
                  ("name",toJson name),
                  ("field",toJson field),
                  ("indices",toJson indices),
                  ("value",toJson value),
                  ("next",encodePLProgram next)]
    | .assignField name field value next =>
      Json.mkObj [("constructor",toJson "assignField"),
                  ("name",toJson name),
                  ("field",toJson field),
                  ("value",toJson value),
                  ("next",encodePLProgram next)]
    | .assertion condition message next =>
      Json.mkObj [("constructor",toJson "assertion"),
                  ("condition",toJson condition),
                  ("message",toJson message),
                  ("next",encodePLProgram next)]
    | .returnNextOutputs next =>
      Json.mkObj [("constructor",toJson "returnNextOutputs"), ("next",encodePLProgram next)]
    | .returnNext value next =>
      Json.mkObj [("constructor",toJson "returnNext"), ("value",toJson value), ("next",encodePLProgram next)]
    | .returnIntoRelation target query next =>
      Json.mkObj [("constructor",toJson "returnIntoRelation"),
                  ("target",toJson target),
                  ("query",toJson query),
                  ("next",encodePLProgram next)]
    | .returnRows query next =>
      Json.mkObj [("constructor",toJson "returnRows"), ("query",toJson query), ("next",encodePLProgram next)]
    | .intoRows query strict targets next =>
      Json.mkObj [("constructor",toJson "intoRows"),
                  ("query",toJson query),
                  ("strict",toJson strict),
                  ("targets",toJson targets),
                  ("next",encodePLProgram next)]
    | .returnQuery value predicate next =>
      Json.mkObj [("constructor",toJson "returnQuery"),
                  ("value",toJson value),
                  ("predicate",toJson predicate),
                  ("next",encodePLProgram next)]
    | .returnValue value next =>
      Json.mkObj [("constructor",toJson "returnValue"), ("value",toJson value), ("next",encodePLProgram next)]
    | .returnSource query next =>
      Json.mkObj [("constructor",toJson "returnSource"), ("query",toJson query), ("next",encodePLProgram next)]
    | .returnVoid next =>
      Json.mkObj [("constructor",toJson "returnVoid"), ("next",encodePLProgram next)]
  private def encodePLCaseArms : Advanced.PLCaseArms → Json
    | .whenArm values action rest =>
      Json.mkObj [("constructor",toJson "whenArm"),
                  ("values",toJson values),
                  ("action",encodePLProgram action),
                  ("rest",encodePLCaseArms rest)]
    | .elseArm action =>
      Json.mkObj [("constructor",toJson "elseArm"), ("action",encodePLProgram action)]
    | .missing =>
      Json.mkObj [("constructor",toJson "missing")]
  private def encodePLHandlers : Advanced.PLHandlers → Json
    | .last conditions action =>
      Json.mkObj [("constructor",toJson "last"), ("conditions",toJson conditions), ("action",encodePLProgram action)]
    | .more conditions action next =>
      Json.mkObj [("constructor",toJson "more"),
                  ("conditions",toJson conditions),
                  ("action",encodePLProgram action),
                  ("next",encodePLHandlers next)]
end
instance : ToJson Advanced.PLProgram := ⟨encodePLProgram⟩
instance : ToJson Advanced.PLCaseArms := ⟨encodePLCaseArms⟩
instance : ToJson Advanced.PLHandlers := ⟨encodePLHandlers⟩

deriving instance ToJson for Advanced.RoutineBody, Advanced.Routine, Advanced.RoutineDeclaration, Advanced.DoOption
deriving instance ToJson for Advanced.AtomicStep
deriving instance ToJson for Advanced.IntoPlacement, Advanced.Statement

end SQLean.PostgresScript
