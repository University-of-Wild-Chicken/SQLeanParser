#!/usr/bin/env python3
"""Reject proof placeholders/bypasses and audit compiled project declarations.

The source pass examines Lean code, including string interpolations, while
ignoring comments and literal data. The compiled pass imports every inventoried
project module and checks transitive axiom dependencies with Lean's own
collectAxioms. Only propext, Classical.choice, and Quot.sound are permitted.

This guards the project's stated proof policy. It is not a sandbox for hostile
metaprograms, a theorem about the SQL implementation, or a replacement for
trusting Lean's kernel, elaborator, libraries, and toolchain.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
FORBIDDEN = {
    "sorry", "admit", "axiom", "axioms", "sorryAx",
    "native_decide", "native", "ofReduceBool", "ofReduceNat",
    "unsafe", "unsafeCast", "partial", "implemented_by", "extern",
    "skipKernelTC",
}
# These executable roots all declare the global `main`. They must be imported
# in separate environments while still participating in the full source audit.
ENTRYPOINT_MODULES = ("Main", "TestMain", "ScopeContractMain", "PostgresGrammarMain")


@dataclass(frozen=True)
class Token:
    value: str
    line: int
    column: int


def code_tokens(source: str) -> list[Token]:
    """Extract identifier components without treating SQL strings as Lean code."""
    tokens: list[Token] = []
    length = len(source)
    index = 0

    def emit(value: str, start: int) -> None:
        line = source.count("\n", 0, start) + 1
        column = start - source.rfind("\n", 0, start)
        tokens.append(Token(value, line, column))

    def skip_comment() -> None:
        nonlocal index
        start = index
        depth = 1
        index += 2
        while index < length and depth:
            if source.startswith("/-", index):
                depth += 1
                index += 2
            elif source.startswith("-/", index):
                depth -= 1
                index += 2
            else:
                index += 1
        if depth:
            raise ValueError(f"unterminated block comment at offset {start}")

    def skip_string(interpolated: bool) -> None:
        nonlocal index
        start = index
        index += 1
        while index < length:
            if source[index] == "\\":
                index += 2
            elif source[index] == '"':
                index += 1
                return
            elif interpolated and source.startswith("{{", index):
                index += 2
            elif interpolated and source[index] == "{":
                index += 1
                scan_code(interpolation=True)
            else:
                index += 1
        raise ValueError(f"unterminated string at offset {start}")

    def scan_code(interpolation: bool = False) -> None:
        nonlocal index
        braces = 0
        while index < length:
            if source.startswith("--", index):
                end = source.find("\n", index + 2)
                index = length if end < 0 else end + 1
            elif source.startswith("/-", index):
                skip_comment()
            elif source[index] == '"':
                skip_string(index > 0 and source[index - 1] == "!")
            elif source[index] == "r" and (
                index == 0 or not (source[index - 1].isalnum() or source[index - 1] in "_'")
            ) and (match := re.match(r'r(#+)?"', source[index:])):
                start = index
                ending = '"' + (match.group(1) or "")
                end = source.find(ending, index + len(match.group()))
                if end < 0:
                    raise ValueError(f"unterminated raw string at offset {start}")
                index = end + len(ending)
            elif source[index] == "'" and (
                match := re.match(r"'(?:\\(?:u\{[0-9A-Fa-f]+\}|.)|[^'\\\n])'", source[index:])
            ):
                index += len(match.group())
            elif source[index] == "«":
                start = index
                end = source.find("»", index + 1)
                if end < 0:
                    raise ValueError(f"unterminated quoted identifier at offset {start}")
                emit(source[index + 1:end], start)
                index = end + 1
            elif source[index].isalpha() or source[index] == "_":
                start = index
                index += 1
                while index < length and (source[index].isalnum() or source[index] in "_'"):
                    index += 1
                emit(source[start:index], start)
            elif interpolation and source[index] == "{":
                braces += 1
                index += 1
            elif interpolation and source[index] == "}":
                index += 1
                if braces == 0:
                    return
                braces -= 1
            else:
                index += 1
        if interpolation:
            raise ValueError("unterminated interpolation expression")

    scan_code()
    return tokens


def source_violations(source: str) -> list[Token]:
    return [token for token in code_tokens(source) if token.value in FORBIDDEN]


def project_sources(root: Path) -> list[Path]:
    # Include untracked/new source files: git's tracked-file list would miss them.
    # Visit every source directory, not just today's SQLean/Tests namespaces.
    # Hidden dependency/build trees and third-party node_modules are excluded.
    paths: list[Path] = []
    for directory, subdirectories, files in os.walk(root):
        subdirectories[:] = sorted(name for name in subdirectories
                                   if not name.startswith(".") and name != "node_modules")
        paths.extend(Path(directory) / name for name in files if name.endswith(".lean"))
    return sorted(set(paths))


def module_name(path: Path, root: Path) -> str:
    parts = path.relative_to(root).with_suffix("").parts
    if any(not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", part) for part in parts):
        raise ValueError(f"unsupported module path for trust inventory: {path}")
    return ".".join(parts)


@lru_cache(maxsize=1024)
def source_imports(source: str) -> tuple[str, ...]:
    """Cache tokenization by exact contents. Every traversal still reads the current file."""
    imports = []
    lines = source.splitlines()
    tokens = code_tokens(source)
    for index, token in enumerate(tokens):
        if token.value != "import":
            continue
        # Lean permits multiple imported modules on one line. Only use
        # actual code tokens so a trailing comment cannot invent imports.
        current = ""
        previous: Token | None = None
        for component in tokens[index + 1:]:
            if component.line != token.line or component.value == "import":
                break
            if previous is not None:
                end = previous.column - 1 + len(previous.value)
                if lines[token.line - 1][previous.column - 1] == "«":
                    end += 2
                gap = lines[token.line - 1][end:component.column - 1]
                if gap.strip() == ".":
                    current += "." + component.value
                else:
                    imports.append(current)
                    current = component.value
            else:
                current = component.value
            previous = component
        if current:
            imports.append(current)
    return tuple(imports)


def local_import_closure(root: Path, initial: str) -> set[str]:
    """Follow ordinary import declarations, ignoring comment/string lookalikes."""
    seen: set[str] = set()
    pending = [initial]
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        path = root.joinpath(*module.split(".")).with_suffix(".lean")
        if not path.is_file():
            continue  # The external Lean/Std dependency boundary is explicit.
        source = path.read_text(encoding="utf-8")
        pending.extend(source_imports(source))
    return seen


def check_specification_independence(root: Path) -> None:
    initial = "SQLean.SelectContract.Spec"
    if root.joinpath(*initial.split(".")).with_suffix(".lean").is_file():
        # This normative judgment may use syntax, catalog data, and reviewed
        # declarative type/recursion/collation helpers. Executable inference and rendering
        # must never become premises through a helper's transitive imports.
        allowed = {
            initial, "SQLean.SelectContract.Profile",
            "SQLean.SelectContract.ScalarSignatures", "SQLean.SelectContract.PgScalarSignatures", "SQLean.SelectContract.StockOperators", "SQLean.SelectContract.ExactBuiltinCatalog",
            "SQLean.SelectContract.Recursion",
            "SQLean.SelectContract.ExpressionSpec", "SQLean.SelectContract.LiteralInput", "SQLean.SelectContract.JsonPathInput", "SQLean.SelectContract.Collation",
            "SQLean.SelectContract.NumericInput", "SQLean.SelectContract.DateTimeFields",
            "SQLean.SelectContract.TemporalBound", "SQLean.SelectContract.TimeFraction", "SQLean.SelectContract.FloatInput",
            "SQLean.SelectContract.RangeLiteral", "SQLean.SelectContract.TsQueryInput",
            "SQLean.SelectContract.CollationApplications", "SQLean.SelectContract.CollationRules",
            "SQLean.SelectContract.Values",
            "SQLean.CollationSyntax", "SQLean.CatalogSyntax",
            "SQLean.AdvancedSyntax", "SQLean.OperatorObjectSyntax", "SQLean.RuleSyntax", "SQLean.OpFamilySyntax", "SQLean.ForeignTableSyntax", "SQLean.EventTriggerSyntax", "SQLean.SequenceSyntax", "SQLean.DatabaseSyntax", "SQLean.RoleSettingSyntax", "SQLean.MembershipSyntax", "SQLean.RoleSyntax", "SQLean.EnumSyntax", "SQLean.GucSyntax", "SQLean.ExplainSyntax", "SQLean.TransactionSyntax", "SQLean.CreateSchemaSyntax", "SQLean.IndexSyntax", "SQLean.SyntaxBase", "Std",
        }
        forbidden = sorted(local_import_closure(root, initial) - allowed)
        if forbidden:
            raise ValueError("SelectContract.Spec imports modules outside its reviewed "
                             "normative boundary: " + ", ".join(forbidden))
        print("PASS: SelectContract.Spec import closure is independent of parser, "
              "renderer, and executable inference", flush=True)
        normative_dependencies = {
            "SQLean.SetReturningContract.Spec": set(),
            "SQLean.MutationContract.Spec": {"SQLean.SetReturningContract.Spec", "SQLean.AssignmentContract"},
            "SQLean.DDLContract.Spec": set(),
            "SQLean.DDLContract.SchemaCreateSpec": {"SQLean.DDLContract.Spec","SQLean.TableNamespace"},
            "SQLean.DDLContract.DeclarationShape": {"SQLean.DDLContract.SchemaCreateSpec", "SQLean.DDLContract.Spec", "SQLean.TableNamespace"},
            "SQLean.NominalContract.Spec": set(),
            "SQLean.EnumContract.Spec": {"SQLean.NominalContract.Spec"},
            "SQLean.SchemaContract.Spec": set(),
            "SQLean.SchemaCreation.Spec": {"SQLean.SchemaContract.Spec"},
            # The pinned pg_class names prevent a lookup miss in a user
            # namespace from claiming absence of a system relation.
            "SQLean.MaintenanceContract.IndexSpec": {
                "SQLean.MaintenanceContract.Spec", "SQLean.PrivilegeContract.Spec",
                "SQLean.TransactionControl.Spec", "SQLean.InitialCatalog.Relations",
            },
            "SQLean.EventTriggerContract.Spec": {"SQLean.EventTriggerContract.Tags"},
            "SQLean.ReplicationContract.Declaration": {"SQLean.InitialCatalog.Routines"},
            "SQLean.ReplicationContract.Spec": {"SQLean.ReplicationContract.Declaration",
                                                "SQLean.InitialCatalog.Routines"},
            "SQLean.ForeignContract.Spec": set(),
            "SQLean.MaintenanceContract.Spec": {"SQLean.PrivilegeContract.Spec", "SQLean.TransactionControl.Spec"},
            "SQLean.SessionGucContract.Spec": {"SQLean.SystemConfigContract.Spec","SQLean.GucContract.Spec","SQLean.TransactionControl.Spec"},
            "SQLean.SystemConfigContract.Spec": {"SQLean.GucContract.Spec", "SQLean.TransactionControl.Spec"},
            "SQLean.StatisticsContract.Spec": {"SQLean.PrivilegeContract.Spec"},
            "SQLean.CompositeContract.Spec": {"SQLean.SelectContract.Spec"},
            "SQLean.RowPolicyContract.Spec": {"SQLean.PrivilegeContract.Spec", "SQLean.CompositeContract.Spec"},
            "SQLean.CollationVersionContract.Spec": set(),
            "SQLean.LibraryLoadContract.Spec": set(),
            "SQLean.LanguageRoutineContract.Spec": {"SQLean.ConversionContract.Spec"},
            # Persistent settings consult only the pinned stock parameter inventory
            # and immutable keyword spellings for unquoted search path entries.
            "SQLean.RoutinePropertyContract.Spec": {
                "SQLean.AlterObjectContract.Spec", "SQLean.GucContract.Spec",
                "SQLean.InitialCatalog.ParameterNames", "SQLean.PostgresGrammar.Generated.Symbols",
                "SQLean.PostgresGrammar.Syntax"},
            "SQLean.AlterObjectContract.Spec": set(),
            "SQLean.OwnershipContract.Spec": {"SQLean.PrivilegeContract.Spec"},
            "SQLean.PrivilegeContract.Spec": set(),
            "SQLean.PrivilegeCall.Spec": set(),
            "SQLean.TransactionControl.Spec": set(),
            "SQLean.CursorContract.Spec": set(),
            "SQLean.CursorContract.Scan": {"SQLean.CursorContract.Spec"},
            "SQLean.CursorContract.Opening": {"SQLean.CursorContract.Spec"},
            "SQLean.IndexDefinitionContract.Spec": {"SQLean.IndexContract.Spec","SQLean.DDLContract.Spec","SQLean.BaseTypeContract.Spec"},
            "SQLean.IndexContract.Spec": {"SQLean.DDLContract.Spec"},
            "SQLean.RoleContract.Spec": {"SQLean.SchemaContract.Spec", "SQLean.GucContract.Spec",
                "SQLean.RoleContract.MembershipGraph", "SQLean.RoleContract.Settings", "SQLean.DatabaseState"},
            "SQLean.DefaultPrivilegeContract.CreationSpec": {"SQLean.DefaultPrivilegeContract.Spec","SQLean.PrivilegeContract.Spec",
                "SQLean.SequenceContract.Spec", "SQLean.SequenceContract.Parameters", "SQLean.NominalContract.Spec", "SQLean.DatabaseContract.Spec",
                "SQLean.SchemaContract.Spec", "SQLean.GucContract.Spec", "SQLean.RoleContract.Spec",
                "SQLean.RoleContract.MembershipGraph", "SQLean.RoleContract.Settings", "SQLean.DatabaseState"},
            "SQLean.DefaultPrivilegeContract.Spec": {"SQLean.PrivilegeContract.Spec", "SQLean.SequenceContract.Spec",
                "SQLean.SequenceContract.Parameters", "SQLean.NominalContract.Spec", "SQLean.DatabaseContract.Spec", "SQLean.SchemaContract.Spec",
                "SQLean.GucContract.Spec", "SQLean.RoleContract.Spec", "SQLean.RoleContract.MembershipGraph", "SQLean.RoleContract.Settings", "SQLean.DatabaseState"},
            "SQLean.OperatorObjectContract.Spec": {"SQLean.ConversionContract.Spec"},
            "SQLean.OpFamilyContract.Spec": {"SQLean.SelectContract.Spec","SQLean.OpFamilyContract.IntegerCatalog"},
            "SQLean.ForeignTableContract.Spec": {"SQLean.ForeignContract.Spec","SQLean.TypeDefinitionContract.Spec","SQLean.DDLContract.Spec","SQLean.SelectContract.Spec","SQLean.TableNamespace"},
            "SQLean.CallableDefinitionContract.Spec": {"SQLean.BaseTypeContract.Spec","SQLean.OperatorObjectContract.Spec","SQLean.ConversionContract.Spec"},
            "SQLean.CollationDefinitionContract.Spec": {"SQLean.BaseTypeContract.Spec"},
            "SQLean.SearchDefinitionContract.Spec": {"SQLean.CollationDefinitionContract.Spec","SQLean.BaseTypeContract.Spec"},
            "SQLean.StructuredTypeContract.Spec": {"SQLean.BaseTypeContract.Spec","SQLean.CollationVersionContract.Spec","SQLean.ConversionContract.Spec"},
            "SQLean.BaseTypeContract.Spec": {"SQLean.AdvancedSyntax"},
            "SQLean.RelationAlterContract.Spec": {"SQLean.RelationSettingsContract.Spec", "SQLean.ForeignContract.Spec", "SQLean.TypeDefinitionContract.Spec", "SQLean.DDLContract.Spec", "SQLean.SelectContract.Spec"},
            "SQLean.WrittenDomainContract.Spec": {"SQLean.TypeDefinitionContract.Spec", "SQLean.DDLContract.Spec", "SQLean.SelectContract.Spec"},
            "SQLean.TypeDefinitionContract.Spec": {"SQLean.DDLContract.Spec", "SQLean.SelectContract.Spec"},
            "SQLean.MaterializationContract.Spec": {"SQLean.ViewContract.Spec","SQLean.DDLContract.Spec","SQLean.SelectContract.Spec"},
            "SQLean.ConversionContract.Spec": set(),
            "SQLean.ExtensionContract.Spec": {"SQLean.CommentContract.Spec","SQLean.DatabaseContract.Spec", "SQLean.SchemaContract.Spec", "SQLean.GucContract.Spec",
                "SQLean.RoleContract.Spec", "SQLean.RoleContract.MembershipGraph", "SQLean.RoleContract.Settings", "SQLean.DatabaseState"},
            "SQLean.TablespaceContract.Spec": {"SQLean.DatabaseContract.Spec", "SQLean.SchemaContract.Spec", "SQLean.GucContract.Spec",
                "SQLean.RoleContract.Spec", "SQLean.RoleContract.MembershipGraph", "SQLean.RoleContract.Settings", "SQLean.DatabaseState"},
            "SQLean.CommentContract.Spec": {"SQLean.DatabaseContract.Spec", "SQLean.SchemaContract.Spec", "SQLean.GucContract.Spec",
                "SQLean.RoleContract.Spec", "SQLean.RoleContract.MembershipGraph", "SQLean.RoleContract.Settings", "SQLean.DatabaseState"},
            "SQLean.SequenceContract.Spec": {"SQLean.SequenceContract.Parameters", "SQLean.NominalContract.Spec", "SQLean.DatabaseContract.Spec",
                "SQLean.SchemaContract.Spec", "SQLean.GucContract.Spec", "SQLean.RoleContract.Spec",
                "SQLean.RoleContract.MembershipGraph", "SQLean.RoleContract.Settings", "SQLean.DatabaseState"},
            "SQLean.DatabaseContract.Spec": {"SQLean.SchemaContract.Spec", "SQLean.GucContract.Spec", "SQLean.RoleContract.Spec",
                "SQLean.RoleContract.MembershipGraph", "SQLean.RoleContract.Settings", "SQLean.DatabaseState"},
            "SQLean.CallContract.Signature": set(),
            "SQLean.CallContract.Spec": {"SQLean.CursorContract.Spec", "SQLean.CallContract.Signature", "SQLean.UtilityRules", "SQLean.CatalogStatementContract.Spec", "SQLean.NominalContract.Spec", "SQLean.RoutineContract.Spec", "SQLean.WithContract.Spec", "SQLean.MutationContract.Spec", "SQLean.SetReturningContract.Spec",
                "SQLean.PLpgSQL.Spec", "SQLean.PLpgSQL.Flow", "SQLean.PLpgSQL.Conditions", "SQLean.AssignmentContract"},
            "SQLean.WithContract.NominalSpec": {"SQLean.ZippedProjection.Spec", "SQLean.WithContract.Spec", "SQLean.CatalogStatementContract.WriteSpec", "SQLean.CatalogStatementContract.RowSpec",
                "SQLean.CatalogStatementContract.Spec", "SQLean.NominalContract.Spec", "SQLean.MutationContract.Spec",
                "SQLean.SetReturningContract.Spec", "SQLean.AssignmentContract"},
            "SQLean.PgCatalogContract.Spec": {"SQLean.PgCatalogContract.Inventory"},
            "SQLean.BackendEffectContract.Spec": {"SQLean.SetReturningContract.Spec"},
            "SQLean.WithContract.Spec": {"SQLean.CatalogStatementContract.Spec", "SQLean.NominalContract.Spec", "SQLean.MutationContract.Spec", "SQLean.SetReturningContract.Spec", "SQLean.AssignmentContract"},
            "SQLean.TriggerContract.Spec": {"SQLean.ConversionContract.Spec", "SQLean.SelectContract.Spec"},
            "SQLean.SecurityLabelContract.Spec": {"SQLean.ConversionContract.Spec"},
            "SQLean.SelectContract.Descriptor.Spec": {"SQLean.NestedAggregateContract.Spec", "SQLean.AggregateContract.Spec",
                "SQLean.CorrelatedContract.Spec", "SQLean.WindowContract.Spec", "SQLean.SetReturningContract.Spec"},
            "SQLean.SelectIntoContract.Spec": {"SQLean.ViewDefinitionContract.Spec", "SQLean.SelectContract.Descriptor.Spec",
                "SQLean.NestedAggregateContract.Spec", "SQLean.AggregateContract.Spec", "SQLean.CorrelatedContract.Spec",
                "SQLean.WindowContract.Spec", "SQLean.SetReturningContract.Spec", "SQLean.ViewContract.Spec",
                "SQLean.DDLContract.Spec", "SQLean.DDLContract.SchemaCreateSpec", "SQLean.TableNamespace"},
            "SQLean.ViewDefinitionContract.Spec": {"SQLean.SelectContract.Descriptor.Spec", "SQLean.NestedAggregateContract.Spec",
                "SQLean.AggregateContract.Spec", "SQLean.CorrelatedContract.Spec", "SQLean.WindowContract.Spec",
                "SQLean.SetReturningContract.Spec", "SQLean.ViewContract.Spec", "SQLean.DDLContract.Spec", "SQLean.TableNamespace"},
            "SQLean.ExplainContract.Spec": {"SQLean.NestedAggregateContract.Spec", "SQLean.AggregateContract.Spec",
                "SQLean.CorrelatedContract.Spec", "SQLean.WindowContract.Spec", "SQLean.SetReturningContract.Spec"},
            "SQLean.ExplainContract.CommandSpec": {"SQLean.PreparedMaterialization.Spec", "SQLean.DDLContract.HeapSettings", "SQLean.ExplainContract.Spec", "SQLean.NestedAggregateContract.Spec",
                "SQLean.AggregateContract.Spec", "SQLean.CorrelatedContract.Spec", "SQLean.WindowContract.Spec", "SQLean.MutationContract.Spec",
                "SQLean.WithContract.Spec", "SQLean.CursorContract.Spec", "SQLean.MaterializationContract.Spec",
                "SQLean.PreparedContract.Spec", "SQLean.AssignmentContract", "SQLean.SetReturningContract.Spec",
                "SQLean.CatalogStatementContract.Spec", "SQLean.NominalContract.Spec", "SQLean.ViewContract.Spec",
                "SQLean.DDLContract.Spec", "SQLean.TableNamespace"},
            "SQLean.RuleContract.Spec": {"SQLean.RuleSyntax", "SQLean.MutationTreeContract.Spec", "SQLean.WithContract.Spec", "SQLean.UtilityRules",
                "SQLean.AssignmentContract", "SQLean.CatalogStatementContract.Spec", "SQLean.MutationContract.Spec",
                "SQLean.NominalContract.Spec", "SQLean.SetReturningContract.Spec"},
            "SQLean.RelationSettingsContract.Spec": set(),
            "SQLean.SchemaMoveContract.Spec": {"SQLean.CatalogObjectContract.Spec", "SQLean.RenameContract.Spec", "SQLean.ObjectOwnerContract.Spec", "SQLean.SecurityLabelContract.Spec", "SQLean.ConversionContract.Spec"},
            "SQLean.CatalogObjectContract.Spec": {"SQLean.RenameContract.Spec", "SQLean.ObjectOwnerContract.Spec", "SQLean.SecurityLabelContract.Spec", "SQLean.ConversionContract.Spec"},
            "SQLean.RoutineDropContract.Spec": {"SQLean.RenameContract.Spec", "SQLean.ObjectOwnerContract.Spec", "SQLean.SecurityLabelContract.Spec", "SQLean.ConversionContract.Spec"},
            "SQLean.ObjectDropContract.Spec": {"SQLean.RoutineDropContract.Spec", "SQLean.RenameContract.Spec", "SQLean.ObjectOwnerContract.Spec", "SQLean.SecurityLabelContract.Spec", "SQLean.ConversionContract.Spec"},
            "SQLean.RenameContract.Spec": {"SQLean.ObjectOwnerContract.Spec", "SQLean.SecurityLabelContract.Spec", "SQLean.ConversionContract.Spec"},
            "SQLean.ObjectOwnerContract.Spec": {"SQLean.SecurityLabelContract.Spec", "SQLean.ConversionContract.Spec"},
            "SQLean.HandlerContract.Spec": {"SQLean.ConversionContract.Spec", "SQLean.PostgresEncoding"},
            "SQLean.TextSearchContract.Spec": set(),
            "SQLean.CopyContract.Spec": {"SQLean.PostgresEncoding", "SQLean.CopyContract.Options", "SQLean.WithContract.Spec", "SQLean.CatalogStatementContract.Spec", "SQLean.NominalContract.Spec", "SQLean.MutationContract.Spec", "SQLean.SetReturningContract.Spec", "SQLean.AssignmentContract"},
            "SQLean.WindowContract.Spec": {"SQLean.AggregateContract.Spec", "SQLean.CorrelatedContract.Spec"},
            "SQLean.LateralContract.Spec": {"SQLean.ExplainContract.Spec", "SQLean.NestedAggregateContract.Spec",
                "SQLean.AggregateContract.Spec", "SQLean.CorrelatedContract.Spec", "SQLean.SetReturningContract.Spec",
                "SQLean.WindowContract.Spec"},
            "SQLean.CatalogStatementContract.WriteSpec": {"SQLean.CatalogStatementContract.RowSpec", "SQLean.CatalogStatementContract.Spec", "SQLean.MutationContract.Spec", "SQLean.SetReturningContract.Spec",
                "SQLean.AssignmentContract", "SQLean.NominalContract.Spec"},
            "SQLean.CatalogStatementContract.RowSpec": {"SQLean.CatalogStatementContract.Spec", "SQLean.MutationContract.Spec", "SQLean.SetReturningContract.Spec",
                "SQLean.AssignmentContract", "SQLean.NominalContract.Spec"},
            "SQLean.CatalogStatementContract.Spec": {"SQLean.NominalContract.Spec", "SQLean.MutationContract.Spec", "SQLean.SetReturningContract.Spec", "SQLean.AssignmentContract"},
            "SQLean.GucContract.Spec": set(),
            "SQLean.CorrelatedContract.Spec": {"SQLean.SelectContract.Spec"},
            "SQLean.NotificationContract.Spec": {"SQLean.CTERowsContract.Spec", "SQLean.CatalogStatementContract.RowSpec", "SQLean.CatalogStatementContract.Spec", "SQLean.NominalContract.Spec", "SQLean.MutationContract.Spec", "SQLean.AssignmentContract", "SQLean.SetReturningContract.Spec", "SQLean.CorrelatedContract.Spec"},
            "SQLean.DDLContract.TableStorageSpec": {"SQLean.DDLContract.HeapSettings", "SQLean.DDLContract.StorageProperties", "SQLean.DDLContract.DeclarationShape", "SQLean.DDLContract.SchemaCreateSpec", "SQLean.DDLContract.Spec", "SQLean.TableNamespace", "SQLean.SequenceContract.Parameters"},
            "SQLean.DDLContract.StorageProperties": {"SQLean.DDLContract.SchemaCreateSpec", "SQLean.DDLContract.Spec", "SQLean.TableNamespace", "SQLean.SequenceContract.Parameters"},
            "SQLean.ScopedWithContract.Spec": {"SQLean.WindowContract.Spec", "SQLean.IndexInferenceContract.Spec", "SQLean.ZippedProjection.Spec", "SQLean.CatalogStatementContract.WriteSpec", "SQLean.CatalogStatementContract.RowSpec", "SQLean.CatalogStatementContract.Spec", "SQLean.NominalContract.Spec", "SQLean.MutationContract.Spec", "SQLean.SetReturningContract.Spec", "SQLean.AssignmentContract"},
            "SQLean.ZippedProjection.Spec": {"SQLean.CatalogStatementContract.RowSpec", "SQLean.CatalogStatementContract.Spec", "SQLean.NominalContract.Spec", "SQLean.MutationContract.Spec", "SQLean.SetReturningContract.Spec", "SQLean.AssignmentContract"},
            "SQLean.IndexInferenceContract.Spec": {"SQLean.ZippedProjection.Spec", "SQLean.CatalogStatementContract.WriteSpec", "SQLean.CatalogStatementContract.RowSpec", "SQLean.CatalogStatementContract.Spec", "SQLean.NominalContract.Spec", "SQLean.MutationContract.Spec", "SQLean.SetReturningContract.Spec", "SQLean.AssignmentContract"},
            "SQLean.CTERowsContract.Spec": {"SQLean.CatalogStatementContract.RowSpec", "SQLean.CatalogStatementContract.Spec", "SQLean.NominalContract.Spec", "SQLean.MutationContract.Spec", "SQLean.AssignmentContract", "SQLean.SetReturningContract.Spec", "SQLean.CorrelatedContract.Spec"},
            "SQLean.NestedAggregateContract.Spec": {"SQLean.AggregateContract.Spec", "SQLean.CorrelatedContract.Spec"},
            "SQLean.AggregateContract.Spec": {"SQLean.CorrelatedContract.Spec"},
            "SQLean.SystemViewContract.Spec": set(),
            "SQLean.ViewContract.Rejection": {"SQLean.ViewContract.Spec", "SQLean.DDLContract.Spec", "SQLean.TableNamespace"},
            "SQLean.ViewContract.Spec": {"SQLean.DDLContract.Spec"},
            "SQLean.PreparedMaterialization.Spec": {"SQLean.MaterializationContract.Spec", "SQLean.PreparedContract.Spec",
                "SQLean.ViewContract.Spec", "SQLean.DDLContract.Spec", "SQLean.AssignmentContract", "SQLean.DDLContract.HeapSettings"},
            "SQLean.PreparedContract.Spec": {"SQLean.AssignmentContract"},
            "SQLean.TruncateContract.Spec": set(),
            "SQLean.PLpgSQL.Portal": {"SQLean.CallContract.Signature", "SQLean.WithContract.Spec", "SQLean.MutationContract.Spec", "SQLean.SetReturningContract.Spec", "SQLean.CatalogStatementContract.Spec", "SQLean.NominalContract.Spec", "SQLean.CursorContract.Spec", "SQLean.PLpgSQL.Spec", "SQLean.AssignmentContract", "SQLean.PLpgSQL.Flow", "SQLean.PLpgSQL.Conditions"},
            "SQLean.PLpgSQL.Spec": {"SQLean.CallContract.Signature", "SQLean.WithContract.Spec", "SQLean.MutationContract.Spec", "SQLean.SetReturningContract.Spec", "SQLean.CatalogStatementContract.Spec", "SQLean.NominalContract.Spec", "SQLean.AssignmentContract", "SQLean.PLpgSQL.Flow", "SQLean.PLpgSQL.Conditions"},
            "SQLean.RoutineContract.Spec": {"SQLean.CursorContract.Spec", "SQLean.CallContract.Signature", "SQLean.UtilityRules", "SQLean.CatalogStatementContract.Spec", "SQLean.NominalContract.Spec", "SQLean.WithContract.Spec", "SQLean.MutationContract.Spec", "SQLean.SetReturningContract.Spec", "SQLean.PLpgSQL.Spec", "SQLean.PLpgSQL.Flow", "SQLean.PLpgSQL.Conditions", "SQLean.AssignmentContract"},
        }
        physical = "SQLean.PreparedMaterialization.Spec"
        query_destination = "SQLean.QueryMaterialization.Spec"
        normative_dependencies[query_destination] = normative_dependencies[physical] | {physical}
        normative_dependencies["SQLean.ExplainContract.CommandSpec"].add(query_destination)
        for owner in ("SQLean.RoutineContract.Spec", "SQLean.CallContract.Spec"):
            # Routine body and CREATE contracts share the decimal planner estimate rules.
            normative_dependencies[owner].update({"SQLean.WindowContract.Spec", "SQLean.RoutineContract.Polymorphic",
                                                  "SQLean.InitialCatalog.Types",
                                                  "SQLean.LanguageRoutineContract.Spec", "SQLean.ConversionContract.Spec"})
        # A PL body can carry a complete CTE derivation for nested SQL.
        # The first range binding can itself be an independently typed aggregate.
        for owner in ("SQLean.CTERowsContract.Spec", "SQLean.NotificationContract.Spec"):
            normative_dependencies[owner].add("SQLean.AggregateContract.Spec")
        normative_dependencies["SQLean.PgCatalogContract.StockFields"] = {"SQLean.PgCatalogContract.Inventory"}
        pl_query_rules = {"SQLean.PgCatalogContract.StockFields", "SQLean.PgCatalogContract.Inventory",
                          "SQLean.CursorContract.Spec", "SQLean.MutationTreeContract.Spec", "SQLean.CTERowsContract.Spec", "SQLean.AggregateContract.Spec",
                          "SQLean.CorrelatedContract.Spec", "SQLean.CatalogStatementContract.RowSpec"}
        for owner in ("SQLean.PLpgSQL.Spec", "SQLean.PLpgSQL.Portal", "SQLean.RoutineContract.Spec", "SQLean.CallContract.Spec"):
            for child in ("SQLean.ForeignTableContract.Spec", "SQLean.ExtensionContract.Spec", "SQLean.CallableDefinitionContract.Spec", "SQLean.ViewDefinitionContract.Spec", "SQLean.IndexContract.Spec", "SQLean.ExplainContract.Spec", query_destination, "SQLean.TruncateContract.Spec", "SQLean.MaintenanceContract.Spec", "SQLean.CatalogObjectContract.Spec", "SQLean.SessionGucContract.Spec", "SQLean.DDLContract.Spec"):
                normative_dependencies[owner].add(child)
                normative_dependencies[owner].update(normative_dependencies.get(child, set()))
            normative_dependencies[owner].update(pl_query_rules)
        schema_rules = {"SQLean.TriggerContract.Spec", "SQLean.SchemaContract.Spec", "SQLean.DDLContract.SchemaCreateSpec",
                        "SQLean.ViewDefinitionContract.Spec", "SQLean.SequenceContract.Spec", "SQLean.IndexContract.Spec", "SQLean.IndexDefinitionContract.Spec"}
        normative_dependencies["SQLean.SchemaElementContract.Spec"] = schema_rules.union(
            *(normative_dependencies.get(rule, set()) for rule in schema_rules))
        privilege_rules = {"SQLean.RoutineDropContract.Spec","SQLean.DefaultPrivilegeContract.Spec","SQLean.GucContract.Spec"}
        normative_dependencies["SQLean.ExtendedPrivilegeContract.Spec"] = privilege_rules.union(
            *(normative_dependencies[rule] for rule in privilege_rules))
        family_rules = {"SQLean.OpFamilyContract.Spec", "SQLean.ConversionContract.Spec"}
        normative_dependencies["SQLean.OperatorFamilyDefinitionContract.Spec"] = family_rules.union(
            *(normative_dependencies[rule] for rule in family_rules))
        normative_dependencies["SQLean.MutationTreeContract.Spec"] = {
            "SQLean.WithContract.Spec", "SQLean.CatalogStatementContract.Spec", "SQLean.NominalContract.Spec",
            "SQLean.MutationContract.Spec", "SQLean.SetReturningContract.Spec", "SQLean.AssignmentContract",
        }
        written_mutations = normative_dependencies["SQLean.MutationTreeContract.Spec"] | {"SQLean.MutationTreeContract.Spec"}
        for rule in ("SQLean.CopyContract.Spec", "SQLean.PreparedContract.Spec", physical, query_destination, "SQLean.ExplainContract.CommandSpec",
                     "SQLean.RoutineContract.Spec", "SQLean.CallContract.Spec"):
            normative_dependencies[rule].update(written_mutations)
        normative_dependencies["SQLean.PostgresGrammar.TypedModes.Spec"] = (
            normative_dependencies["SQLean.PLpgSQL.Spec"] | {"SQLean.PLpgSQL.Spec", "SQLean.MutationContract.Spec",
            "SQLean.PostgresGrammar.TypedModes.Syntax", "SQLean.PostgresGrammar.Entry"})
        modifier_rules = {"SQLean.ConversionContract.Spec", "SQLean.NominalContract.Spec", "SQLean.DDLContract.Spec"}
        normative_dependencies["SQLean.TypeModifierContract.Spec"] = modifier_rules
        normative_dependencies["SQLean.PostgresGrammar.TypedModes.Spec"].update(modifier_rules | {"SQLean.TypeModifierContract.Spec"})
        for spec, dependencies in normative_dependencies.items():
            if spec in {"SQLean.PreparedContract.Spec", "SQLean.StructuredTypeContract.Spec"} or dependencies & {
                "SQLean.PreparedContract.Spec", "SQLean.StructuredTypeContract.Spec"
            }:
                dependencies.update(modifier_rules | {"SQLean.TypeModifierContract.Spec"})
            if spec == "SQLean.StructuredTypeContract.Spec" or "SQLean.StructuredTypeContract.Spec" in dependencies:
                dependencies.add("SQLean.WrittenDomainContract.Spec")
                dependencies.update(normative_dependencies["SQLean.WrittenDomainContract.Spec"])
        constraint_owners = {"SQLean.DDLContract.Spec", "SQLean.TriggerContract.Spec", "SQLean.AssertionContract"}
        normative_dependencies["SQLean.AssertionContract"] = set()
        for spec, dependencies in normative_dependencies.items():
            if spec in constraint_owners or dependencies & constraint_owners:
                dependencies.add("SQLean.ConstraintActions")
        storage_spec = "SQLean.DDLContract.TableStorageSpec"
        for spec in ("SQLean.DDLContract.ParentRequirement", "SQLean.DDLContract.ForeignKeyRequirement",
                     "SQLean.DDLContract.IsolatedCreateSpec"):
            normative_dependencies[spec] = normative_dependencies[storage_spec] | {storage_spec}
        isolated = "SQLean.DDLContract.IsolatedCreateSpec"
        normative_dependencies["SQLean.DDLContract.IsolatedRegistrationSpec"] = (
            normative_dependencies[isolated] | {isolated})
        registration = "SQLean.DDLContract.IsolatedRegistrationSpec"
        normative_dependencies["SQLean.DDLContract.StandalonePlacementSpec"] = (
            normative_dependencies[registration] | {registration})
        alter_spec = "SQLean.RelationAlterContract.Spec"
        normative_dependencies["SQLean.ClosedAlter.Spec"] = normative_dependencies[alter_spec] | {alter_spec}
        drop_spec = "SQLean.ObjectDropContract.Spec"
        normative_dependencies["SQLean.ObjectDropContract.Effect"] = normative_dependencies[drop_spec] | {drop_spec}
        normative_dependencies["SQLean.ObjectDropContract.Nominal"] = (
            normative_dependencies[drop_spec] | {drop_spec, "SQLean.NominalContract.Spec"})
        normative_dependencies["SQLean.ClosedDrop.Spec"] = (
            normative_dependencies[drop_spec] | normative_dependencies["SQLean.ClosedAlter.Spec"]
            | {drop_spec, "SQLean.ClosedAlter.Spec"})
        targets = {"SQLean.RuleContract.Spec", "SQLean.RowPolicyContract.Spec", "SQLean.ClosedAlter.Spec"}
        normative_dependencies["SQLean.RulePolicyTarget.Spec"] = targets.union(
            *(normative_dependencies[spec] for spec in targets))
        privilege_targets = {"SQLean.PrivilegeContract.Spec", "SQLean.ClosedAlter.Spec"}
        normative_dependencies["SQLean.PrivilegeTarget.Spec"] = privilege_targets.union(
            *(normative_dependencies[spec] for spec in privilege_targets))
        stored_specs = {"SQLean.IndexDefinitionContract.Spec", "SQLean.StatisticsContract.Spec"}
        normative_dependencies["SQLean.StoredTarget.Spec"] = stored_specs.union(
            *(normative_dependencies[spec] for spec in stored_specs))
        address_specs = {"SQLean.CatalogObjectContract.Spec", "SQLean.CommentContract.Spec", "SQLean.ClosedAlter.Spec"}
        normative_dependencies["SQLean.ClosedObjectTarget.Spec"] = address_specs.union(
            *(normative_dependencies[spec] for spec in address_specs))
        normative_dependencies["SQLean.MergeFieldContract.Spec"] = (
            {"SQLean.MutationContract.Spec"} | normative_dependencies["SQLean.MutationContract.Spec"])
        field_copy = {"SQLean.CopyContract.Spec", "SQLean.MergeFieldContract.Spec"}
        normative_dependencies["SQLean.CopyContract.FieldSpec"] = field_copy.union(
            *(normative_dependencies[spec] for spec in field_copy))
        normative_dependencies["SQLean.PLMutationRows.Spec"] = (
            {"SQLean.CopyContract.FieldSpec"} | normative_dependencies["SQLean.CopyContract.FieldSpec"])
        normative_dependencies["SQLean.PLLoopRows.Spec"] = (
            {"SQLean.PLMutationRows.Spec"} | normative_dependencies["SQLean.PLMutationRows.Spec"])
        normative_dependencies["SQLean.PLQualifiedRows.Spec"] = (
            {"SQLean.PLLoopRows.Spec"} | normative_dependencies["SQLean.PLLoopRows.Spec"])
        normative_dependencies["SQLean.PLScopedDestinations.Spec"] = (
            {"SQLean.RoutineContract.Spec"} | normative_dependencies["SQLean.RoutineContract.Spec"])
        select_dependencies = {"SQLean.CopyContract.Spec", "SQLean.NominalContract.Spec"}
        normative_dependencies["SQLean.SelectContract.Dependencies"] = select_dependencies.union(
            *(normative_dependencies[spec] for spec in select_dependencies))
        normative_dependencies["SQLean.SelectContract.StockCalls"] = {"SQLean.TextSearchContract.Spec"}
        select_inputs = {"SQLean.SelectContract.Dependencies", "SQLean.WithContract.Spec"}
        normative_dependencies["SQLean.SelectContract.ScopedInputs"] = select_inputs.union(
            *(normative_dependencies[spec] for spec in select_inputs))
        normative_dependencies["SQLean.NominalContract.RequiredTypes"] = (
            {"SQLean.SelectContract.ScopedInputs"} |
            normative_dependencies["SQLean.SelectContract.ScopedInputs"])
        call_inputs = {"SQLean.SelectContract.ScopedInputs", "SQLean.SelectContract.StockCalls"}
        normative_dependencies["SQLean.SelectContract.RequiredCalls"] = call_inputs.union(
            *(normative_dependencies[spec] for spec in call_inputs))
        normative_dependencies["SQLean.SelectContract.Obligations"] = (
            {"SQLean.SelectContract.RequiredCalls"} |
            normative_dependencies["SQLean.SelectContract.RequiredCalls"])
        lookup_inputs = {"SQLean.SelectContract.RequiredCalls", "SQLean.NominalContract.RequiredTypes"}
        normative_dependencies["SQLean.SelectContract.Requirements"] = lookup_inputs.union(
            *(normative_dependencies[spec] for spec in lookup_inputs))
        cursor_specs = {"SQLean.CursorContract.Spec", "SQLean.CopyContract.Spec"}
        normative_dependencies["SQLean.CursorContract.Dependencies"] = cursor_specs.union(
            *(normative_dependencies[spec] for spec in cursor_specs))
        sequence_specs = {"SQLean.SequenceContract.Spec", "SQLean.ClosedAlter.Spec"}
        normative_dependencies["SQLean.SequenceContract.TargetSpec"] = sequence_specs.union(
            *(normative_dependencies[spec] for spec in sequence_specs))
        normative_dependencies["SQLean.CallContract.Removal"] = (
            normative_dependencies["SQLean.CallContract.Spec"] | {"SQLean.CallContract.Spec"})
        normative_dependencies["SQLean.RoleContract.Creation"] = (
            normative_dependencies["SQLean.RoleContract.Spec"] | {"SQLean.RoleContract.Spec"})
        normative_dependencies["SQLean.RoleContract.Removal"] = (
            normative_dependencies["SQLean.RoleContract.Spec"] | {"SQLean.RoleContract.Spec"})
        stock_names = {"SQLean.InitialCatalog.Relations", "SQLean.InitialCatalog.Types",
                       "SQLean.InitialCatalog.Routines"}
        normative_dependencies["SQLean.InitialCatalog.Query"] = stock_names | {"SQLean.TableNamespace"}
        normative_dependencies["SQLean.InitialCatalog.Spec"] = normative_dependencies[storage_spec] | stock_names | {
            storage_spec, "SQLean.InitialCatalog.Query", "SQLean.MaintenanceContract.IndexSpec"
        } | normative_dependencies["SQLean.MaintenanceContract.IndexSpec"]
        settings_spec = "SQLean.SessionGucContract.Spec"
        normative_dependencies["SQLean.InitialCatalog.Settings"] = normative_dependencies[settings_spec] | {
            settings_spec, "SQLean.InitialCatalog.ParameterNames"}
        normative_dependencies["SQLean.InitialCatalog.Query"].update(
            normative_dependencies["SQLean.InitialCatalog.Settings"] | {"SQLean.InitialCatalog.Settings"})
        normative_dependencies["SQLean.InitialCatalog.Creation"] = (
            {"SQLean.InitialCatalog.Query", "SQLean.InitialCatalog.Settings", "SQLean.LanguageRoutineContract.Spec"} |
            normative_dependencies["SQLean.InitialCatalog.Query"] | normative_dependencies["SQLean.InitialCatalog.Settings"] |
            normative_dependencies["SQLean.LanguageRoutineContract.Spec"])
        normative_dependencies["SQLean.InitialCatalog.RoutineLookup"] = (
            {"SQLean.InitialCatalog.Creation"} | normative_dependencies["SQLean.InitialCatalog.Creation"])
        normative_dependencies["SQLean.InitialCatalog.Spec"].update(
            {"SQLean.InitialCatalog.RoutineLookup"} | normative_dependencies["SQLean.InitialCatalog.RoutineLookup"])
        normative_dependencies["SQLean.InitialCatalog.Replication"] = (
            {"SQLean.InitialCatalog.Query", "SQLean.ReplicationContract.Spec"} |
            normative_dependencies["SQLean.InitialCatalog.Query"] |
            normative_dependencies["SQLean.ReplicationContract.Spec"])
        normative_dependencies["SQLean.InitialCatalog.Collations"] = set()
        normative_dependencies["SQLean.PostgresEncoding"] = set()
        normative_dependencies["SQLean.SelectContract.MalformedInput"] = set()
        definition_specs = {"SQLean.InitialCatalog.Spec", "SQLean.InitialCatalog.Collations",
                            "SQLean.WrittenDomainContract.Spec",
                            "SQLean.EnumContract.Spec", "SQLean.SequenceContract.Spec"}
        normative_dependencies["SQLean.InitialCatalog.Definitions"] = definition_specs.union(
            *(normative_dependencies[spec] for spec in definition_specs))
        normative_dependencies["SQLean.InitialCatalog.ParameterNames"] = set()
        normative_dependencies["SQLean.InitialCatalog.FunctionInventory"] = {"SQLean.SelectContract.Profile"}
        for name, rules in (
            ("Access", {"SQLean.InitialCatalog.ParameterNames", "SQLean.InitialCatalog.RoutineLookup", "SQLean.ExtendedPrivilegeContract.Spec",
                        "SQLean.RowPolicyContract.Spec"}),
            ("Callable", {"SQLean.InitialCatalog.Query", "SQLean.CallableDefinitionContract.Spec"}),
            ("Operators", {"SQLean.InitialCatalog.Query", "SQLean.OpFamilyContract.Spec"}),
            ("OperatorDDL", {"SQLean.InitialCatalog.Operators", "SQLean.OperatorFamilyDefinitionContract.Spec"}),
            ("CreateTable", {"SQLean.InitialCatalog.Collations", "SQLean.InitialCatalog.Operators", "SQLean.DDLContract.TableStorageSpec"}),
            ("RoutineOptions", {"SQLean.InitialCatalog.Creation"}),
            ("Descriptions", {"SQLean.InitialCatalog.RoutineLookup", "SQLean.CatalogObjectContract.Spec"}),
            ("EarlyUtility", {"SQLean.InitialCatalog.Spec", "SQLean.PostgresEncoding",
                              "SQLean.SelectContract.MalformedInput"}),
            ("Objects", {"SQLean.PostgresEncoding", "SQLean.InitialCatalog.Descriptions", "SQLean.InitialCatalog.Collations",
                         "SQLean.InitialCatalog.Operators", "SQLean.InitialCatalog.FunctionInventory",
                         "SQLean.CatalogObjectContract.Spec", "SQLean.EventTriggerContract.Spec",
                         "SQLean.CollationDefinitionContract.Spec", "SQLean.SearchDefinitionContract.Spec"}),
        ):
            normative_dependencies["SQLean.InitialCatalog." + name] = rules.union(
                *(normative_dependencies[spec] for spec in rules))
        normative_dependencies["SQLean.InitialCatalog.Foreign"] = (
            {"SQLean.InitialCatalog.Spec", "SQLean.ForeignContract.Spec", "SQLean.ForeignTableContract.Spec",
             "SQLean.SelectContract.LiteralInput"} | normative_dependencies["SQLean.InitialCatalog.Spec"] |
            normative_dependencies["SQLean.ForeignTableContract.Spec"])

        sql_rules = {"SQLean.RoutineContract.Spec", "SQLean.LanguageRoutineContract.Spec",
                     "SQLean.WindowContract.Spec"}
        normative_dependencies["SQLean.RoutineContract.SQLDefinition"] = sql_rules.union(
            *(normative_dependencies[owner] for owner in sql_rules))
        normative_dependencies["SQLean.RoutineContract.InitialCatalog"] = (
            stock_names | {"SQLean.RoutineContract.SQLDefinition", "SQLean.InitialCatalog.Settings"} |
            normative_dependencies["SQLean.RoutineContract.SQLDefinition"] |
            normative_dependencies["SQLean.InitialCatalog.Settings"])
        # Cursors can keep the declarative result of the same query
        # descriptor relation as views. No executable inference imports.
        cursor_rules = {"SQLean.SelectContract.Descriptor.Spec"} | normative_dependencies["SQLean.SelectContract.Descriptor.Spec"]
        for spec, dependencies in normative_dependencies.items():
            if spec == "SQLean.CursorContract.Spec" or "SQLean.CursorContract.Spec" in dependencies:
                dependencies.update(cursor_rules)
        # Only the two setting rules and their reviewed consumers use
        # client encoding negotiation. Keep the lookup itself independent
        # of all contracts, syntax, parsers and executable inference.
        encoding = {"SQLean.ClientEncoding", "SQLean.PostgresEncoding"}
        for module in encoding:
            permitted = encoding if module == "SQLean.ClientEncoding" else {module}
            extra = local_import_closure(root, module) - permitted
            if extra:
                raise ValueError(f"{module} imports unreviewed encoding dependencies: "
                                 + ", ".join(sorted(extra)))
        for spec, dependencies in normative_dependencies.items():
            if spec == settings_spec or {settings_spec, "SQLean.RoleContract.Settings"} & dependencies:
                dependencies.update(encoding)
        # Both numeric readers may import only the independent bounds
        # and rounding module. Neither can use the session specification,
        # a syntax reader, or the other numeric reader.
        numeric = "SQLean.NumericSetting"
        reader = "SQLean.RoleContract.Numbers"
        offset = "SQLean.TimeZoneOffset"
        # Session and routine settings share the same pure binary rounding
        # functions. The shared module must itself remain import-free.
        estimate = "SQLean.RoutinePropertyContract.Estimate"
        routine_properties = "SQLean.RoutinePropertyContract.Spec"
        for module, permitted in ((numeric, {numeric}), (reader, {reader, numeric}),
                                  (offset, {offset, numeric}), (estimate, {estimate})):
            extra = local_import_closure(root, module) - permitted
            if extra:
                raise ValueError(f"{module} imports unreviewed numeric dependencies: "
                                 + ", ".join(sorted(extra)))
        for spec, dependencies in normative_dependencies.items():
            if spec == settings_spec or settings_spec in dependencies:
                dependencies.update({numeric, offset})
            if {settings_spec, routine_properties} & (dependencies | {spec}):
                dependencies.add(estimate)
            if "SQLean.RoleContract.Settings" in dependencies:
                dependencies.update({reader, numeric, offset})
        # Window expressions and stored PREPARE definitions can carry
        # aggregate and correlated-predicate derivations. The executable
        # checkers and rendering helpers stay outside this boundary.
        for spec, deps in normative_dependencies.items():
            if ("SQLean.WindowContract.Spec" in deps or spec == "SQLean.PreparedContract.Spec"
                    or "SQLean.PreparedContract.Spec" in deps):
                deps.update({"SQLean.AggregateContract.Spec", "SQLean.CorrelatedContract.Spec"})
        for spec, dependencies in normative_dependencies.items():
            if not root.joinpath(*spec.split(".")).with_suffix(".lean").is_file():
                continue
            extra = local_import_closure(root, spec) - (allowed | dependencies | {spec})
            if extra:
                raise ValueError(f"{spec} imports modules outside its reviewed normative boundary: "
                                 + ", ".join(sorted(extra)))
            print(f"PASS: {spec} imports only normative rules and immutable syntax", flush=True)
    syntax_boundary = {
        "SQLean.RenderContract.Profile",
        "SQLean.AdvancedSyntax", "SQLean.OperatorObjectSyntax", "SQLean.RuleSyntax", "SQLean.OpFamilySyntax", "SQLean.ForeignTableSyntax", "SQLean.EventTriggerSyntax", "SQLean.SequenceSyntax", "SQLean.DatabaseSyntax", "SQLean.RoleSettingSyntax", "SQLean.MembershipSyntax", "SQLean.RoleSyntax", "SQLean.EnumSyntax", "SQLean.GucSyntax", "SQLean.ExplainSyntax", "SQLean.TransactionSyntax", "SQLean.CreateSchemaSyntax", "SQLean.IndexSyntax", "SQLean.SyntaxBase", "Std",
    }
    constraint_actions = "SQLean.ConstraintActions"
    if root.joinpath(*constraint_actions.split(".")).with_suffix(".lean").is_file():
        forbidden = local_import_closure(root, constraint_actions) - ((syntax_boundary - {"SQLean.RenderContract.Profile"}) | {constraint_actions})
        if forbidden:
            raise ValueError("ConstraintActions imports modules outside its syntax boundary: " + ", ".join(sorted(forbidden)))
    for domain in ("Admissibility", "SQLiteAdmissibility"):
        initial = f"SQLean.RenderContract.{domain}"
        if not root.joinpath(*initial.split(".")).with_suffix(".lean").is_file():
            continue
        closure = local_import_closure(root, initial)
        # Review each normative domain separately. In particular, adding a
        # parser or another domain through a shared helper must fail closed.
        forbidden = sorted(closure - (syntax_boundary | {initial}))
        if forbidden:
            raise ValueError(f"{domain} imports modules outside its reviewed syntax-only boundary: "
                             + ", ".join(forbidden))
        print(f"PASS: {domain} import closure is independent of parser, renderer, and validators",
              flush=True)
    scope_syntax = {"SQLean.AdvancedSyntax", "SQLean.OperatorObjectSyntax", "SQLean.RuleSyntax", "SQLean.OpFamilySyntax", "SQLean.ForeignTableSyntax", "SQLean.EventTriggerSyntax", "SQLean.SequenceSyntax", "SQLean.DatabaseSyntax", "SQLean.RoleSettingSyntax", "SQLean.MembershipSyntax", "SQLean.RoleSyntax", "SQLean.EnumSyntax", "SQLean.GucSyntax", "SQLean.ExplainSyntax", "SQLean.TransactionSyntax", "SQLean.CreateSchemaSyntax", "SQLean.IndexSyntax", "SQLean.SyntaxBase", "Std"}
    for domain in ("Spec", "Embedding"):
        initial = f"SQLean.ScopeContract.{domain}"
        if not root.joinpath(*initial.split(".")).with_suffix(".lean").is_file():
            continue
        allowed = scope_syntax | {initial}
        if domain == "Embedding":
            allowed.add("SQLean.ScopeContract.Spec")
        forbidden = sorted(local_import_closure(root, initial) - allowed)
        if forbidden:
            raise ValueError(f"ScopeContract.{domain} imports modules outside its reviewed "
                             "syntax-only boundary: " + ", ".join(forbidden))
        print(f"PASS: ScopeContract.{domain} import closure is independent of parser, "
              "renderer, and validators", flush=True)
    for initial in ("SQLean.PostgresGrammar.Spec", "SQLean.PostgresGrammar.Exclusion"):
        if root.joinpath(*initial.split(".")).with_suffix(".lean").is_file():
            allowed = {initial, "SQLean.PostgresGrammar.Spec", "SQLean.PostgresGrammar.Syntax", "Std"}
            forbidden = sorted(local_import_closure(root, initial) - allowed)
            if forbidden:
                raise ValueError(f"{initial} imports modules outside its reviewed syntax-only boundary: "
                                 + ", ".join(forbidden))
            print(f"PASS: {initial} is independent of lexer, LR tables, and parser", flush=True)


def check_sources(root: Path) -> list[str]:
    paths = project_sources(root)
    if not paths:
        raise ValueError("no project Lean source files found")
    failures: list[str] = []
    for path in paths:
        try:
            violations = source_violations(path.read_text(encoding="utf-8"))
            failures.extend(
                f"{path.relative_to(root)}:{token.line}:{token.column}: prohibited Lean code token {token.value!r}"
                for token in violations
            )
        except ValueError as error:
            failures.append(f"{path.relative_to(root)}: source scanning failed: {error}")
    if failures:
        raise ValueError("\n".join(failures))
    print(f"PASS: proof-policy source guard checked {len(paths)} Lean files", flush=True)
    return [module_name(path, root) for path in paths]


def audit_import_groups(modules: list[str]) -> list[tuple[str | None, list[str]]]:
    """Cover every inventoried module without colliding executable `main`s."""
    common = [module for module in modules if module not in ENTRYPOINT_MODULES]
    entrypoints = [module for module in ENTRYPOINT_MODULES if module in modules]
    if not entrypoints:
        return [(None, common)]
    return [(entrypoint, [*common, entrypoint]) for entrypoint in entrypoints]


def compiled_audit(root: Path, modules: list[str]) -> None:
    if "Tests.ProjectTrust" not in modules:
        raise ValueError("missing Tests.ProjectTrust audit module")
    # Explicit targets ensure newly added modules outside umbrella imports are
    # compiled too. Lake performs an incremental build when CI already built.
    subprocess.run(["lake", "build", *modules], cwd=root, check=True)
    with tempfile.TemporaryDirectory(prefix="sqlean-trust-") as directory:
        for entrypoint, imports in audit_import_groups(modules):
            # Executable roots declare `main`; audit each separately so every
            # declaration can be checked without import-name collisions.
            driver = Path(directory) / f"Audit{entrypoint or 'Library'}.lean"
            driver.write_text(
                "".join(f"import {module}\n" for module in imports)
                + "\nrun_cmd SQLean.Tests.Trust.auditProjectDeclarations #["
                + ", ".join(f"`{module}" for module in imports) + "]\n",
                encoding="utf-8",
            )
            subprocess.run(["lake", "env", "lean", str(driver)], cwd=root, check=True)


def compiled_guard_probes(root: Path) -> None:
    """Prove the audit fails on compiled bypass witnesses, outside the project."""
    lean_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=root, text=True
    ).strip()
    probes = [
        ("valid", "theorem honest : True := by trivial\n", None),
        ("unused_axiom", "axiom untrusted : False\n", "custom axiom"),
        ("private_axiom", "private axiom hidden : True\n", "custom axiom"),
        ("placeholder", "theorem unfinished : False := by sorry\n", "sorryAx"),
        ("native_proof", "theorem computed : (List.range 10).length = 10 := by native_decide\n", "native_decide"),
        ("unsafe_definition", "unsafe def unchecked : Nat := 1\n", "unsafe"),
    ]
    with tempfile.TemporaryDirectory(prefix="sqlean-trust-probes-") as directory:
        temporary = Path(directory)
        (temporary / "Tests").mkdir()
        # Lean resolves a top-level module directory in the first matching
        # search root. Include the auditor alongside the temporary Test module.
        for artifact in (root / ".lake/build/lib/lean/Tests").glob("ProjectTrust.olean*"):
            shutil.copy2(artifact, temporary / "Tests" / artifact.name)
        source = temporary / "Tests/TrustProbe.lean"
        driver = temporary / "Audit.lean"
        driver.write_text(
            "import Tests.TrustProbe\n"
            "run_cmd SQLean.Tests.Trust.auditProjectDeclarations #[`Tests.TrustProbe]\n",
            encoding="utf-8",
        )
        environment = dict(os.environ, LEAN_PATH=str(temporary) + os.pathsep + lean_path)
        for label, declaration, expected_failure in probes:
            source.write_text("import Tests.ProjectTrust\n" + declaration, encoding="utf-8")
            built = subprocess.run(
                ["lake", "env", "lean", "--root=" + str(temporary), "-o",
                 str(source.with_suffix(".olean")), str(source)],
                cwd=root, text=True, capture_output=True, check=False,
            )
            if built.returncode:
                raise ValueError(f"trust probe {label} failed to compile:\n{built.stdout}{built.stderr}")
            audited = subprocess.run(
                ["lean", str(driver)], cwd=root, env=environment,
                text=True, capture_output=True, check=False,
            )
            output = audited.stdout + audited.stderr
            if expected_failure is None:
                if audited.returncode or "PASS: trust audit checked" not in output:
                    raise ValueError(f"valid trust probe was rejected:\n{output}")
            elif audited.returncode == 0 or expected_failure not in output:
                raise ValueError(f"trust probe {label} did not fail for {expected_failure}:\n{output}")
    print("PASS: compiled trust guard accepted a proof and rejected 5 bypass witnesses", flush=True)


def input_inventory(root: Path) -> list[dict[str, str]]:
    """Hash source plus the audit/configuration that determines what was checked."""
    paths = project_sources(root)
    paths += [root / path for path in (
        "scripts/check_lean_trust.py", "scripts/test_lean_trust.py",
        "scripts/test_scope_contract_independence.py",
        ".github/workflows/ci.yml", "lean-toolchain", "lakefile.toml", "lakefile.lean",
    ) if (root / path).is_file()]
    return [{"path": str(path.relative_to(root)),
             "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
            for path in sorted(set(paths))]


def provenance(root: Path, inventory: list[dict[str, str]], *, source_only: bool) -> dict:
    def capture(command: list[str]) -> str | None:
        result = subprocess.run(command, cwd=root, text=True, capture_output=True, check=False)
        return result.stdout.strip() if result.returncode == 0 else None

    inventory_digest = hashlib.sha256(
        json.dumps(inventory, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    artifacts = []
    binary = root / ".lake/build/bin/sqlean"
    if binary.is_file():
        artifacts.append({"path": str(binary.relative_to(root)),
                          "sha256": hashlib.sha256(binary.read_bytes()).hexdigest()})
    if not source_only:
        for path in project_sources(root):
            artifact = root / ".lake/build/lib/lean" / path.relative_to(root).with_suffix(".olean")
            if artifact.is_file():
                artifacts.append({"path": str(artifact.relative_to(root)),
                                  "sha256": hashlib.sha256(artifact.read_bytes()).hexdigest()})
    return {
        "status": "passed",
        "scope": "source-policy" if source_only else "source-policy-and-compiled-axiom-dependencies",
        "gitHead": capture(["git", "rev-parse", "HEAD"]),
        "gitStatus": capture(["git", "status", "--porcelain"]),
        "inputInventorySha256": inventory_digest,
        "inputs": inventory,
        "artifacts": artifacts,
        "leanVersion": None if source_only else capture(["lake", "env", "lean", "--version"]),
        "allowedFoundationalAxioms": ["propext", "Classical.choice", "Quot.sound"],
        "limitations": [
            "Trusts the Lean toolchain, kernel, and imported standard libraries.",
            "Permits Lean-generated executable recursion/derived-BEq helpers only with a safe kernel declaration in the same module; their axiom dependencies remain audited.",
            "Checks proof trust dependencies; does not establish SQL semantics or contract completeness.",
            "Source scanner is a policy guard, not a security boundary against hostile metaprograms.",
            "CLI binary hash identifies the available artifact; this audit checks Lean declarations, not CLI behavior.",
        ],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-only", action="store_true", help="run the source guard without requiring Lean")
    parser.add_argument("--evidence-json", type=Path, help="write the exact checked source/artifact inventory and trust boundary")
    args = parser.parse_args()
    try:
        inventory = input_inventory(ROOT)
        modules = check_sources(ROOT)
        check_specification_independence(ROOT)
        if not args.source_only:
            compiled_audit(ROOT, modules)
            compiled_guard_probes(ROOT)
        if input_inventory(ROOT) != inventory:
            raise ValueError("project inputs changed during the trust audit; rerun on the completed source state")
        evidence = provenance(ROOT, inventory, source_only=args.source_only)
        print(f"Trust evidence: git HEAD={evidence['gitHead']}; input SHA256={evidence['inputInventorySha256']}",
              flush=True)
        if evidence["leanVersion"]:
            print(f"Toolchain: {evidence['leanVersion']}", flush=True)
        if args.evidence_json:
            args.evidence_json.parent.mkdir(parents=True, exist_ok=True)
            args.evidence_json.write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8")
            print(f"Trust evidence inventory: {args.evidence_json}", flush=True)
    except (ValueError, subprocess.CalledProcessError) as error:
        raise SystemExit(str(error)) from error


if __name__ == "__main__":
    main()
