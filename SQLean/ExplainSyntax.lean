import Std

namespace SQLean.Advanced

inductive ExplainFlag where
  | analyze | verbose | costs | settings | buffers | wal | timing | summary | genericPlan
  deriving Repr, BEq, DecidableEq, Inhabited

def ExplainFlag.name : ExplainFlag → String
  | .analyze => "analyze" | .verbose => "verbose" | .costs => "costs" | .settings => "settings"
  | .buffers => "buffers" | .wal => "wal" | .timing => "timing" | .summary => "summary"
  | .genericPlan => "generic_plan"

def ExplainFlag.parse? (name : String) : Option ExplainFlag :=
  [.analyze, .verbose, .costs, .settings, .buffers, .wal, .timing, .summary, .genericPlan].find?
    (fun flag => flag.name == name)

inductive ExplainFormat where
  | text | json | xml | yaml
  deriving Repr, BEq, DecidableEq, Inhabited

def ExplainFormat.name : ExplainFormat → String
  | .text => "text" | .json => "json" | .xml => "xml" | .yaml => "yaml"

/-- PostgreSQL's utility_option_arg distinguishes an omitted value, a
string (including identifier-valued options), and a numeric constant. -/
inductive ExplainArgument where
  | omitted | text (value : String) | numeric (value : String)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive ExplainOption where
  | flag (key : ExplainFlag) (enabled : Bool)
  | format (value : ExplainFormat)
  | setting (name : String) (argument : ExplainArgument)
  deriving Repr, BEq, DecidableEq, Inhabited

private def flagValue : ExplainArgument → Option Bool
  | .omitted => some true
  | .numeric s => match s.toInt? with | some 1 => some true | some 0 => some false | _ => none
  | .text s => match s.toLower with | "true" | "on" => some true | "false" | "off" => some false | _ => none

/-- ExplainQuery processes each DefElem before advancing to later settings.
Invalid earlier options cannot be masked by a later value. -/
def explainSetting (name : String) (value : ExplainArgument) : Except String ((ExplainFlag × Bool) ⊕ ExplainFormat) := do
  if name == "format" then
    match value with
    | .omitted => throw "42601"
    | .text "text" => return .inr .text
    | .text "xml" => return .inr .xml
    | .text "json" => return .inr .json
    | .text "yaml" => return .inr .yaml
    | _ => throw "22023"
  let some flag := ExplainFlag.parse? name | throw "42601"
  let some enabled := flagValue value | throw "42601"
  return .inl (flag,enabled)

def ExplainOption.fromSetting (name : String) (value : ExplainArgument) : ExplainOption :=
  -- Keep omitted, numeric and ON/OFF inputs distinct in the raw option.
  -- Only fold a value when rendering that constructor recreates the same node.
  match value, explainSetting name value with
  | .text "true", .ok (.inl (k,true)) => .flag k true
  | .text "false", .ok (.inl (k,false)) => .flag k false
  | _, .ok (.inr f) => .format f
  | _, _ => .setting name value

def ExplainOption.decode : ExplainOption → Except String ((ExplainFlag × Bool) ⊕ ExplainFormat)
  | .flag k b => .ok (.inl (k,b))
  | .format f => .ok (.inr f)
  | .setting k v => explainSetting k v

def ExplainOption.sql : ExplainOption → String
  | .flag key enabled => key.name.toUpper ++ (if enabled then " TRUE" else " FALSE")
  | .format value => "FORMAT " ++ value.name.toUpper
  | .setting name value =>
    let key := if (ExplainFlag.parse? name).isSome || name == "format" then name.toUpper
      else "\"" ++ name.replace "\"" "\"\"" ++ "\""
    key ++ match value with
    | .omitted => "" | .text "off" => " OFF" | .text "on" => " ON"
    | .text s => " '" ++ s.replace "'" "''" ++ "'" | .numeric s => " " ++ s

def explainOptionError (opts : List ExplainOption) : Option String :=
  opts.findSome? fun o => match o.decode with | .error code => some code | .ok _ => none

/-- PostgreSQL retains the last value of each successfully decoded option. -/
def explainFlag (opts : List ExplainOption) (flag : ExplainFlag) : Bool :=
  opts.foldl (fun prior opt => match opt.decode with
    | .ok (.inl (k,b)) => if k == flag then b else prior
    | _ => prior) false

def explainFormat (opts : List ExplainOption) : ExplainFormat :=
  opts.foldl (fun prior opt => match opt.decode with | .ok (.inr f) => f | _ => prior) .text

end SQLean.Advanced

namespace SQLean.ExplainContract
open Advanced

/-- Only enabled instrumentation options require execution. BUFFERS can
report planning activity by itself on PostgreSQL 16. -/
def OptionsValid (opts : List ExplainOption) : Prop :=
  explainOptionError opts = none ∧
  (explainFlag opts .timing = true → explainFlag opts .analyze = true) ∧
  (explainFlag opts .wal = true → explainFlag opts .analyze = true) ∧
  (explainFlag opts .genericPlan = true → explainFlag opts .analyze = false)

instance (opts : List ExplainOption) : Decidable (OptionsValid opts) := by
  unfold OptionsValid
  infer_instance

end SQLean.ExplainContract
