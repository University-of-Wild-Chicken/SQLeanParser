namespace SQLean.PostgresGrammar

inductive RawParseMode where
  | default | typeName | plpgsqlExpr | plpgsqlAssign1 | plpgsqlAssign2 | plpgsqlAssign3
  deriving Repr, DecidableEq, BEq, Inhabited

def RawParseMode.label : RawParseMode → String
  | .default => "default"
  | .typeName => "type-name"
  | .plpgsqlExpr => "plpgsql-expr"
  | .plpgsqlAssign1 => "plpgsql-assign1"
  | .plpgsqlAssign2 => "plpgsql-assign2"
  | .plpgsqlAssign3 => "plpgsql-assign3"

def RawParseMode.ofString? (name : String) : Option RawParseMode :=
  [.default, .typeName, .plpgsqlExpr, .plpgsqlAssign1, .plpgsqlAssign2, .plpgsqlAssign3].find?
    (fun mode => mode.label == name)

end SQLean.PostgresGrammar
