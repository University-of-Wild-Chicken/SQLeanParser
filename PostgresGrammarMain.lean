import SQLean.PostgresGrammar.Report

open SQLean.PostgresGrammar

private def usage : String :=
  "Usage: sqlean_pg_grammar [--mode NAME] [--prove-rejection] [--preorder] [--max-transitions N] [--jsonl | --file PATH | SQL]\n\
   Modes: default, type-name, plpgsql-expr, plpgsql-assign1, plpgsql-assign2, plpgsql-assign3.\n\
   With no SQL, read stdin. --jsonl reads {id,sql} per line using the selected mode.\n\
   Each successful report certifies a grammar derivation and exact source preservation.\n\
   --preorder includes all production occurrences in tree order, including duplicates.\n\
   --prove-rejection searches for an independent exclusion proof on at most 16 parser tokens.\n\
   SQL static validity and PostgreSQL C semantic actions are unchecked."

private inductive Input where
  | sql (source : String)
  | file (path : String)
  | jsonl

private structure Options where
  mode : Option RawParseMode := none
  fuel : Option Nat := none
  input : Option Input := none
  help : Bool := false
  proveRejection : Bool := false
  preorder : Bool := false

private def Options.withInput (options : Options) (input : Input) : Except String Options :=
  if options.input.isSome then .error "supply exactly one SQL argument, --file PATH, or --jsonl"
  else .ok { options with input := some input }

private def parseArgs : List String → Options → Except String Options
  | [], options => pure options
  | "--help" :: rest, options => parseArgs rest { options with help := true }
  | "--max-transitions" :: value :: rest, options => do
      if options.fuel.isSome then throw "--max-transitions may only be specified once"
      let some fuel := value.toNat? | throw "--max-transitions requires a nonnegative integer"
      parseArgs rest { options with fuel := some fuel }
  | "--preorder" :: rest, options => do
      if options.preorder then throw "--preorder may only be specified once"
      parseArgs rest {options with preorder := true}
  | "--prove-rejection" :: rest, options => do
      if options.proveRejection then throw "--prove-rejection may only be specified once"
      parseArgs rest {options with proveRejection := true}
  | "--mode" :: name :: rest, options => do
      if options.mode.isSome then throw "--mode may only be specified once"
      let some mode := RawParseMode.ofString? name | throw s!"unknown grammar mode: {name}"
      parseArgs rest { options with mode := some mode }
  | "--jsonl" :: rest, options => do parseArgs rest (← options.withInput .jsonl)
  | "--file" :: path :: rest, options => do parseArgs rest (← options.withInput (.file path))
  | ["--max-transitions"], _ => throw "--max-transitions requires a nonnegative integer"
  | ["--mode"], _ => throw "--mode requires a grammar mode name"
  | ["--file"], _ => throw "--file requires a path"
  | arg :: rest, options => do parseArgs rest (← options.withInput (.sql arg))

private def readStdin : IO String := do
  let input ← IO.getStdin
  let mut chunks := #[]
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    chunks := chunks.push line
  pure (String.join chunks.toList)

private def batch (mode : RawParseMode) (fuel : Nat) (proveRejection preorder : Bool) : IO UInt32 := do
  let input ← IO.getStdin
  let mut result : UInt32 := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let decoded := do
      let json ← Lean.Json.parse line
      let id ← json.getObjValAs? String "id"
      let sql ← json.getObjValAs? String "sql"
      pure (id, sql)
    match decoded with
    | .error error =>
        IO.println (Lean.Json.mkObj [
          ("status", Lean.toJson "invalid-request"), ("diagnostic", Lean.toJson error)]).compress
        result := 2
    | .ok (id, sql) =>
        let (report, code) := reportMode mode sql fuel proveRejection preorder
        IO.println (Lean.Json.mkObj [
          ("id", Lean.toJson id), ("result", report)]).compress
        if result == 0 && code != 0 then result := code
  pure result

def main (args : List String) : IO UInt32 := do
  let options ← match parseArgs args {} with
    | .ok options => pure options
    | .error message =>
      (← IO.getStderr).putStrLn s!"{message}\n{usage}"
      return 2
  if options.help then
    IO.println usage
    return 0
  let mode := options.mode.getD .default
  let fuel := options.fuel.getD 1000000
  let source ← match options.input with
    | none => readStdin
    | some (.file path) => IO.FS.readFile path
    | some (.sql sql) => pure sql
    | some .jsonl => return ← batch mode fuel options.proveRejection options.preorder
  let (report, code) := reportMode mode source fuel options.proveRejection options.preorder
  IO.println report.compress
  pure code
