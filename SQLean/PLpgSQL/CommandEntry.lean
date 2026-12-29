import SQLean.PLpgSQL.DynamicObligation

/-! Supply the actual EXECUTE text to an already checked frame. The command
has no USING values and cannot see the enclosing function's parameters.
PREPARE and view frames need additional session evidence. -/
namespace SQLean.PLpgSQL.CommandEntry
open Advanced SelectContract DynamicObligation

/-- The frame's target fixes the empty user catalog. A different catalog
or additional invocation arguments need a different entry judgment. -/
private def compatible (schema text : String) (initial : Bool) : Bool :=
  let doc := (Lean.Json.parse schema).toOption.getD .null
  let fields := [("tables",Lean.Json.arr #[]),("plpgsqlCommandText",Lean.Json.str text)]
  (!initial && doc == Lean.Json.mkObj fields) ||
    doc == Lean.Json.mkObj (("plpgsqlInitialCatalog",.bool initial) :: fields)

private def discharge? {r : Routine} {schema text : String} {initial : Bool}
    (supplied : CommandBinding.decode schema = some ⟨some text,initial⟩) :
    (frame : Frame r) → Option (PLift (frame.Residual schema))
  | .direct d => do
    match parsed : CommandBinding.template text with
    | some (.runtime (.literal (.text sql))) =>
      if blank : emptyDynamicText sql = true then
        return ⟨⟨text,initial,_,false,[],supplied,parsed,DynamicValid.empty blank .nil⟩⟩
      none
    | some (.template cmd) =>
      let ctx := d.hole.inner d.context
      let sql ← (WithContract.analyze 1024 .basicV37 ctx.catalog (usingParameters []) [] cmd).toOption
      if numbered : ∀ p ∈ sql.uses, NumberedPositive p then
        return ⟨⟨text,initial,_,_,sql.output,supplied,parsed,DynamicValid.template .nil sql.valid numbered⟩⟩
      none
    | _ => none
  | .capture _ => do
    match parsed : CommandBinding.template text with
    | some (.template (.query q)) =>
      let sql ← (WithContract.analyze 1024 .basicV37 [] [] [] (.query q)).toOption
      if closed : sql.uses = [] then
        if columns : CommandBinding.serializable sql.output = true then
          return ⟨⟨text,initial,q,sql.output,supplied,parsed,closed ▸ sql.valid,columns⟩⟩
      none
    | _ => none
  | .stock .. => do
    if stock : initial = true then
      match safe : CommandBinding.stockInput text with
      | some () => return ⟨⟨text,stock ▸ supplied,safe⟩⟩
      | none => none
    none
  | .prepare .. | .view .. => none

/-- Discharge only the residual of the selected frame. A failed lookup,
unsupported command or incompatible descriptor leaves the obligation open. -/
def check? {r : Routine} (frame : Frame r) (schema : String) :
    Option (PLift (frame.Residual schema)) := do
  match supplied : CommandBinding.decode schema with
  | some ⟨some text,initial⟩ =>
    guard (compatible schema text initial)
    discharge? supplied frame
  | _ => none

end SQLean.PLpgSQL.CommandEntry
