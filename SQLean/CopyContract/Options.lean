import SQLean.AdvancedSyntax
import SQLean.PostgresEncoding

namespace SQLean.CopyContract
open Advanced

def profileName := "sqlean-pg16-copy-v0.1"

inductive Format where | text | csv | binary deriving Repr, BEq, Inhabited
inductive Header where | off | on | matchColumns deriving Repr, BEq, Inhabited
structure Options where
  format : Format
  delimiter : String
  nullMarker : String
  defaultMarker : Option String
  header : Header
  quote : Option String
  escape : Option String
  freeze : Bool
  forceQuoteAll : Bool
  forceQuote : List Name
  forceNotNull : List Name
  forceNull : List Name
  encoding : String
  deriving Repr, BEq, Inhabited

inductive Error where
  | syntax | value | feature | column | duplicate | privilege | relativePath | badReference | outside | missingRelation | notFresh
  deriving Repr, BEq, DecidableEq

private def asText : CopyValue → Except Error String
  | .scalar (.text s) | .scalar (.numeric s) => pure s
  | .scalar (.integer i) => pure (toString i)
  | _ => throw .syntax

private def boolValue : CopyValue → Except Error Bool
  | .scalar .omitted | .scalar (.integer 1) => pure true
  | .scalar (.integer 0) => pure false
  | .scalar (.text t) =>
    if ["true","on"].contains t.toLower then pure true
    else if ["false","off"].contains t.toLower then pure false else throw .syntax
  | _ => throw .syntax

private def headerValue (input : Bool) (v : CopyValue) : Except Error Header := do
  if let .scalar (.text t) := v then
    if t.toLower == "match" then if input then return .matchColumns else throw .feature
  return if ← boolValue v then .on else .off

private def names : CopyValue → Except Error (List Name)
  | .names ns => pure ns | _ => throw .value

def options (input : Bool) (opts : List (Name × CopyValue)) : Except Error Options := do
  let ks := opts.map Prod.fst
  unless ks.Nodup do throw .syntax
  unless ks.all (["format","freeze","delimiter","null","default","header","quote","escape","force_quote","force_not_null","force_null","encoding","convert_selectively"].contains ·) do throw .syntax
  if ks.contains "convert_selectively" then throw .outside
  let raw ← (opts.lookup "format").mapM asText
  let fmt ← match raw.getD "text" with
    | "text" => pure Format.text | "csv" => pure .csv | "binary" => pure .binary | _ => throw .value
  let csv := fmt == .csv
  let freeze := (← (opts.lookup "freeze").mapM boolValue).getD false
  let delim ← (opts.lookup "delimiter").mapM asText
  let marker ← (opts.lookup "null").mapM asText
  let defaultMarker ← (opts.lookup "default").mapM asText
  let header := (← (opts.lookup "header").mapM (headerValue input)).getD .off
  let quote ← (opts.lookup "quote").mapM asText
  let escape ← (opts.lookup "escape").mapM asText
  let q := quote.getD "\""
  let esc := escape.getD q
  let force := opts.lookup "force_quote"
  let forceAll := force == some .all
  let qs ← if forceAll then pure [] else do pure ((← force.mapM names).getD [])
  let nn := (← (opts.lookup "force_not_null").mapM names).getD []
  let nl := (← (opts.lookup "force_null").mapM names).getD []
  let enc := (← (opts.lookup "encoding").mapM asText).getD "UTF8"
  let some (_,encoding) := PostgresEncoding.resolve enc | throw .value
  unless encoding == "UTF8" do throw .outside
  if fmt == .binary && (delim.isSome || marker.isSome || defaultMarker.isSome) then throw .syntax
  let d := delim.getD (if csv then "," else "\t")
  let m := marker.getD (if csv then "" else "\\N")
  unless d.utf8ByteSize == 1 do throw .feature
  if (d ++ m ++ defaultMarker.getD "").toList.any (fun c => c == '\n' || c == '\r') then throw .value
  if !csv && ["\\","."].contains d then throw .value
  if !csv && d.toList.any (fun c => c.isDigit || c.isLower) then throw .value
  if fmt == .binary && header != .off then throw .feature
  if !csv && (quote.isSome || escape.isSome || force.isSome || !nn.isEmpty || !nl.isEmpty) then throw .feature
  if csv && (q.utf8ByteSize != 1 || esc.utf8ByteSize != 1) then throw .feature
  if csv && d == q then throw .value
  if (input && force.isSome) || (!input && (!nn.isEmpty || !nl.isEmpty || defaultMarker.isSome)) then throw .feature
  if m.contains d || (csv && m.contains q) then throw .feature
  if defaultMarker.any (fun t => t == m || t.contains d || (csv && t.contains q)) then throw .feature
  return ⟨fmt,d,m,defaultMarker,header,if csv then some q else none,if csv then some esc else none,
    freeze,forceAll,qs,nn,nl,"UTF8"⟩

end SQLean.CopyContract
