import SQLean.SequenceSyntax

namespace SQLean.SequenceContract
open Advanced

def lower : SequenceType → Int
  | .smallint => -32768 | .integer => -2147483648 | .bigint => -9223372036854775808

def upper (t : SequenceType) : Int := -(lower t) - 1

structure Parameters where
  type : SequenceType := .bigint
  increment : Int := 1
  min : Int := 1
  max : Int := upper .bigint
  start : Int := 1
  last : Int := 1
  called : Bool := false
  cache : Int := 1
  cycle : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

def Parameters.legal (p : Parameters) : Bool :=
  lower .bigint ≤ p.increment && p.increment ≤ upper .bigint && p.increment != 0 &&
  lower p.type ≤ p.min && p.min < p.max && p.max ≤ upper p.type &&
  p.min ≤ p.start && p.start ≤ p.max && p.min ≤ p.last && p.last ≤ p.max &&
  0 < p.cache && p.cache ≤ upper .bigint

def numberInRange : SequenceOption → Bool
  | .increment n | .minimum (some n) | .maximum (some n) | .start n | .restart (some n) | .cache n =>
    lower .bigint ≤ n && n ≤ upper .bigint
  | _ => true

def optionKey : SequenceOption → Nat
  | .numericLiteral key _ => match key with
    | .increment => 1 | .min => 2 | .max => 3 | .start => 4 | .restart => 5 | .cache => 6
  | .asType _ | .asNamed _ | .asInterval _ => 0 | .increment _ => 1 | .minimum _ => 2 | .maximum _ => 3
  | .start _ => 4 | .restart _ => 5 | .cache _ => 6 | .cycle _ => 7 | .owned _ | .ownedName _ => 8 | .logged _ => 9 | .sequenceName _ => 10

/-- Computes the physical last_value/is_called pair separately from the saved START value.
A type change resets an old type extreme even when the new increment points the other way. -/
def parameters (old : Option Parameters) (opts : List SequenceOption) : Parameters := Id.run do
  let before := old.getD {}
  let asType := opts.findSome? (fun o => match o with | .asType t => some t | _ => none)
  let t := asType.getD before.type
  let inc := (opts.findSome? (fun o => match o with | .increment v => some v | _ => none)).getD before.increment
  let resetMin := old.isSome && asType.isSome && before.min == lower before.type
  let resetMax := old.isSome && asType.isSome && before.max == upper before.type
  let minOpt := opts.findSome? (fun o => match o with | .minimum v => some v | _ => none)
  let maxOpt := opts.findSome? (fun o => match o with | .maximum v => some v | _ => none)
  let min := minOpt.join.getD (if old.isNone || minOpt.isSome || resetMin then
    (if inc < 0 || resetMin then lower t else 1) else before.min)
  let max := maxOpt.join.getD (if old.isNone || maxOpt.isSome || resetMax then
    (if inc > 0 || resetMax then upper t else -1) else before.max)
  let start := (opts.findSome? (fun o => match o with | .start v => some v | _ => none)).getD
    (if old.isSome then before.start else if inc > 0 then min else max)
  let restart := opts.findSome? (fun o => match o with | .restart v => some v | _ => none)
  let last := restart.join.getD (if restart.isSome || old.isNone then start else before.last)
  let cache := (opts.findSome? (fun o => match o with | .cache v => some v | _ => none)).getD before.cache
  let cycle := (opts.findSome? (fun o => match o with | .cycle v => some v | _ => none)).getD before.cycle
  return ⟨t,inc,min,max,start,last,old.isSome && restart.isNone && before.called,cache,cycle⟩

end SQLean.SequenceContract
