/-!
# Dimensions and quantities

A quantity is a rational number (in SI base units) indexed by its physical dimension, so
"passed a capacitance where a resistance was expected" is an ordinary Lean type error.
Volt, ampere and second generate every dimension we need.

Literals are written `q[3.3 V]`, `q[10 kΩ]`, `q[3.3 V ± 2 %]`, `q[0 V .. 5 V]`.
-/
namespace ElectroLean

/-- Exponents of volt, ampere and second. -/
structure Dim where
  volt : Int
  amp  : Int
  sec  : Int
  deriving DecidableEq, Repr

namespace Dim
def one     : Dim := ⟨0, 0, 0⟩
def voltage : Dim := ⟨1, 0, 0⟩
def current : Dim := ⟨0, 1, 0⟩
def time    : Dim := ⟨0, 0, 1⟩
def mul (a b : Dim) : Dim := ⟨a.volt + b.volt, a.amp + b.amp, a.sec + b.sec⟩
def div (a b : Dim) : Dim := ⟨a.volt - b.volt, a.amp - b.amp, a.sec - b.sec⟩
def resistance  : Dim := div voltage current
def capacitance : Dim := div (mul current time) voltage
def inductance  : Dim := div (mul voltage time) current
def frequency   : Dim := div one time
def power       : Dim := mul voltage current
end Dim

/-- A quantity of dimension `d`, stored in SI base units. -/
structure Q (d : Dim) where
  si : Rat
  deriving DecidableEq, Repr

namespace Q
instance : Add (Q d) := ⟨fun a b => ⟨a.si + b.si⟩⟩
instance : Sub (Q d) := ⟨fun a b => ⟨a.si - b.si⟩⟩
instance : Neg (Q d) := ⟨fun a => ⟨-a.si⟩⟩
instance : HMul (Q d) (Q e) (Q (d.mul e)) := ⟨fun a b => ⟨a.si * b.si⟩⟩
instance : HDiv (Q d) (Q e) (Q (d.div e)) := ⟨fun a b => ⟨a.si / b.si⟩⟩
end Q

abbrev Voltage     := Q .voltage
abbrev Current     := Q .current
abbrev Resistance  := Q .resistance
abbrev Capacitance := Q .capacitance
abbrev Inductance  := Q .inductance
abbrev Frequency   := Q .frequency
abbrev Ratio       := Q .one

/-- A closed range of quantities. -/
structure Range (d : Dim) where
  lo : Q d
  hi : Q d
  deriving DecidableEq, Repr

/-- An exact quantity is a degenerate range. -/
instance : Coe (Q d) (Range d) := ⟨fun x => ⟨x, x⟩⟩

/-- `x ± p %`, ordered correctly for negative `x` too. -/
def Range.around (x : Q d) (p : Rat) : Range d :=
  let e := (if 0 ≤ x.si then x.si else -x.si) * p / 100
  ⟨⟨x.si - e⟩, ⟨x.si + e⟩⟩

open Lean in
/-- Parse a unit such as `kΩ`, `uF`, `mV`: its dimension and its scale. -/
def parseUnit (s : String) : Option (Name × Rat) :=
  let bases : List (String × Name) :=
    [("V", ``Dim.voltage), ("A", ``Dim.current), ("Ω", ``Dim.resistance), ("\u2126", ``Dim.resistance),
     ("ohm", ``Dim.resistance), ("F", ``Dim.capacitance), ("H", ``Dim.inductance), ("Hz", ``Dim.frequency),
     ("s", ``Dim.time), ("W", ``Dim.power), ("x", ``Dim.one)]
  let prefixes : List (String × Rat) :=
    [("", 1), ("k", 1000), ("M", 1000000), ("G", 1000000000), ("m", 1/1000), ("u", 1/1000000),
     ("µ", 1/1000000), ("μ", 1/1000000), ("n", 1/1000000000), ("p", 1/1000000000000)]
  bases.findSome? fun (b, d) => prefixes.findSome? fun (p, k) =>
    if p ++ b == s then some (d, k) else none

/-- A signed number followed by a unit; `x` ("times") is the dimensionless unit. -/
syntax eQty := ("-")? (num <|> scientific) ident

syntax:max (name := qLit)    "q[" eQty "]" : term
syntax:max (name := qTol)    "q[" eQty " ± " (num <|> scientific) "%" "]" : term
syntax:max (name := qRange)  "q[" eQty " .. " eQty "]" : term

open Lean Macro in
def expandQty (stx : Syntax) : MacroM Term := do
  let u := stx[2]
  let some (d, k) := parseUnit u.getId.toString
    | throwErrorAt u s!"unknown unit '{u.getId}'"
  let x : Term := ⟨stx[1]⟩
  let x : Term ← if stx[0].isNone then `(($x : Rat)) else `((-$x : Rat))
  let n := Syntax.mkNumLit (toString k.num); let m := Syntax.mkNumLit (toString k.den)
  let x ← if k == 1 then pure x else if k.den == 1 then `($x * $n) else `($x / $m)
  `((Q.mk $x : Q $(mkIdent d)))

open Lean in
macro_rules
  | `(q[$x:eQty]) => expandQty x
  | `(q[$x:eQty ± $p:num %]) => do `(Range.around $(← expandQty x) $p)
  | `(q[$x:eQty ± $p:scientific %]) => do `(Range.around $(← expandQty x) $p)
  | `(q[$x:eQty .. $y:eQty]) => do `(Range.mk $(← expandQty x) $(← expandQty y))

/-- Render a number with an SI prefix, e.g. `4.7k`. Display only (rounded). -/
def siPrefix (x : Rat) : String :=
  if x == 0 then "0" else
  let a := if x < 0 then -x else x
  let table : List (Rat × String) :=
    [(1000000000, "G"), (1000000, "M"), (1000, "k"), (1, ""), (1/1000, "m"),
     (1/1000000, "u"), (1/1000000000, "n"), (1/1000000000000, "p")]
  let (k, p) := (table.find? fun (k, _) => k ≤ a).getD (1/1000000000000, "p")
  let n := ((a / k) * 1000 + 1/2).floor.toNat
  let frac := n % 1000
  let digits := (toString (1000 + frac)).drop 1 |>.toString
  let digits := (digits.dropEndWhile (· == '0')).toString
  (if x < 0 then "-" else "") ++ toString (n / 1000)
    ++ (if digits.isEmpty then "" else "." ++ digits) ++ p

end ElectroLean
