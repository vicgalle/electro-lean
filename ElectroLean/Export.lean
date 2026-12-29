import ElectroLean.Netlist
import ElectroLean.Units
/-! # Readable output: descriptions and SPICE decks (display only, not verified) -/
namespace ElectroLean

/-- Exact decimal when there is one of reasonable length, otherwise truncated. -/
def decimal (x : Rat) : String :=
  let a := if x < 0 then -x else x
  let n := (a * 1000000000000000000).floor.toNat
  let e := 1000000000000000000
  let f := ((toString (e + n % e)).drop 1).toString
  let f := (f.dropEndWhile (· == '0')).toString
  (if x < 0 then "-" else "") ++ toString (n / e) ++ (if f.isEmpty then "" else "." ++ f)

/-- A resistor. Its rating is worth a mention above the usual 1/4 W. -/
def Part.ohms (r : Part) : String := s!"{siPrefix r.nominal}Ω" ++
  match r.max with
  | some w => if 1/4 < w then s!" {decimal w}W" else ""
  | none => ""
/-- A capacitor. Its rating is worth a mention above the usual 50 V. -/
def Part.farads (c : Part) : String := s!"{siPrefix c.nominal}F" ++
  match c.max with
  | some v => if 50 < v then s!" {decimal v}V" else ""
  | none => ""
/-- An inductor. There is no usual current rating, so it is mentioned whenever it is known. -/
def Part.henries (l : Part) : String := s!"{siPrefix l.nominal}H" ++
  match l.max with
  | some a => s!" {siPrefix a}A"
  | none => ""

def Diode.describe (d : Diode) : String := s!"{siPrefix d.vmin}–{siPrefix d.vmax}V"

def Stage.describe : Stage Part → String
  | .series r => s!"series {r.ohms}"
  | .shunt r => s!"shunt {r.ohms}"
  | .shuntC c => s!"shunt {c.farads}"
  | .seriesC c => s!"series {c.farads}"
  | .seriesL l => s!"series {l.henries}"
  | .shuntL l => s!"shunt {l.henries}"
  | .buffer => "buffer"
  | .noninv a b => s!"non-inverting amp (Rf {a.ohms}, Rg {b.ohms})"
  | .inv a b => s!"inverting amp (Rin {a.ohms}, Rf {b.ohms})"
  | .seriesD d => s!"series diode ({d.describe})"
  | .shuntD d => s!"shunt diode ({d.describe})"
  | .follower q => s!"NPN follower (β ≥ {siPrefix q.betaMin})"
  | .npnInv q rc => s!"NPN switch (β ≥ {siPrefix q.betaMin}, Rc {rc.ohms})"
  | .nmosInv m rd => s!"NMOS switch (on at {siPrefix m.von}V, Rd {rd.ohms})"

def Circuit.describe (c : Circuit) : String :=
  if c.isEmpty then "in ── out" else "in ─ " ++ " ─ ".intercalate (c.map Stage.describe) ++ " ─ out"

/-- Rational approximation of `ln (b / a)`, for the illustrative SPICE models only. -/
private def lnRatio (a b : Rat) : Float :=
  let f (q : Rat) := Float.ofInt q.num / Float.ofNat q.den
  Float.log (f b / f a)
private def toF (q : Rat) : Float := Float.ofInt q.num / Float.ofNat q.den

/-- Scientific notation: `toString` on a `Float` keeps only six decimals. -/
private def sci (x : Float) : String := Id.run do
  if x == 0 then return "0"
  let (sgn, a) := if x < 0 then ("-", -x) else ("", x)
  let e := (Float.log10 a).floor
  let m := a / Float.pow 10 e
  return s!"{sgn}{m}e{if e < 0 then "-" else ""}{(Float.abs e).toUInt64}"

/-- Exponential through `(vmin, leak)` and `(vmax, imax)`. The junction in the middle of the contract
would do as well; any curve in the contract will. -/
private def junction (vmin vmax leak imax : Rat) : Float × Float :=
  let nvt := (toF vmax - toF vmin) / lnRatio leak imax
  (toF leak * Float.exp (-(toF vmin) / nvt), nvt / 0.025852)

/-- One SPICE card, preceded by a `.model` line for devices. Everything after `;` is a comment that
states the contract and the ratings. -/
private def Elem.card (vcc : Rat) (i : Nat) : Elem Part → List String
  | .res a b r => [s!"R{i} {a} {b} {two r "W"}"]
  | .cap a b r => [s!"C{i} {a} {b} {two r "V"}"]
  | .ind a b r => [s!"L{i} {a} {b} {two r "A"}"]
  | .opamp p n o => [s!"E{i} {o} 0 {p} {n} 1e9"]
  | .supply n => [s!"V{i} {n} 0 {decimal vcc} ; supply"]
  | .diode a b d =>
    let (is, n) := junction d.vmin d.vmax d.leak d.imax
    [s!".model DM{i} D(IS={sci is} N={sci n})",
     s!"D{i} {a} {b} DM{i} ; diode vmin={decimal d.vmin} vmax={decimal d.vmax} leak={decimal d.leak} imax={
       decimal d.imax} pmax={decimal d.pMax}"]
  | .npn c b e q =>
    -- the base junction reaches `vbeMax` at the rated emitter current
    let bf := (q.betaMin + q.betaMax) / 2
    let (ib, n) := junction q.vbeMin q.vbeMax q.leak (q.ieMax / (q.betaMin + 1))
    [s!".model QM{i} NPN(IS={sci (ib * toF bf)} BF={decimal bf} NF={sci n} NR={sci n})",
     s!"Q{i} {c} {b} {e} QM{i} ; npn vbemin={decimal q.vbeMin} vbemax={decimal q.vbeMax} betamin={
       decimal q.betaMin} betamax={decimal q.betaMax} vcesat={decimal q.vceSat} leak={decimal q.leak
       } leakc={decimal q.leakC} iemax={decimal q.ieMax} vcemax={decimal q.vceMax} pmax={decimal q.pMax}"]
  | .nmos d g s m =>
    -- square law with the guaranteed on-resistance at `von` and a threshold at `vth`
    [s!".model MM{i} NMOS(LEVEL=1 VTO={decimal m.vth} KP={sci (1 / (toF m.ron * (toF m.von - toF m.vth)))})",
     s!"M{i} {d} {g} {s} {s} MM{i} L=1u W=1u ; nmos vth={decimal m.vth} von={decimal m.von} ron={
       decimal m.ron} leak={decimal m.leak} idmax={decimal m.idMax} vgsmax={decimal m.vgsMax} vdsmax={
       decimal m.vdsMax} pmax={decimal m.pMax}"]
where two (r : Part) (unit : String) :=
  let rating := match r.max with | some x => s!" max={decimal x}{unit}" | none => ""
  s!"{decimal r.nominal} ; tol={decimal (r.tol * 100)}%{rating}"

/-- SPICE cards for the compiled netlist: the very object the theorems talk about. Op-amps become
high-gain voltage-controlled sources, so SPICE sees neither their rails nor their bandwidth.
Transistors and diodes get one illustrative `.model` out of the many that satisfy their contract. -/
def Circuit.spice (c : Circuit) (title : String := "electro-lean") (vcc : Rat := 5) : String :=
  let cards := (Chain.compile c 1).zipIdx.flatMap fun (e, i) => e.card vcc (i + 1)
  "\n".intercalate ([s!"* {title}", s!"* in=1 out={Chain.outNode c 1}"] ++ cards ++ [".end"]) ++ "\n"

end ElectroLean
