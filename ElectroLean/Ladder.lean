import ElectroLean.Synth
import ElectroLean.Tight
import Std.Data.HashSet
/-!
# Synthesis of LC ladder filters

A seven-element ladder from E24 parts has more than 10¹⁴ assignments, and what makes a ladder work is
how its elements balance each other, so pruning one hole at a time does not get far. `synthesizeLadder`
climbs instead: starting from simple prototypes it moves elements along the kit, singly and in pairs,
to improve the worst corner of the tolerance box on a frequency grid (best-first search). All of this
is done in floating point and trusted by nobody. The best designs go to `checkTight`, which decides.
Not finding a ladder proves nothing.
-/
namespace ElectroLean

namespace Ladder

def flt (q : Rat) : Float := Float.ofInt q.num / Float.ofNat q.den

/-- One arm at one frequency: its immittance at both ends of the tolerance range. -/
structure CornerArm where
  shunt : Bool
  re₁ : Float
  im₁ : Float
  re₂ : Float
  im₂ : Float

/-- Greatest (`up`) or least `|a + b g|²` over all corners, where `(a, b)` is `(1, Z)` multiplied by
the arms from the source side. -/
def extreme (up : Bool) (g : Float) : List CornerArm → (ar ai br bi best : Float) → Float
  | [], ar, ai, br, bi, best =>
    let x := ar + g * br
    let y := ai + g * bi
    let n := x * x + y * y
    if (n < best) == up then best else n
  | s :: ss, ar, ai, br, bi, best =>
    if s.shunt then
      let best := extreme up g ss (ar + s.re₁ * br - s.im₁ * bi) (ai + s.re₁ * bi + s.im₁ * br) br bi best
      extreme up g ss (ar + s.re₂ * br - s.im₂ * bi) (ai + s.re₂ * bi + s.im₂ * br) br bi best
    else
      let best := extreme up g ss ar ai (br + s.re₁ * ar - s.im₁ * ai) (bi + s.re₁ * ai + s.im₁ * ar) best
      extreme up g ss ar ai (br + s.re₂ * ar - s.im₂ * ai) (bi + s.re₂ * ai + s.im₂ * ar) best

/-- The passive stages in floating point: both ends of the tolerance range. -/
def CornerArm.at (ω : Float) (s : Stage Itv) : Option CornerArm :=
  let const (sh : Bool) (a b : Float) : Option CornerArm := some ⟨sh, a, 0, b, 0⟩
  let imag (sh : Bool) (a b : Float) : Option CornerArm := some ⟨sh, 0, a, 0, b⟩
  match s with
  | .series r => const false (flt r.lo) (flt r.hi)
  | .shunt r => const true (1 / flt r.hi) (1 / flt r.lo)
  | .shuntC c => imag true (ω * flt c.lo) (ω * flt c.hi)
  | .seriesL l => imag false (ω * flt l.lo) (ω * flt l.hi)
  | .seriesC c => imag false (-1 / (ω * flt c.lo)) (-1 / (ω * flt c.hi))
  | .shuntL l => imag true (-1 / (ω * flt l.lo)) (-1 / (ω * flt l.hi))
  | _ => none

/-- A mask at one frequency: bounds on `|Vsource / Vout|²`, if there is anything to check. -/
structure Point where
  ω : Float
  most : Option Float
  least : Option Float

/-- Frequencies at which masks are tested, denser towards the ends of a band. -/
def points (S : Spec) (n : Nat) : List Point :=
  S.bands.flatMap fun b =>
    let lo := flt b.omega.lo
    let hi := flt b.omega.hi
    let glo := flt b.gain.lo.si
    let ghi := flt b.gain.hi.si
    -- no passive circuit gets past the available power of the source
    let free := 1 ≤ b.gain.hi.si * b.gain.hi.si * (4 * (S.srcZ.lo * S.loadG.lo))
    let most := if glo > 0 then some (1 / (glo * glo)) else none
    let least := if free then none else some (1 / (ghi * ghi))
    let ws := (List.range (n + 1)).flatMap fun i =>
      let t := (1 - Float.cos (3.14159265358979 * i.toFloat / n.toFloat)) / 2
      let lin := lo + (hi - lo) * t
      -- wide bands also get logarithmic spacing
      if lo > 0 && hi > 20 * lo && 0 < i && i < n then [lin, lo * Float.exp (t * Float.log (hi / lo))]
      else [lin]
    if most.isNone && least.isNone then [] else
      ws.map fun w => ⟨if w > 0 then w else hi * 1e-6, most, least⟩

/-- How far the worst corner stays inside the masks (negative: outside), as a logarithm. -/
def score (S : Spec) (ps : List Point) (c : Circuit) : Float :=
  let zlo := flt S.srcZ.lo
  let zhi := flt S.srcZ.hi
  let glo := flt S.loadG.lo
  let ghi := flt S.loadG.hi
  let C := c.itvs
  ps.foldl (init := 1e9) fun acc p =>
    let as := C.filterMap (CornerArm.at p.ω)
    let acc := match p.most with
      | some m => min acc (Float.log (m / extreme true ghi as 1 0 zhi 0 0))
      | none => acc
    match p.least with
      | some m => min acc (Float.log (extreme false glo as 1 0 zlo 0 1e300 / m))
      | none => acc

/-- An element of a ladder. -/
structure Slot where
  /-- Is a reactance `r` reached with an inductor of `r / ω`, rather than a capacitor of `1 / (ω r)`? -/
  isL : Bool
  stage : Part → Stage Part
  parts : Array Part
  /-- What always follows the element. -/
  rest : Circuit := []

/-- Alternating ladders with `n` elements, low-pass and high-pass, those with fewer inductors first. -/
def topologies (k : Kit) (n : Nat) : List (List Slot) :=
  let ls := (k.l0 :: k.ls).toArray
  let cs := (k.c0 :: k.cs).toArray
  let alt (a b : Slot) : List Slot := (List.range n).map fun i => if i % 2 == 0 then a else b
  let L : Slot := ⟨true, .seriesL, ls, k.winding.toList.map .series⟩
  let C : Slot := ⟨false, .shuntC, cs, []⟩
  let C' : Slot := ⟨false, .seriesC, cs, []⟩
  let L' : Slot := ⟨true, .shuntL, ls, []⟩
  -- the resistance of an inductor to ground is not a cascade
  if !k.useL then [] else if k.winding.isSome then [alt C L, alt L C]
  else [alt C L, alt L C, alt C' L', alt L' C']

def build (T : List Slot) (ix : List Nat) : Circuit :=
  (List.zipWith (fun s i => s.stage (s.parts.getD i ⟨1, 0, none⟩) :: s.rest) T ix).flatten

/-- Index of the part closest to `x` on a logarithmic scale. -/
def nearest (ps : Array Part) (x : Float) : Nat := Id.run do
  let mut best := 0
  let mut d := 1e300
  for h : i in [0:ps.size] do
    let e := (Float.log (flt ps[i].nominal / x)).abs
    if e < d then best := i; d := e
  return best

/-- Prototypes: all reactances equal, up to a factor, to a typical resistance at some frequency. -/
def starts (S : Spec) (T : List Slot) : List (List Nat) :=
  let z := (flt S.srcZ.lo + flt S.srcZ.hi) / 2
  let g := (flt S.loadG.lo + flt S.loadG.hi) / 2
  let r := if z > 0 && g > 0 then Float.sqrt (z / g) else if z > 0 then z else if g > 0 then 1 / g else 50
  let ends := S.bands.flatMap fun b => [flt b.omega.lo, flt b.omega.hi].filter (· > 0)
  let factors : List Float := [0.5, 0.7, 1, 1.4, 2]
  let ix (w a b : Float) := T.map fun s => nearest s.parts (if s.isL then a * r / w else b / (r * w))
  (ends.flatMap fun w => factors.flatMap fun a => factors.map fun b => ix w a b).eraseDups

/-- Neighbours of a design: one or two elements moved to an adjacent value, or one by two. -/
def moves (T : List Slot) (ix : List Nat) : List (List Nat) :=
  let n := ix.length
  let shift (i : Nat) (d : Int) (ix : List Nat) : Option (List Nat) := do
    let x := (ix.getD i 0 : Int) + d
    let s ← T[i]?
    if 0 ≤ x && x < s.parts.size then some (ix.set i x.toNat) else none
  let one := (List.range n).flatMap fun i => [1, -1, 2, -2].filterMap (shift i · ix)
  let two := (List.range n).flatMap fun i => (List.range i).flatMap fun j =>
    [(1, 1), (1, -1), (-1, 1), (-1, -1)].filterMap fun (d, e) => (shift i d ix).bind (shift j e)
  one ++ two

/-- Best-first search: always look at the neighbours of the best design not yet looked at. Local
optima do not stop it. Returns the designs with a positive score and the number of designs scored. -/
def explore (f : List Nat → Float) (T : List Slot) (budget : Nat) (seeds : List (List Nat)) :
    List (List Nat × Float) × Nat := Id.run do
  let better (a b : List Nat × Float) : Bool := a.2 ≥ b.2
  let mut seen : Std.HashSet (List Nat) := .ofList seeds
  let mut n := seeds.length
  let mut front := (seeds.map fun ix => (ix, f ix)).mergeSort better
  let mut good := front.filter (·.2 > 0)
  for _ in [0:budget] do
    if n ≥ budget then break
    let (ix, _) :: rest := front | break
    let mut new := []
    for jx in moves T ix do
      unless seen.contains jx do
        seen := seen.insert jx
        new := (jx, f jx) :: new
    n := n + new.length
    good := new.filter (·.2 > 0) ++ good
    front := (rest.merge (new.mergeSort better) better).take 1000
  return (good.mergeSort better, n)

/-- Promising designs of one topology, best first, and the number of designs scored. -/
def candidates (S : Spec) (T : List Slot) (budget : Nat) : List Circuit × Nat :=
  let ps := points S 16
  let (good, n) := explore (fun ix => score S ps (build T ix)) T budget (starts S T)
  (good.map fun p => build T p.1, n)

end Ladder

/-- E24 inductors from 100 nH to 9.1 mH and capacitors from 10 pF to 9.1 µF, at 5 %. -/
def Kit.reactive : Kit :=
  let ls := series e24 (-7) 5 (5/100)
  let cs := series e24 (-11) 6 (5/100)
  { Kit.standard with
    c0 := cs.headD ⟨1/10000000, 5/100, none⟩, cs := cs.tail
    l0 := ls.headD ⟨1/10000, 5/100, none⟩, ls := ls.tail, useL := true }

/-- Find an LC ladder of type `S` with at most `size` elements, trying short ones first. `budget`
bounds the designs scored per topology. -/
def synthesizeLadder (kit : Kit) (S : Spec) (size : Nat := 7) (budget : Nat := 4000) : Report :=
  go ((List.range size).flatMap fun n => Ladder.topologies kit (n + 1)) 0 0
where
  go : List (List Ladder.Slot) → Nat → Nat → Report
    | [], i, n => ⟨.unknown, i, n⟩
    | T :: Ts, i, n =>
      let (cs, m) := Ladder.candidates S T budget
      match cs.find? (checkTight · S) with
      | some c => ⟨.found c, i + 1, n + m⟩
      | none => go Ts (i + 1) (n + m)

/-- **Ladder synthesis is correct by construction.** -/
theorem synthesizeLadder_sound {kit : Kit} {S : Spec} {size budget : Nat} {c : Circuit}
    (h : (synthesizeLadder kit S size budget).outcome = .found c) : Meets c S := by
  suffices ∀ Ts i n, (synthesizeLadder.go S budget Ts i n).outcome = .found c → Meets c S from
    this _ _ _ h
  intro Ts
  induction Ts with
  | nil => intro i n h; simp [synthesizeLadder.go] at h
  | cons T Ts ih =>
    intro i n h
    simp only [synthesizeLadder.go] at h
    split at h
    · rename_i d hd
      simp only [Outcome.found.injEq] at h
      subst h
      exact checkTight_sound (List.find?_some (p := (checkTight · S)) hd)
    · exact ih _ _ h

end ElectroLean
