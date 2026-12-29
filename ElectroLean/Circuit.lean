import ElectroLean.Cx
/-!
# Circuits as typed cascades

The programs of the synthesis problem: a circuit is a cascade of stages between an input and an
output port. `Stage α` is generic in what a component value *is*:

* `Stage Part` — a design: nominal value and tolerance,
* `Stage Rat`  — a physical realization: what you actually soldered,
* `Stage Itv`  — an abstraction: every value a component might have,
* `Stage Dom`  — a sketch: holes ranging over a parts kit (see `Synth`).
-/
namespace ElectroLean

/-! ## Device contracts

Nonlinear devices are described the way datasheets do it: guaranteed minima and maxima, valid up to
a rating. A contract denotes a *relation* that contains the I–V curve of every conforming device;
nothing is assumed about the curve itself. Beyond its ratings a part promises nothing. -/

/-- A threshold device: silicon or Schottky diode, LED, or Zener (used in breakdown). -/
structure Diode where
  /-- Least forward voltage once more than `leak` flows. -/
  vmin : Rat
  /-- Greatest forward voltage up to `imax`. -/
  vmax : Rat
  leak : Rat
  imax : Rat
  /-- Greatest dissipation. -/
  pMax : Rat
  deriving DecidableEq, Repr

/-- Forward voltage `v`, forward current `i`. -/
def Diode.law (d : Diode) (v i : Rat) : Prop :=
  (0 ≤ v ∧ v ≤ d.vmax ∧ 0 ≤ i ∧ i ≤ d.leak) ∨
  (d.vmin ≤ v ∧ v ≤ d.vmax ∧ d.leak ≤ i ∧ i ≤ d.imax) ∨
  (0 ≤ v ∧ d.imax < i) ∨
  (v < 0 ∧ i < 0)

/-- An NPN transistor. -/
structure Bjt where
  vbeMin : Rat
  vbeMax : Rat
  betaMin : Rat
  betaMax : Rat
  /-- Below this collector–emitter voltage the transistor may be saturated. -/
  vceSat : Rat
  /-- Base current below which it may be off. -/
  leak : Rat
  /-- Greatest collector current when off. -/
  leakC : Rat
  /-- Rated emitter current. -/
  ieMax : Rat
  /-- Greatest collector–emitter voltage. -/
  vceMax : Rat
  /-- Greatest dissipation. -/
  pMax : Rat
  deriving DecidableEq, Repr

def Bjt.law (q : Bjt) (vbe ib vce ic : Rat) : Prop :=
  -- off
  (0 ≤ vbe ∧ vbe ≤ q.vbeMax ∧ 0 ≤ ib ∧ ib ≤ q.leak ∧ 0 ≤ ic ∧ ic ≤ q.leakC ∧ 0 ≤ vce) ∨
  -- active
  (q.vbeMin ≤ vbe ∧ vbe ≤ q.vbeMax ∧ q.leak ≤ ib ∧ q.betaMin * ib ≤ ic ∧ ic ≤ q.betaMax * ib ∧
    q.vceSat ≤ vce) ∨
  -- saturated
  (q.vbeMin ≤ vbe ∧ vbe ≤ q.vbeMax ∧ q.leak ≤ ib ∧ 0 ≤ ic ∧ ic ≤ q.betaMax * ib ∧
    0 ≤ vce ∧ vce ≤ q.vceSat) ∨
  -- beyond its rating
  ((q.ieMax < ib + ic ∨ q.vceMax < vce) ∧ 0 ≤ vbe ∧ 0 ≤ ib ∧ 0 ≤ ic ∧ 0 ≤ vce) ∨
  -- reversed junctions
  (vbe < 0 ∧ ib < 0 ∧ ib + ic < 0 ∧ (vce < 0 → ic ≤ 0)) ∨
  (0 ≤ vbe ∧ vce < 0 ∧ 0 ≤ ib ∧ ic ≤ 0)

/-- An N-channel enhancement MOSFET used as a switch. The gate draws no current. -/
structure Mosfet where
  /-- At or below this gate voltage at most `leak` flows. -/
  vth : Rat
  /-- From this gate voltage on, the channel resistance is at most `ron`. -/
  von : Rat
  ron : Rat
  leak : Rat
  idMax : Rat
  vgsMax : Rat
  vdsMax : Rat
  /-- Greatest dissipation. -/
  pMax : Rat
  deriving DecidableEq, Repr

def Mosfet.law (m : Mosfet) (vgs vds id : Rat) : Prop :=
  (vgs ≤ m.vth ∧ 0 ≤ id ∧ id ≤ m.leak ∧ 0 ≤ vds) ∨
  (m.vth ≤ vgs ∧ vgs ≤ m.von ∧ 0 ≤ id ∧ 0 ≤ vds) ∨
  (m.von ≤ vgs ∧ 0 ≤ id ∧ 0 ≤ vds ∧ vds ≤ m.ron * id) ∨
  ((m.idMax < id ∨ m.vgsMax < vgs ∨ m.vdsMax < vds) ∧ 0 ≤ id ∧ 0 ≤ vds) ∨
  (vds < 0 ∧ id ≤ 0)

inductive Stage (α : Type) where
  /-- Series resistor. -/
  | series (r : α)
  /-- Resistor to ground. -/
  | shunt (r : α)
  /-- Capacitor to ground. -/
  | shuntC (c : α)
  /-- Series capacitor (blocks DC). -/
  | seriesC (c : α)
  /-- Series inductor. -/
  | seriesL (l : α)
  /-- Inductor to ground. -/
  | shuntL (l : α)
  /-- Unity-gain op-amp follower. -/
  | buffer
  /-- Non-inverting amplifier, gain `1 + rf / rg`. -/
  | noninv (rf rg : α)
  /-- Inverting amplifier, gain `-rf / rin`. -/
  | inv (rin rf : α)
  /-- Series diode, conducting from input to output. -/
  | seriesD (d : Diode)
  /-- Threshold device to ground: LED, clamp diode, or Zener. -/
  | shuntD (d : Diode)
  /-- NPN emitter follower, collector at the supply. -/
  | follower (q : Bjt)
  /-- NPN with grounded emitter and collector resistor `rc` to the supply. -/
  | npnInv (q : Bjt) (rc : α)
  /-- N-MOSFET with grounded source and drain resistor `rd` to the supply. -/
  | nmosInv (m : Mosfet) (rd : α)
  deriving DecidableEq, Repr

abbrev Chain (α : Type) := List (Stage α)

namespace Stage
def map (f : α → β) : Stage α → Stage β
  | series r => series (f r)
  | shunt r => shunt (f r)
  | shuntC c => shuntC (f c)
  | seriesC c => seriesC (f c)
  | seriesL l => seriesL (f l)
  | shuntL l => shuntL (f l)
  | buffer => buffer
  | noninv a b => noninv (f a) (f b)
  | inv a b => inv (f a) (f b)
  | seriesD d => seriesD d
  | shuntD d => shuntD d
  | follower q => follower q
  | npnInv q r => npnInv q (f r)
  | nmosInv m r => nmosInv m (f r)

/-- Same topology, component values related by `P`. -/
def Rel (P : α → β → Prop) : Stage α → Stage β → Prop
  | series a, series b => P a b
  | shunt a, shunt b => P a b
  | shuntC a, shuntC b => P a b
  | seriesC a, seriesC b => P a b
  | seriesL a, seriesL b => P a b
  | shuntL a, shuntL b => P a b
  | buffer, buffer => True
  | noninv a b, noninv c d => P a c ∧ P b d
  | inv a b, inv c d => P a c ∧ P b d
  | seriesD d, seriesD e => d = e
  | shuntD d, shuntD e => d = e
  | follower q, follower p => q = p
  | npnInv q a, npnInv p b => q = p ∧ P a b
  | nmosInv m a, nmosInv n b => m = n ∧ P a b
  | _, _ => False

/-- Does the stage need a power supply? -/
def active : Stage α → Bool
  | buffer | noninv .. | inv .. | follower _ | npnInv .. | nmosInv .. => true
  | _ => false
end Stage

namespace Chain
def Rel (P : α → β → Prop) : Chain α → Chain β → Prop
  | [], [] => True
  | a :: as, b :: bs => a.Rel P b ∧ Chain.Rel P as bs
  | _, _ => False

theorem Rel.mono {P Q : α → β → Prop} (h : ∀ a b, P a b → Q a b) :
    ∀ {x : Chain α} {y : Chain β}, Rel P x y → Rel Q x y
  | [], [], _ => trivial
  | a :: as, b :: bs, ⟨h1, h2⟩ => by
    refine ⟨?_, Rel.mono h h2⟩
    cases a <;> cases b <;> simp_all [Stage.Rel]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem Rel.map {P : α → γ → Prop} (f : β → γ) :
    ∀ {x : Chain α} {y : Chain β}, Rel (fun a b => P a (f b)) x y → Rel P x (List.map (Stage.map f) y)
  | [], [], _ => trivial
  | a :: as, b :: bs, ⟨h1, h2⟩ => by
    refine ⟨?_, Rel.map f h2⟩
    cases a <;> cases b <;> simp_all [Stage.Rel, Stage.map]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- Replacing every value by one related to it. -/
theorem Rel.of_map {P : α → β → Prop} (f : β → α) (h : ∀ b, P (f b) b) :
    ∀ y : Chain β, Rel P (List.map (Stage.map f) y) y
  | [] => trivial
  | b :: bs => ⟨by cases b <;> simp [Stage.map, Stage.Rel, h], Rel.of_map f h bs⟩

theorem Rel.append_right {P : α → β → Prop} :
    ∀ {x : Chain α} {y z : Chain β}, Rel P x (y ++ z) →
      ∃ x1 x2, x = x1 ++ x2 ∧ Rel P x1 y ∧ Rel P x2 z
  | x, [], z, h => ⟨[], x, rfl, trivial, h⟩
  | a :: as, b :: bs, z, ⟨h1, h2⟩ => by
    obtain ⟨x1, x2, rfl, h3, h4⟩ := Rel.append_right h2
    exact ⟨a :: x1, x2, rfl, ⟨h1, h3⟩, h4⟩
  | [], _ :: _, _, h => h.elim
end Chain

/-- A component you can buy: nominal value (SI units), relative tolerance, and what it can take:
the power of a resistor (W), the voltage of a capacitor (V), the current of an inductor (A). `none`
if its rating is unknown. -/
structure Part where
  nominal : Rat
  tol : Rat
  max : Option Rat
  deriving DecidableEq, Repr

/-- Every value the physical part may have. -/
def Part.itv (p : Part) : Itv := ⟨p.nominal * (1 - p.tol), p.nominal * (1 + p.tol)⟩

/-- A circuit design. -/
abbrev Circuit := Chain Part

/-- `r` is one physical realization of design `c`: each value within tolerance. -/
def Circuit.Realizes (r : Chain Rat) (c : Circuit) : Prop :=
  Chain.Rel (fun x (p : Part) => x ∈ p.itv) r c

/-! ## Physics -/

/-- What the element laws mean in a particular analysis: how resistances and capacitances act,
which (non-inverting, inverting, output) voltages an op-amp allows, and the device contracts. -/
structure Model (K : Type) where
  res : Rat → K
  adm : Rat → K
  imp : Rat → K
  amp : K → K → K → Prop
  /-- Positive supply voltage seen by transistors. -/
  vcc : K
  diode : Diode → K → K → Prop
  npn : Bjt → K → K → K → K → Prop
  nmos : Mosfet → K → K → K → Prop

/-- DC with ideal op-amps that never clip. -/
def Model.dcLinear : Model Rat :=
  ⟨id, fun _ => 0, fun _ => 0, fun p n _ => p = n, 0, Diode.law, Bjt.law, Mosfet.law⟩

/-- DC with ideal op-amps that clip at their supply rails. -/
def Model.dc (rails : Itv) : Model Rat where
  res := id
  adm := fun _ => 0
  imp := fun _ => 0
  vcc := rails.hi
  diode := Diode.law
  npn := Bjt.law
  nmos := Mosfet.law
  amp := fun p n o => (rails.lo ≤ o ∧ o ≤ rails.hi ∧ p = n)
    ∨ (o = rails.hi ∧ n ≤ p) ∨ (o = rails.lo ∧ p ≤ n)

/-- Small-signal AC at angular frequency `ω`: phasors over `ℚ(i)`. Nonlinear devices have no
behaviour in this analysis, so circuits containing them never satisfy an AC specification. -/
def Model.ac (ω : Rat) : Model Cx :=
  ⟨Cx.ofRat, fun c => ⟨0, ω * c⟩, fun l => ⟨0, ω * l⟩, fun p n _ => p = n, 0,
    fun _ _ _ => False, fun _ _ _ _ _ => False, fun _ _ _ _ => False⟩

/-- The behaviour of one stage: a relation between port voltages and currents.
`I1` flows in at the input, `I2` flows out at the output. -/
def Stage.den [Lean.Grind.CommRing K] (M : Model K) : Stage Rat → K → K → K → K → Prop
  | .series r, V1, I1, V2, I2 => V1 - V2 = M.res r * I1 ∧ I2 = I1
  | .shunt r, V1, I1, V2, I2 => V2 = V1 ∧ V1 = M.res r * (I1 - I2)
  | .shuntC c, V1, I1, V2, I2 => V2 = V1 ∧ I1 - I2 = M.adm c * V1
  | .seriesC c, V1, I1, V2, I2 => I1 = M.adm c * (V1 - V2) ∧ I2 = I1
  | .seriesL l, V1, I1, V2, I2 => V1 - V2 = M.imp l * I1 ∧ I2 = I1
  | .shuntL l, V1, I1, V2, I2 => V2 = V1 ∧ V1 = M.imp l * (I1 - I2)
  | .buffer, V1, I1, V2, _ => I1 = 0 ∧ M.amp V1 V2 V2
  | .noninv rf rg, V1, I1, V2, _ =>
      I1 = 0 ∧ ∃ Vx i, M.amp V1 Vx V2 ∧ V2 - Vx = M.res rf * i ∧ Vx = M.res rg * i
  | .inv rin rf, V1, I1, V2, _ =>
      ∃ Vx, V1 - Vx = M.res rin * I1 ∧ M.amp 0 Vx V2 ∧ Vx - V2 = M.res rf * I1
  | .seriesD d, V1, I1, V2, I2 => M.diode d (V1 - V2) I1 ∧ I2 = I1
  | .shuntD d, V1, I1, V2, I2 => V2 = V1 ∧ M.diode d V1 (I1 - I2)
  | .follower q, V1, I1, V2, I2 => ∃ ic, M.npn q (V1 - V2) I1 (M.vcc - V2) ic ∧ I2 = I1 + ic
  | .npnInv q rc, V1, I1, V2, I2 =>
      ∃ ic, M.npn q V1 I1 V2 ic ∧ M.vcc - V2 = M.res rc * (ic + I2)
  | .nmosInv m rd, V1, I1, V2, I2 =>
      I1 = 0 ∧ ∃ id, M.nmos m V1 V2 id ∧ M.vcc - V2 = M.res rd * (id + I2)

/-- Cascade = relational composition. -/
def Chain.den [Lean.Grind.CommRing K] (M : Model K) : Chain Rat → K → K → K → K → Prop
  | [], V1, I1, V2, I2 => V2 = V1 ∧ I2 = I1
  | s :: c, V1, I1, V2, I2 => ∃ Vm Im, s.den M V1 I1 Vm Im ∧ Chain.den M c Vm Im V2 I2

theorem Chain.den_append [Lean.Grind.CommRing K] (M : Model K) :
    ∀ (a b : Chain Rat) (V1 I1 V2 I2 : K), Chain.den M (a ++ b) V1 I1 V2 I2 ↔
      ∃ Vm Im, Chain.den M a V1 I1 Vm Im ∧ Chain.den M b Vm Im V2 I2
  | [], b, V1, I1, V2, I2 => by
    constructor
    · intro h; exact ⟨V1, I1, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, h⟩; exact h
  | s :: a, b, V1, I1, V2, I2 => by
    constructor
    · rintro ⟨V, I, h1, h2⟩
      obtain ⟨Vm, Im, h3, h4⟩ := (den_append M a b V I V2 I2).1 h2
      exact ⟨Vm, Im, ⟨V, I, h1, h3⟩, h4⟩
    · rintro ⟨Vm, Im, ⟨V, I, h1, h3⟩, h4⟩
      exact ⟨V, I, h1, (den_append M a b V I V2 I2).2 ⟨Vm, Im, h3, h4⟩⟩

end ElectroLean
