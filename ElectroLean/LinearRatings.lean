import ElectroLean.Uses
import ElectroLean.Synth
import ElectroLean.Export
/-!
# Part ratings for linear circuits

`Meets` is about ports. `Rated` is about the parts in between: no resistor is put through more
power, no capacitor through more voltage and no inductor through more current than a given fraction
of its rating, at DC and for sinusoidal sources, resonance and tolerances included.

`checkRated` walks along the cascade. At each element it knows a relation `G E = P V + Q I` between
the source and the port (from the stages before), and the impedance or admittance of what follows. In
the resulting formula, say `I = E / (Q + P (z + Z'))` for an element in series, the components of a
short ladder occur once, so intervals lose little. DC is the case `ω = 0`.

What a rating does not cover here: this is steady state, one sinusoid at a time (switching on an
undamped LC can reach twice the source voltage). Capacitor limits are symmetric, so electrolytics are
not covered, and neither is heating by ripple current or by the resistance of a winding.
-/
namespace ElectroLean

/-! ## Meaning -/

/-- Average power, given the amplitudes (peak phasors) of voltage and current: `Re (V I*) / 2`. For
a resistor, `R |I|² / 2`. -/
def Cx.avgPower (v i : Cx) : Rat := (v.re * i.re + v.im * i.im) / 2

/-- `Use.Within` for sinusoidal operation: average power of resistors, amplitude of capacitor voltages
and inductor currents. `|V| ≤ x` is written `|V|² ≤ x²`. A part of unknown rating never passes. -/
def Use.WithinAc (k : Rat) : Use Cx → Prop
  | .res p v i => ∃ w, p.max = some w ∧ v.avgPower i ≤ k * w
  | .cap p v _ => ∃ w, p.max = some w ∧ 0 ≤ k * w ∧ v.normSq ≤ (k * w) * (k * w)
  | .ind p _ i => ∃ w, p.max = some w ∧ 0 ≤ k * w ∧ i.normSq ≤ (k * w) * (k * w)
  | .diode .. | .npn .. | .nmos .. => False

/-- A sinusoidal source: any frequency in `freq`, any amplitude (peak, not RMS) up to `amplitude`. -/
structure Drive where
  freq : Range .frequency
  amplitude : Voltage
  deriving DecidableEq, Repr

def Drive.omega (d : Drive) : Itv := Band.omega ⟨d.freq, ⟨⟨0⟩, ⟨0⟩⟩⟩

/-- Greatest magnitude. -/
def Itv.mag (I : Itv) : Rat := rmax (-I.lo) I.hi

/-- The span from the lowest to the highest band frequency, the gaps between bands included: that is
where resonances hide. -/
def Spec.span (S : Spec) : Option (Range .frequency) :=
  S.bands.foldl (init := none) fun
    | none, b => some b.freq
    | some r, b => some ⟨⟨Itv.rmin r.lo.si b.freq.lo.si⟩, ⟨Itv.rmax r.hi.si b.freq.hi.si⟩⟩

/-- A specification that also protects the parts. -/
structure RatedSpec extends Spec where
  /-- Greatest fraction of each rating that may be used: less than 1 for derating. -/
  maxStress : Rat := 1
  /-- What the source may do. By default, any frequency from the lowest to the highest of the bands
  (between them too), with an amplitude up to the greatest source voltage. Without bands, only DC. -/
  drive : Option (List Drive) := none
  deriving DecidableEq, Repr

def RatedSpec.drives (S : RatedSpec) : List Drive :=
  match S.drive, S.span with
  | some ds, _ => ds
  | none, some f => [⟨f, ⟨S.srcV.mag⟩⟩]
  | none, none => []

/-- Some element of design `c` goes through `u` when its realization `r`, with load `l` attached, is
driven by `(E, Z)`. The load is not part of the design, so it needs no rating. -/
def DrivenUse [Lean.Grind.CommRing K] (M : Model K) (r : Chain Rat) (l : Option Rat) (c : Circuit)
    (E Z V1 I1 V2 : K) (u : Use K) : Prop :=
  V1 = E - Z * I1 ∧ Netlist.HasUse M ((r.close l).compile 1) (Chain.compile c 1) 1
    ((r.close l).outNode 1) V1 I1 V2 0 u

/-- No part of `c` uses more than `maxStress` of its rating, with the load attached. -/
structure Rated (c : Circuit) (S : RatedSpec) : Prop where
  stress : 0 < S.maxStress ∧ S.maxStress ≤ 1
  /-- A sine wave heats a resistor half as much as its peak value would. At 0 Hz that is wrong, so
  there the source range has to cover the amplitude: `dc` counts it in full. -/
  drives : ∀ d ∈ S.drives, 0 ≤ d.omega.lo ∧ d.omega.lo ≤ d.omega.hi ∧ 0 ≤ d.amplitude.si ∧
    (0 < d.omega.lo ∨ d.amplitude.si ≤ S.srcV.mag)
  dc : ∀ r, c.Realizes r → ∀ l, S.LoadIs l → ∀ E ∈ S.srcV, ∀ Z ∈ S.srcZ, ∀ V1 I1 V2 u,
    DrivenUse (.dc S.rails) r l c E Z V1 I1 V2 u → u.Within S.maxStress
  ac : ∀ r, c.Realizes r → ∀ l, S.LoadIs l → ∀ Z ∈ S.srcZ, ∀ d ∈ S.drives, ∀ ω ∈ d.omega,
    ∀ Vs : Cx, Vs.normSq ≤ d.amplitude.si * d.amplitude.si → ∀ V1 I1 V2 u,
    DrivenUse (.ac ω) r l c Vs (.ofRat Z) V1 I1 V2 u → u.WithinAc S.maxStress

/-- `c` has type `S` and respects the ratings of its parts. -/
structure RatedMeets (c : Circuit) (S : RatedSpec) : Prop where
  meets : Meets c S.toSpec
  rated : Rated c S

/-- Circuits of type `S` whose parts can take it. -/
def RatedImpl (S : RatedSpec) := { c : Circuit // RatedMeets c S }

/-! ## Boxes: product and inverse -/

namespace Itv
/-- Least magnitude. -/
def mig (I : Itv) : Rat := if 0 ≤ I.lo then I.lo else if I.hi ≤ 0 then -I.hi else 0

/-- Greatest `x / (x² + m²)` for `0 ≤ a ≤ x ≤ b`. -/
def peakHi (a b m : Rat) : Rat :=
  if m ≤ a then a / (a * a + m * m) else if b ≤ m then b / (b * b + m * m) else 1 / (2 * m)
/-- Least `x / (x² + m²)` for `0 ≤ a ≤ x ≤ b`. -/
def peakLo (a b m : Rat) : Rat := rmin (a / (a * a + m * m)) (b / (b * b + m * m))

/-- Encloses `x / (x² + y²)`: the real part of `1 / (x + j y)`, without dependency loss. -/
def overSq (X Y : Itv) : Itv :=
  if 0 ≤ X.lo then ⟨peakLo X.lo X.hi Y.mag, peakHi X.lo X.hi Y.mig⟩
  else if X.hi ≤ 0 then ⟨-peakHi (-X.hi) (-X.lo) Y.mig, -peakLo (-X.hi) (-X.lo) Y.mag⟩
  else ⟨-peakHi 0 (-X.lo) Y.mig, peakHi 0 X.hi Y.mig⟩

theorem mig_sq {I : Itv} {y : Rat} (h : y ∈ I) : 0 ≤ I.mig ∧ I.mig * I.mig ≤ y * y := by
  simp only [mem_def] at h
  unfold mig
  split
  · exact ⟨by grind, mul_self_mono (by grind) h.1⟩
  · split
    · have := mul_self_mono (a := -I.hi) (b := -y) (by grind) (by grind); grind
    · have := mul_self_nonneg y; grind

theorem mag_sq {I : Itv} {y : Rat} (h : y ∈ I) : 0 ≤ I.mag ∧ y * y ≤ I.mag * I.mag := by
  simp only [mem_def] at h
  have h1 : y ≤ I.mag := by simp only [mag, rmax]; grind
  have h2 : -y ≤ I.mag := by simp only [mag, rmax]; grind
  refine ⟨by grind, ?_⟩
  rcases Rat.le_total (a := 0) (b := y) with h | h
  · exact mul_self_mono h h1
  · have := mul_self_mono (a := -y) (by grind) h2; grind

theorem le_div {a b c : Rat} (hc : 0 < c) (h : a * c ≤ b) : a ≤ b / c := by
  have := div_le_div (a := a) (b := b) (c := 1) (d := c) (by grind) hc (by grind)
  grind

theorem le_peakHi {a b m x y : Rat} (ha : 0 ≤ a) (h1 : a ≤ x) (h2 : x ≤ b) (hm : 0 ≤ m)
    (hy : m * m ≤ y * y) (h0 : 0 < m ∨ 0 < a) : x / (x * x + y * y) ≤ peakHi a b m := by
  have hxy : 0 < x * x + m * m := by
    have := mul_self_nonneg x
    have := mul_self_nonneg m
    rcases h0 with h | h
    · have := Rat.mul_pos h h; grind
    · have := Rat.mul_pos (a := x) (b := x) (by grind) (by grind); grind
  have hx : 0 ≤ x := by grind
  refine Rat.le_trans (b := x / (x * x + m * m)) (div_le_div (by grind) hxy ?_) ?_
  · have := Rat.mul_le_mul_of_nonneg_left hy hx; grind
  unfold peakHi
  split
  · rename_i h
    have ha' : 0 < a := by grind
    refine div_le_div hxy (by have := Rat.mul_pos ha' ha'; have := mul_self_nonneg m; grind) ?_
    have h3 := mul_self_mono hm h
    have h4 := Rat.mul_le_mul_of_nonneg_left h1 ha
    have := Rat.mul_nonneg (a := x - a) (b := a * x - m * m) (by grind) (by grind)
    grind
  · split
    · rename_i h
      have hb : 0 ≤ b := by grind
      refine div_le_div hxy ?_ ?_
      · have := mul_self_nonneg b
        have := mul_self_nonneg x
        have := mul_self_mono hx h2
        grind
      · have h3 := mul_self_mono hb h
        have h4 := Rat.mul_le_mul_of_nonneg_left h2 hb
        have := Rat.mul_nonneg (a := b - x) (b := m * m - b * x) (by grind) (by grind)
        grind
    · refine div_le_div hxy (by grind) ?_
      have := mul_self_nonneg (x - m)
      grind

theorem peakLo_le {a b m x y : Rat} (ha : 0 ≤ a) (h1 : a ≤ x) (h2 : x ≤ b)
    (hy : y * y ≤ m * m) (h0 : 0 < x * x + y * y) : peakLo a b m ≤ x / (x * x + y * y) := by
  have hx : 0 ≤ x := by grind
  have hxm : 0 < x * x + m * m := by grind
  refine Rat.le_trans (b := x / (x * x + m * m)) ?_ (div_le_div hxm h0 ?_)
  rotate_left
  · have := Rat.mul_le_mul_of_nonneg_left hy hx; grind
  have hm2 := mul_self_nonneg m
  have hmin : ∀ p q r : Rat, p ≤ r ∨ q ≤ r → rmin p q ≤ r := by intro p q r; simp only [rmin]; grind
  apply hmin
  rcases Rat.le_total (a := a * x) (b := m * m) with h | h
  · left
    by_cases h3 : a * a + m * m = 0
    · rw [h3]; have := div_nonneg hx hxm; grind
    · refine div_le_div (by have := mul_self_nonneg a; grind) hxm ?_
      have := Rat.mul_nonneg (a := x - a) (b := m * m - a * x) (by grind) (by grind)
      grind
  · right
    have hb : 0 ≤ b := by grind
    have h4 := mul_self_mono hx h2
    refine div_le_div (by grind) hxm ?_
    have h5 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h1 h2) hx
    have := Rat.mul_nonneg (a := b - x) (b := b * x - m * m) (by grind) (by grind)
    grind

theorem mem_overSq {X Y : Itv} {x y : Rat} (hx : x ∈ X) (hy : y ∈ Y)
    (h0 : 0 < X.mig ∨ 0 < Y.mig) : x / (x * x + y * y) ∈ overSq X Y := by
  obtain ⟨m0, m1⟩ := mig_sq hy
  obtain ⟨M0, M1⟩ := mag_sq hy
  have hpos : 0 < x * x + y * y := by
    have := mul_self_nonneg x
    have := mul_self_nonneg y
    obtain ⟨n0, n1⟩ := mig_sq hx
    rcases h0 with h | h
    · have := Rat.mul_pos h h; grind
    · have := Rat.mul_pos h h; grind
  have hn : -x / (-x * -x + y * y) = -(x / (x * x + y * y)) := by
    have e : -x * -x + y * y = x * x + y * y := by grind
    rw [e]; grind
  simp only [mem_def] at hx
  unfold overSq
  unfold mig at h0
  split
  · rename_i h
    exact ⟨peakLo_le h hx.1 hx.2 M1 hpos, le_peakHi h hx.1 hx.2 m0 m1 (by unfold mig; grind)⟩
  · split
    · have h1 := peakLo_le (a := -X.hi) (b := -X.lo) (x := -x) (by grind) (by grind) (by grind) M1 (by grind)
      have h2 := le_peakHi (a := -X.hi) (b := -X.lo) (x := -x) (by grind) (by grind) (by grind) m0 m1
        (by unfold mig; grind)
      rw [hn] at h1 h2
      simp only [mem_def]
      constructor <;> grind
    · have hm : 0 < Y.mig := by unfold mig; grind
      simp only [mem_def]
      have hu : ∀ {b z : Rat}, 0 ≤ b → z ≤ b → 0 < z * z + y * y →
          z / (z * z + y * y) ≤ peakHi 0 b Y.mig := by
        intro b z hb hz hz0
        rcases Rat.le_total (a := 0) (b := z) with h | h
        · exact le_peakHi (by grind) h hz m0 m1 (.inl hm)
        · have h3 := le_peakHi (a := 0) (b := b) (x := 0) (y := y) (by grind) (by grind) hb m0 m1 (.inl hm)
          have h4 := div_nonneg (a := -z) (by grind) hz0
          have h5 : -z / (z * z + y * y) = -(z / (z * z + y * y)) := by grind
          have h6 : (0 : Rat) / (0 * 0 + y * y) = 0 := by grind
          grind
      refine ⟨?_, hu (by grind) hx.2 hpos⟩
      have := hu (b := -X.lo) (z := -x) (by grind) (by grind) (by grind)
      rw [hn] at this
      grind
end Itv

namespace Box
def one : Box := .ofReal (.pt 1)
def zero : Box := .ofReal (.pt 0)
theorem mem_one : (1 : Cx) ∈ one := mem_ofReal (Itv.mem_pt 1)
theorem mem_zero : (0 : Cx) ∈ zero := mem_ofReal (Itv.mem_pt 0)

def mul (A B : Box) : Box :=
  ⟨(A.re.mul B.re).add (A.im.mul B.im).neg, (A.re.mul B.im).add (A.im.mul B.re)⟩
theorem mem_mul {A B : Box} {a b : Cx} (ha : a ∈ A) (hb : b ∈ B) : a * b ∈ A.mul B := by
  refine ⟨?_, Itv.mem_add (Itv.mem_mul ha.1 hb.2) (Itv.mem_mul ha.2 hb.1)⟩
  have := Itv.mem_add (Itv.mem_mul ha.1 hb.1) (Itv.mem_neg (Itv.mem_mul ha.2 hb.2))
  rw [← Rat.sub_eq_add_neg] at this
  exact this

/-- Encloses inverses, unless the box may contain 0. -/
def inv? (A : Box) : Option Box :=
  if 0 < A.re.mig ∨ 0 < A.im.mig then some ⟨A.re.overSq A.im, (A.im.overSq A.re).neg⟩ else none

theorem mem_inv {A B : Box} (h : A.inv? = some B) {a : Cx} (ha : a ∈ A) :
    ∃ b ∈ B, b * a = 1 := by
  unfold inv? at h
  split at h
  · rename_i h0
    simp only [Option.some.injEq] at h
    subst h
    have h1 := Itv.mem_overSq ha.1 ha.2 h0
    have h2 := Itv.mem_overSq ha.2 ha.1 h0.symm
    refine ⟨⟨_, _⟩, ⟨h1, Itv.mem_neg h2⟩, ?_⟩
    have hpos : a.re * a.re + a.im * a.im ≠ 0 := by
      have := (Itv.mig_sq ha.1).2
      have := (Itv.mig_sq ha.2).2
      have := Itv.mul_self_nonneg a.re
      have := Itv.mul_self_nonneg a.im
      rcases h0 with h | h
      · have := Rat.mul_pos h h; grind
      · have := Rat.mul_pos h h; grind
    ext <;> simp <;> grind
  · simp at h
end Box

/-! ## Two-terminal elements

An element in series and an element to ground are treated alike: exchange voltage and current. -/

inductive Kind where
  | res | cap | ind

/-- Stages with one element: in series (`true`) or to ground, and of which kind. -/
def Stage.two : Stage α → Option (Bool × Kind × α)
  | .series r => some (true, .res, r)
  | .shunt r => some (false, .res, r)
  | .seriesC c => some (true, .cap, c)
  | .shuntC c => some (false, .cap, c)
  | .seriesL l => some (true, .ind, l)
  | .shuntL l => some (false, .ind, l)
  | _ => none

/-- Voltage `V` and current `I` of an element of value `x` at angular frequency `ω`. -/
def Kind.Law (ω x : Rat) (V I : Cx) : Kind → Prop
  | .res => V = .ofRat x * I
  | .cap => I = jw ω x * V
  | .ind => V = jw ω x * I

def Kind.use (p : Part) (V I : Cx) : Kind → Use Cx
  | .res => .res p V I
  | .cap => .cap p V I
  | .ind => .ind p V I

/-- Enclosures of `z` and `y` in `d = z w` and `w = y d`, where they exist. -/
structure Arm where
  z : Option Box
  y : Option Box

def Arm.flip (a : Arm) : Arm := ⟨a.y, a.z⟩
def Arm.Holds (a : Arm) (d w : Cx) : Prop :=
  (∀ B, a.z = some B → ∃ z ∈ B, d = z * w) ∧ (∀ B, a.y = some B → ∃ y ∈ B, w = y * d)

theorem Arm.Holds.flip {a : Arm} {d w : Cx} (h : a.Holds d w) : a.flip.Holds w d := ⟨h.2, h.1⟩

/-- Impedance and admittance. At DC a capacitor has only the latter and an inductor the former. -/
def Kind.arm (W X : Itv) : Kind → Arm
  | .res => ⟨some (.ofReal X), some (.ofReal ((Itv.pt 1).quot X))⟩
  | .cap => ⟨if 0 < W.lo then some ⟨.pt 0, W.negInv X⟩ else none, some ⟨.pt 0, W.mul X⟩⟩
  | .ind => ⟨some ⟨.pt 0, W.mul X⟩, if 0 < W.lo then some ⟨.pt 0, W.negInv X⟩ else none⟩

theorem jwInv_holds {W X : Itv} {ω x : Rat} (hω : ω ∈ W) (hx : x ∈ X) (hX : 0 < X.lo) {a b : Cx}
    (h : a = jw ω x * b) : ∀ B, (if 0 < W.lo then some (⟨.pt 0, W.negInv X⟩ : Box) else none) = some B →
      ∃ y ∈ B, b = y * a := by
  intro B hB
  split at hB
  · rename_i hW
    simp only [Option.some.injEq] at hB
    subst hB
    refine ⟨jwInv ω x, ⟨Itv.mem_pt 0, Itv.mem_negInv hW hX hω hx⟩, ?_⟩
    simp only [Itv.mem_def] at hω hx
    have := jwInv_mul (ω := ω) (c := x) (by have := Rat.mul_pos (a := ω) (b := x); grind)
    grind
  · simp at hB

theorem Kind.arm_sound {W X : Itv} {ω x : Rat} (hω : ω ∈ W) (hx : x ∈ X) (hX : 0 < X.lo) {V I : Cx} :
    ∀ {k : Kind}, k.Law ω x V I → (k.arm W X).Holds V I
  | .res, h => by
    have hx0 : x ≠ 0 := by simp only [Itv.mem_def] at hx; grind
    refine ⟨fun B hB => ?_, fun B hB => ?_⟩ <;>
      simp only [Kind.arm, Option.some.injEq] at hB <;> subst hB
    · exact ⟨_, Box.mem_ofReal hx, h⟩
    · refine ⟨_, Box.mem_ofReal (Itv.mem_inv hX hx), ?_⟩
      have := Cx.ofRat_inv hx0
      simp only [Kind.Law] at h
      grind
  | .cap, h => by
    refine ⟨jwInv_holds hω hx hX h, fun B hB => ?_⟩
    simp only [Kind.arm, Option.some.injEq] at hB; subst hB
    exact ⟨jw ω x, ⟨Itv.mem_pt 0, Itv.mem_mul hω hx⟩, h⟩
  | .ind, h => by
    refine ⟨fun B hB => ?_, jwInv_holds hω hx hX h⟩
    simp only [Kind.arm, Option.some.injEq] at hB; subst hB
    exact ⟨jw ω x, ⟨Itv.mem_pt 0, Itv.mem_mul hω hx⟩, h⟩

/-! ## What follows an element -/

/-- What is known of a port looking towards the output: impedance `V = z I`, admittance `I = y V`,
or nothing. -/
inductive Rest where
  | z (B : Box)
  | y (B : Box)
  | any

def Rest.Holds (V I : Cx) : Rest → Prop
  | .z B => ∃ z ∈ B, V = z * I
  | .y B => ∃ y ∈ B, I = y * V
  | .any => True

/-- Exchange voltage and current. -/
def Rest.flip : Rest → Rest
  | .z B => .y B
  | .y B => .z B
  | .any => .any

theorem Rest.Holds.flip {V I : Cx} : ∀ {R : Rest}, R.Holds V I → R.flip.Holds I V
  | .z _, h | .y _, h => h
  | .any, _ => trivial

def Rest.z? : Rest → Option Box
  | .z B => some B
  | .y B => B.inv?
  | .any => none

theorem Rest.z?_sound {V I : Cx} : ∀ {R : Rest} {B : Box}, R.z? = some B → R.Holds V I →
    ∃ z ∈ B, V = z * I
  | .z _, B, h, h' => by simp only [Rest.z?, Option.some.injEq] at h; subst h; exact h'
  | .y _, _, h, ⟨_, h', e⟩ => by
    obtain ⟨b, hb, e'⟩ := Box.mem_inv h h'
    exact ⟨b, hb, by grind⟩
  | .any, _, h, _ => by simp [Rest.z?] at h

/-- `n / (1 + d)` as an admittance, where that makes sense. -/
def Rest.over (n d : Box) : Rest :=
  match (Box.one.add d).inv? with
  | some D => .y (D.mul n)
  | none => .any

theorem Rest.over_sound {N D : Box} {n d V I x : Cx} (hn : n ∈ N) (hd : d ∈ D) (h1 : V = (1 + d) * x)
    (h2 : I = n * x) : (Rest.over N D).Holds V I := by
  unfold Rest.over
  split
  · rename_i h
    obtain ⟨b, hb, e⟩ := Box.mem_inv h (Box.mem_add Box.mem_one hd)
    refine ⟨b * n, Box.mem_mul hb hn, ?_⟩
    grind
  · trivial

/-- Put an element in series. -/
def Rest.step (a : Arm) (R : Rest) : Rest :=
  match R.z? with
  | some B => match a.z, a.y with
    | some E, _ => .z (E.add B)
    | none, some Y => .over Y (B.mul Y)
    | none, none => .any
  | none => match a.z, R with
    | some E, .y B => .over B (E.mul B)
    | _, _ => .any

theorem Rest.step_sound {a : Arm} {R : Rest} {V1 V2 I : Cx} (ha : a.Holds (V1 - V2) I)
    (hR : R.Holds V2 I) : (R.step a).Holds V1 I := by
  unfold Rest.step
  cases hB : R.z? with
  | some B =>
    obtain ⟨z, hz, e⟩ := Rest.z?_sound hB hR
    cases hE : a.z with
    | some E =>
      obtain ⟨z', hz', e'⟩ := ha.1 _ hE
      exact ⟨_, Box.mem_add hz' hz, by grind⟩
    | none => cases hY : a.y with
      | some Y =>
        obtain ⟨y, hy, e'⟩ := ha.2 _ hY
        exact Rest.over_sound (x := V1 - V2) hy (Box.mem_mul hz hy) (by grind) e'
      | none => trivial
  | none => cases hE : a.z with
    | none => trivial
    | some E => cases R with
      | y B =>
        obtain ⟨y, hy, e⟩ := hR
        obtain ⟨z, hz, e'⟩ := ha.1 _ hE
        exact Rest.over_sound (x := V2) hy (Box.mem_mul hz hy) (by grind) e
      | _ => trivial

/-- Put a stage in front. -/
def Stage.rest (W : Itv) (R : Rest) (s : Stage Part) : Rest :=
  match s.two, s with
  | some (true, k, p), _ => R.step (k.arm W p.itv)
  | some (false, k, p), _ => (R.flip.step (k.arm W p.itv).flip).flip
  | none, .inv rin _ => .z (.ofReal rin.itv)
  | none, .buffer | none, .noninv .. => .y .zero
  | none, _ => .any

/-- What the input of a circuit looks like when `R` (the load) follows it. -/
def Circuit.rest (W : Itv) (R : Rest) : Circuit → Rest
  | [] => R
  | s :: c => s.rest W (Circuit.rest W R c)

/-- `x` is a possible value of the valid part `p`. -/
def Part.Fits (x : Rat) (p : Part) : Prop := x ∈ p.itv ∧ 0 < p.itv.lo

theorem Stage.two_fits {s : Stage Rat} {p : Stage Part} (h : s.Rel Part.Fits p) {b : Bool} {k : Kind} {q : Part}
    (h2 : p.two = some (b, k, q)) :
    ∃ x, s.two = some (b, k, x) ∧ x ∈ q.itv ∧ 0 < q.itv.lo := by
  cases s <;> cases p <;> simp only [Stage.Rel, Stage.two, Option.some.injEq, Prod.mk.injEq,
    reduceCtorEq] at h h2 ⊢ <;> obtain ⟨rfl, rfl, rfl⟩ := h2 <;> exact ⟨_, ⟨rfl, rfl, rfl⟩, h⟩

theorem Stage.two_den {s : Stage Rat} {b : Bool} {k : Kind} {x ω : Rat} (h2 : s.two = some (b, k, x))
    {V1 I1 V2 I2 : Cx} (h : s.den (.ac ω) V1 I1 V2 I2) :
    if b then I2 = I1 ∧ k.Law ω x (V1 - V2) I1 else V2 = V1 ∧ k.Law ω x V1 (I1 - I2) := by
  cases s <;> simp only [Stage.two, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h2 <;>
    obtain ⟨rfl, rfl, rfl⟩ := h2 <;>
    simp only [Stage.den, Model.ac, ← jw.eq_1, Kind.Law, if_true, Bool.false_eq_true, if_false] at h ⊢ <;>
    grind

theorem Stage.two_use {s : Stage Rat} {p : Stage Part} {b : Bool} {k : Kind} {q : Part}
    (h2 : p.two = some (b, k, q)) {M : Model Cx} {V1 I1 V2 I2 : Cx} {u : Use Cx}
    (h : s.HasUse M p V1 I1 V2 I2 u) :
    u = if b then k.use q (V1 - V2) I1 else k.use q V1 (I1 - I2) := by
  cases s <;> cases p <;> simp only [Stage.HasUse, Stage.two, Option.some.injEq, Prod.mk.injEq,
    reduceCtorEq] at h h2 <;> obtain ⟨rfl, rfl, rfl⟩ := h2 <;> simp [Kind.use, h.2]

theorem Stage.rest_sound {W : Itv} {ω : Rat} (hω : ω ∈ W) {s : Stage Rat} {p : Stage Part}
    (h : s.Rel Part.Fits p) {R : Rest} {V1 I1 V2 I2 : Cx} (hs : s.den (.ac ω) V1 I1 V2 I2)
    (hR : R.Holds V2 I2) : (p.rest W R).Holds V1 I1 := by
  unfold Stage.rest
  split
  · rename_i h2
    obtain ⟨x, h3, hx, hX⟩ := Stage.two_fits h h2
    have := Stage.two_den h3 hs
    simp only [if_true] at this
    obtain ⟨rfl, hl⟩ := this
    exact Rest.step_sound (Kind.arm_sound hω hx hX hl) hR
  · rename_i h2
    obtain ⟨x, h3, hx, hX⟩ := Stage.two_fits h h2
    have := Stage.two_den h3 hs
    simp only [Bool.false_eq_true, if_false] at this
    obtain ⟨rfl, hl⟩ := this
    exact (Rest.step_sound (Kind.arm_sound hω hx hX hl).flip hR.flip).flip
  · cases s <;> simp only [Stage.Rel] at h
    obtain ⟨Vx, h1, h2, h3⟩ := hs
    simp only [Model.ac] at h1 h2
    exact ⟨_, Box.mem_ofReal h.1.1, by grind⟩
  · cases s <;> simp only [Stage.Rel] at h
    exact ⟨0, Box.mem_zero, by have := hs.1; grind⟩
  · cases s <;> simp only [Stage.Rel] at h
    exact ⟨0, Box.mem_zero, by have := hs.1; grind⟩
  · trivial

theorem Circuit.rest_sound {W : Itv} {ω : Rat} (hω : ω ∈ W) {R : Rest} {t : Chain Rat} {V2 : Cx}
    (ht : ∀ V I, Chain.den (.ac ω) t V I V2 0 → R.Holds V I) : ∀ {r : Chain Rat} {c : Circuit},
    Chain.Rel Part.Fits r c → ∀ {V1 I1 : Cx}, Chain.den (.ac ω) (r ++ t) V1 I1 V2 0 →
      (Circuit.rest W R c).Holds V1 I1
  | [], [], _, _, _, h => ht _ _ h
  | _ :: _, _ :: _, ⟨h1, h2⟩, _, _, ⟨_, _, h3, h4⟩ => Stage.rest_sound hω h1 h3 (rest_sound hω ht h2 h4)
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim

/-! ## What comes before an element -/

/-- The source seen from a port: `g E = v V + i I`. -/
structure Feed where
  g : Box
  v : Box
  i : Box

def Feed.Holds (S : Feed) (E V I : Cx) : Prop :=
  ∃ g ∈ S.g, ∃ v ∈ S.v, ∃ i ∈ S.i, g * E = v * V + i * I

/-- Exchange voltage and current. -/
def Feed.flip (S : Feed) : Feed := ⟨S.g, S.i, S.v⟩
theorem Feed.Holds.flip {S : Feed} {E V I : Cx} : S.Holds E V I → S.flip.Holds E I V
  | ⟨g, hg, v, hv, i, hi, e⟩ => ⟨g, hg, i, hi, v, hv, by grind⟩

/-- Move past an element in series. -/
def Feed.step (a : Arm) (S : Feed) : Option Feed :=
  match a.z, a.y with
  | some Z, _ => some ⟨S.g, S.v, S.i.add (S.v.mul Z)⟩
  | none, some Y => some ⟨S.g.mul Y, S.v.mul Y, S.v.add (S.i.mul Y)⟩
  | none, none => none

theorem Feed.step_sound {a : Arm} {S S' : Feed} {E V1 V2 I : Cx} (h : S.step a = some S')
    (ha : a.Holds (V1 - V2) I) (hS : S.Holds E V1 I) : S'.Holds E V2 I := by
  obtain ⟨g, hg, v, hv, i, hi, e⟩ := hS
  unfold Feed.step at h
  cases hz : a.z with
  | some Z =>
    obtain ⟨z, hz, e'⟩ := ha.1 _ hz
    simp only [*, Option.some.injEq] at h; subst h
    exact ⟨g, hg, v, hv, _, Box.mem_add hi (Box.mem_mul hv hz), by grind⟩
  | none => cases hy : a.y with
    | some Y =>
      obtain ⟨y, hy, e'⟩ := ha.2 _ hy
      simp only [*, Option.some.injEq] at h; subst h
      exact ⟨_, Box.mem_mul hg hy, _, Box.mem_mul hv hy, _, Box.mem_add hv (Box.mem_mul hi hy),
        by grind⟩
    | none => simp [*] at h

/-- Move past a stage. -/
def Stage.feed (W : Itv) (S : Feed) (s : Stage Part) : Option Feed :=
  match s.two, s with
  | some (true, k, p), _ => S.step (k.arm W p.itv)
  | some (false, k, p), _ => (S.flip.step (k.arm W p.itv).flip).map Feed.flip
  | none, .buffer => some ⟨S.g, S.v, .zero⟩
  | none, .noninv rf rg => some ⟨S.g, .smul (rg.itv.frac rf.itv) S.v, .zero⟩
  | none, .inv rin rf => some ⟨S.g, .smul ((Itv.pt 1).quot rf.itv).neg (S.i.add (.smul rin.itv S.v)), .zero⟩
  | none, _ => none

theorem Stage.feed_sound {W : Itv} {ω : Rat} (hω : ω ∈ W) {s : Stage Rat} {p : Stage Part}
    (h : s.Rel Part.Fits p) {S S' : Feed} {E V1 I1 V2 I2 : Cx} (hs : s.den (.ac ω) V1 I1 V2 I2)
    (hS : S.Holds E V1 I1) (h' : p.feed W S = some S') : S'.Holds E V2 I2 := by
  unfold Stage.feed at h'
  split at h'
  · rename_i h2
    obtain ⟨x, h3, hx, hX⟩ := Stage.two_fits h h2
    have := Stage.two_den h3 hs
    simp only [if_true] at this
    obtain ⟨rfl, hl⟩ := this
    exact Feed.step_sound h' (Kind.arm_sound hω hx hX hl) hS
  · rename_i h2
    obtain ⟨x, h3, hx, hX⟩ := Stage.two_fits h h2
    have := Stage.two_den h3 hs
    simp only [Bool.false_eq_true, if_false] at this
    obtain ⟨rfl, hl⟩ := this
    simp only [Option.map_eq_some_iff] at h'
    obtain ⟨T, h', rfl⟩ := h'
    exact (Feed.step_sound h' (Kind.arm_sound hω hx hX hl).flip hS.flip).flip
  all_goals
    obtain ⟨g, hg, v, hv, i, hi, e⟩ := hS
    cases s <;> simp only [Stage.Rel] at h
  · simp only [Option.some.injEq] at h'; subst h'
    obtain ⟨h1, h2⟩ := hs
    simp only [Model.ac] at h2
    exact ⟨g, hg, v, hv, 0, Box.mem_zero, by grind⟩
  · rename_i rf rg _ rf' rg'
    simp only [Option.some.injEq] at h'; subst h'
    obtain ⟨⟨hf, hf0⟩, ⟨hg', hg0⟩⟩ := h
    obtain ⟨h1, Vx, j, h2, h3, h4⟩ := hs
    simp only [Model.ac] at h2 h3 h4
    refine ⟨g, hg, _, Box.mem_smul (Itv.mem_frac hg0 (Rat.le_of_lt hf0) hg' hf) hv, 0, Box.mem_zero, ?_⟩
    have hp : rg' + rf' ≠ 0 := by simp only [Itv.mem_def] at hf hg'; grind
    have e1 := Cx.ofRat_inv hp
    have e2 : Cx.ofRat (rg' / (rg' + rf')) = .ofRat (1 / (rg' + rf')) * .ofRat rg' := by
      rw [← Cx.ofRat_mul]; congr 1; grind
    rw [Cx.ofRat_add] at e1
    rw [e2]
    have : V1 = .ofRat (1 / (rg' + rf')) * .ofRat rg' * V2 := by grind
    grind
  · rename_i rin rf _ rin' rf'
    simp only [Option.some.injEq] at h'; subst h'
    obtain ⟨⟨hin, _⟩, ⟨hf, hf0⟩⟩ := h
    obtain ⟨Vx, h2, h3, h4⟩ := hs
    simp only [Model.ac] at h2 h3 h4
    refine ⟨g, hg, _, Box.mem_smul (Itv.mem_neg (Itv.mem_inv hf0 hf)) (Box.mem_add hi (Box.mem_smul hin hv)),
      0, Box.mem_zero, ?_⟩
    have e1 := Cx.ofRat_inv (r := rf') (by simp only [Itv.mem_def] at hf; grind)
    rw [Cx.ofRat_neg]
    have : I1 = -(.ofRat (1 / rf') * V2) := by grind
    grind
  all_goals simp at h'

/-! ## Bounds -/

/-- Bound on `|n x|² / |E|²` if `g E = d x`. -/
def ratio (g n d : Box) : Option Rat :=
  let D := d.normSq
  if 0 < D.lo then some ((g.mul n).normSq.hi / D.lo) else none

/-- `|x|² ≤ b A`, where `b` may be missing. -/
def LeOpt (x : Cx) (b : Option Rat) (A : Rat) : Prop := ∀ y, b = some y → x.normSq ≤ y * A

theorem ratio_sound {G N D : Box} {g n d E x a : Cx} {A : Rat} (hg : g ∈ G) (hn : n ∈ N) (hd : d ∈ D)
    (h : g * E = d * x) (ha : a = n * x) (hE : E.normSq ≤ A) : LeOpt a (ratio G N D) A := by
  intro y hy
  simp only [ratio] at hy
  split at hy
  · rename_i h0
    simp only [Option.some.injEq] at hy
    subst hy ha
    have h1 := (Box.mem_normSq (Box.mem_mul hg hn)).2
    have h2 := (Box.mem_normSq hd).1
    have e : (g * n).normSq * E.normSq = d.normSq * (n * x).normSq := by
      rw [← Cx.normSq_mul, ← Cx.normSq_mul]; congr 1; grind
    generalize (g * n).normSq = p at *
    have hE0 := Cx.normSq_nonneg E
    have hx0 := Cx.normSq_nonneg (n * x)
    have hp0 : 0 ≤ (G.mul N).normSq.hi := by
      have := (Box.mem_normSq (Box.mem_mul hg hn)).2
      exact Rat.le_trans (Cx.normSq_nonneg _) this
    generalize (n * x).normSq = q at *
    generalize E.normSq = r at *
    generalize d.normSq = s at *
    generalize (G.mul N).normSq.hi = P at *
    generalize D.normSq.lo = L at *
    have h3 := Rat.mul_le_mul_of_nonneg_right h1 hE0
    have h4 := Rat.mul_le_mul_of_nonneg_right h2 hx0
    have h5 := Rat.mul_le_mul_of_nonneg_left hE hp0
    have h6 : q * L ≤ P * A := by grind
    have h7 := Itv.le_div h0 h6
    have h8 : P * A / L = P / L * A := by grind
    rw [h8] at h7
    exact h7
  · simp at hy

/-- Bounds for an element in series (relative to the source): voltage and current. -/
def Feed.bounds (a : Arm) (S : Feed) (R : Rest) : Option Rat × Option Rat :=
  match R.z? with
  | some B =>
    let W := (S.v.mul B).add S.i
    (match a.y, a.z with
      | some Y, _ => ratio S.g .one (S.v.add (W.mul Y))
      | none, some Z => ratio S.g Z (W.add (S.v.mul Z))
      | none, none => none,
     match a.z, a.y with
      | some Z, _ => ratio S.g .one (W.add (S.v.mul Z))
      | none, some Y => ratio S.g Y (S.v.add (W.mul Y))
      | none, none => none)
  | none => match a.z, R with
    | some Z, .y B =>
      let D := S.v.add ((S.i.add (S.v.mul Z)).mul B)
      (ratio S.g (Z.mul B) D, ratio S.g B D)
    | _, _ => (none, none)

theorem LeOpt.none {x : Cx} {A : Rat} : LeOpt x .none A := by intro y h; simp at h

theorem Feed.bounds_sound {a : Arm} {S : Feed} {R : Rest} {E V1 V2 I : Cx} {A : Rat}
    (hE : E.normSq ≤ A) (hS : S.Holds E V1 I) (ha : a.Holds (V1 - V2) I) (hR : R.Holds V2 I) :
    LeOpt (V1 - V2) (S.bounds a R).1 A ∧ LeOpt I (S.bounds a R).2 A := by
  obtain ⟨g, hg, v, hv, i, hi, e⟩ := hS
  unfold Feed.bounds
  cases hB : R.z? with
  | some B =>
    obtain ⟨b, hb, eb⟩ := Rest.z?_sound hB hR
    have hW := Box.mem_add (Box.mem_mul hv hb) hi
    cases hz : a.z with
    | some Z =>
      obtain ⟨z, hz, ez⟩ := ha.1 _ hz
      have hD := Box.mem_add hW (Box.mem_mul hv hz)
      refine ⟨?_, ratio_sound hg Box.mem_one hD (x := I) (by grind) (by grind) hE⟩
      cases hy : a.y with
      | some Y =>
        obtain ⟨y, hy, ey⟩ := ha.2 _ hy
        exact ratio_sound hg Box.mem_one (Box.mem_add hv (Box.mem_mul hW hy)) (x := V1 - V2)
          (by grind) (by grind) hE
      | none => exact ratio_sound hg hz hD (x := I) (by grind) ez hE
    | none => cases hy : a.y with
      | some Y =>
        obtain ⟨y, hy, ey⟩ := ha.2 _ hy
        have hD := Box.mem_add hv (Box.mem_mul hW hy)
        exact ⟨ratio_sound hg Box.mem_one hD (x := V1 - V2) (by grind) (by grind) hE,
          ratio_sound hg hy hD (x := V1 - V2) (by grind) ey hE⟩
      | none => exact ⟨.none, .none⟩
  | none => cases hz : a.z with
    | none => exact ⟨.none, .none⟩
    | some Z => cases R with
      | y B =>
        obtain ⟨b, hb, eb⟩ := hR
        obtain ⟨z, hz, ez⟩ := ha.1 _ hz
        have hD := Box.mem_add hv (Box.mem_mul (Box.mem_add hi (Box.mem_mul hv hz)) hb)
        exact ⟨ratio_sound hg (Box.mem_mul hz hb) hD (x := V2) (by grind) (by grind) hE,
          ratio_sound hg hb hD (x := V2) (by grind) eb hE⟩
      | _ => exact ⟨.none, .none⟩

/-! ## The checker

`h` is the factor of `Re (V I*)` in the power: `1/2` for amplitudes, `1` at DC. `A` bounds `|E|²`. -/

def Use.Ok (h k : Rat) : Use Cx → Prop
  | .res p v i => ∃ w, p.max = some w ∧ h * (v.re * i.re + v.im * i.im) ≤ k * w
  | .cap p v _ => ∃ w, p.max = some w ∧ 0 ≤ k * w ∧ v.normSq ≤ (k * w) * (k * w)
  | .ind p _ i => ∃ w, p.max = some w ∧ 0 ≤ k * w ∧ i.normSq ≤ (k * w) * (k * w)
  | .diode .. | .npn .. | .nmos .. => False

/-- Power of a resistor from its voltage or from its current, whichever is known better. -/
def Kind.power (h A : Rat) (p : Part) (v i : Option Rat) : Option Rat :=
  match v.map (fun x => h * (x * A) / p.itv.lo), i.map (fun x => h * (x * A) * p.itv.hi) with
  | some x, some y => some (Itv.rmin x y)
  | some x, none | none, some x => some x
  | none, none => none

/-- Within the rating, given bounds on squared voltage and current? -/
def Kind.ok (h k A : Rat) (p : Part) (v i : Option Rat) (kind : Kind) : Bool :=
  p.max.any fun w => match kind with
    | .res => (Kind.power h A p v i).any (· ≤ k * w)
    | .cap => 0 ≤ k * w && v.any (· * A ≤ (k * w) * (k * w))
    | .ind => 0 ≤ k * w && i.any (· * A ≤ (k * w) * (k * w))

theorem Kind.ok_sound {h k A ω x : Rat} (h0 : 0 ≤ h) {p : Part} (hx : p.Fits x) {v i : Option Rat}
    {V I : Cx} (hv : LeOpt V v A) (hi : LeOpt I i A) : ∀ {kind : Kind}, kind.Law ω x V I →
    kind.ok h k A p v i = true → (kind.use p V I).Ok h k
  | .cap, _, hk => by
    simp only [Kind.ok, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨w, hw, h1, y, hy, h2⟩ := hk
    exact ⟨w, hw, h1, Rat.le_trans (hv y hy) h2⟩
  | .ind, _, hk => by
    simp only [Kind.ok, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨w, hw, h1, y, hy, h2⟩ := hk
    exact ⟨w, hw, h1, Rat.le_trans (hi y hy) h2⟩
  | .res, hl, hk => by
    simp only [Kind.ok, Option.any_eq_true, decide_eq_true_eq] at hk
    obtain ⟨w, hw, y, hy, h2⟩ := hk
    refine ⟨w, hw, Rat.le_trans ?_ h2⟩
    obtain ⟨⟨x1, x2⟩, x0⟩ := hx
    have hI := Cx.normSq_nonneg I
    have hV := Cx.normSq_nonneg V
    have e1 : V.re * I.re + V.im * I.im = x * I.normSq := by
      simp only [Kind.Law] at hl; rw [hl]; simp [Cx.normSq, Cx.ofRat]; grind
    have e2 : V.normSq = x * x * I.normSq := by
      simp only [Kind.Law] at hl; rw [hl, Cx.normSq_mul]; simp [Cx.normSq, Cx.ofRat]; grind
    rw [e1]
    -- from the current
    have b1 : ∀ z, i = some z → h * (x * I.normSq) ≤ h * (z * A) * p.itv.hi := by
      intro z hz
      have h3 := Rat.mul_le_mul_of_nonneg_right x2 hI
      have h4 := Rat.mul_le_mul_of_nonneg_left (hi z hz) (c := p.itv.hi) (by grind)
      have := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h3 h4) h0
      grind
    -- from the voltage
    have b2 : ∀ z, v = some z → h * (x * I.normSq) ≤ h * (z * A) / p.itv.lo := by
      intro z hz
      apply Itv.le_div x0
      have h3 := Rat.mul_le_mul_of_nonneg_left x1 (c := x * I.normSq)
        (Rat.mul_nonneg (by grind) hI)
      have h4 := hv z hz
      have := Rat.mul_le_mul_of_nonneg_left (a := x * I.normSq * p.itv.lo) (b := z * A) (by grind) h0
      grind
    unfold Kind.power at hy
    cases v <;> cases i <;>
      simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at hy <;> subst hy
    · exact b1 _ rfl
    · exact b2 _ rfl
    · have := b1 _ rfl
      have := b2 _ rfl
      simp only [Itv.rmin]; split <;> assumption

/-- Relative bounds on the squared voltage and current of every element of a stage, given what
comes before and after. -/
def Stage.stress (W : Itv) (S : Feed) (R : Rest) (s : Stage Part) :
    List (Kind × Part × Option Rat × Option Rat) :=
  match s.two, s with
  | some (true, k, p), _ => let b := S.bounds (k.arm W p.itv) R; [(k, p, b.1, b.2)]
  | some (false, k, p), _ => let b := S.flip.bounds (k.arm W p.itv).flip R.flip; [(k, p, b.2, b.1)]
  | none, .noninv rf rg =>
    let i := ratio S.g .one (.smul rg.itv S.v)
    [(.res, rf, none, i), (.res, rg, ratio S.g .one S.v, i)]
  | none, .inv rin rf =>
    let i := ratio S.g .one (S.i.add (.smul rin.itv S.v))
    [(.res, rin, ratio S.g .one (S.v.add (.smul ((Itv.pt 1).quot rin.itv) S.i)), i),
      (.res, rf, none, i)]
  | none, _ => []

def Stage.stressOk (h k A : Rat) (W : Itv) (S : Feed) (R : Rest) (s : Stage Part) : Bool :=
  (s.stress W S R).all fun (kind, p, v, i) => kind.ok h k A p v i

theorem Stage.stress_sound {h k A ω : Rat} (h0 : 0 ≤ h) {W : Itv} (hω : ω ∈ W) {s : Stage Rat}
    {p : Stage Part} (hp : s.Rel Part.Fits p) {S : Feed} {R : Rest} {E V1 I1 V2 I2 : Cx} {u : Use Cx}
    (hE : E.normSq ≤ A) (hS : S.Holds E V1 I1) (hR : R.Holds V2 I2)
    (hu : s.HasUse (.ac ω) p V1 I1 V2 I2 u) (ok : p.stressOk h k A W S R = true) : u.Ok h k := by
  have hs := hu.den
  unfold Stage.stressOk Stage.stress at ok
  split at ok
  · rename_i h2
    obtain ⟨x, h3, hx⟩ := Stage.two_fits hp h2
    have hd := Stage.two_den h3 hs
    have hu := Stage.two_use h2 hu
    simp only [if_true] at hd hu
    obtain ⟨rfl, hl⟩ := hd
    simp only [List.all_cons, List.all_nil, Bool.and_true] at ok
    have hb := Feed.bounds_sound hE hS (Kind.arm_sound hω hx.1 hx.2 hl) hR
    rw [hu]
    exact Kind.ok_sound h0 hx hb.1 hb.2 hl ok
  · rename_i h2
    obtain ⟨x, h3, hx⟩ := Stage.two_fits hp h2
    have hd := Stage.two_den h3 hs
    have hu := Stage.two_use h2 hu
    simp only [Bool.false_eq_true, if_false] at hd hu
    obtain ⟨rfl, hl⟩ := hd
    simp only [List.all_cons, List.all_nil, Bool.and_true] at ok
    have hb := Feed.bounds_sound hE hS.flip (Kind.arm_sound hω hx.1 hx.2 hl).flip hR.flip
    rw [hu]
    exact Kind.ok_sound h0 hx hb.2 hb.1 hl ok
  · obtain ⟨g, hg, v, hv, i, hi, e⟩ := hS
    cases s <;> simp only [Stage.Rel, Stage.HasUse] at hp hu
    rename_i pf pg _ rf rg
    obtain ⟨h1, Vx, j, h2, h3, h4, hu⟩ := hu
    simp only [Model.ac] at h2 h3 h4
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ok
    have hj := ratio_sound hg Box.mem_one (Box.mem_smul hp.2.1 hv) (x := j) (a := j) (by grind)
      (by grind) hE
    rcases hu with rfl | rfl
    · exact Kind.ok_sound (ω := ω) (kind := .res) h0 hp.1 .none hj h3 ok.1
    · exact Kind.ok_sound (ω := ω) (kind := .res) h0 hp.2
        (ratio_sound hg Box.mem_one hv (x := Vx) (by grind) (by grind) hE) hj h4 ok.2
  · obtain ⟨g, hg, v, hv, i, hi, e⟩ := hS
    cases s <;> simp only [Stage.Rel, Stage.HasUse] at hp hu
    rename_i pin pf _ rin rf
    obtain ⟨Vx, h2, h3, h4, hu⟩ := hu
    simp only [Model.ac] at h2 h3 h4
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ok
    have hj := ratio_sound hg Box.mem_one (Box.mem_add hi (Box.mem_smul hp.1.1 hv)) (x := I1) (a := I1)
      (by grind) (by grind) hE
    rcases hu with rfl | rfl
    · refine Kind.ok_sound (ω := ω) (kind := .res) h0 hp.1 ?_ hj h2 ok.1
      have e' := Cx.ofRat_inv (r := rin) (by have := hp.1; simp only [Part.Fits, Itv.mem_def] at this; grind)
      exact ratio_sound hg Box.mem_one (Box.mem_add hv (Box.mem_smul (Itv.mem_inv hp.1.2 hp.1.1) hi))
        (x := V1 - Vx) (by grind) (by grind) hE
    · exact Kind.ok_sound (ω := ω) (kind := .res) h0 hp.2 .none hj h4 ok.2
  · -- op-amp followers have no parts, devices no AC behaviour
    rename_i p _ _ h1 h2 h3
    cases s <;> cases p <;> simp only [Stage.Rel, Stage.HasUse, Stage.den, Model.ac, Stage.two,
      reduceCtorEq, false_and, and_false, exists_false] at hp hu h3
    all_goals first | exact (h1 _ _ rfl).elim | exact (h2 _ _ rfl).elim

/-- Every element within its rating, for one enclosure `W` of the frequency. -/
def Circuit.stressOk (h k A : Rat) (W : Itv) (R : Rest) : Circuit → Feed → Bool
  | [], _ => true
  | s :: c, S => s.stressOk h k A W S (Circuit.rest W R c) &&
      match s.feed W S with
      | some S' => Circuit.stressOk h k A W R c S'
      | none => c.isEmpty

theorem Circuit.stress_sound {h k A ω : Rat} (h0 : 0 ≤ h) {W : Itv} (hω : ω ∈ W) {R : Rest}
    {t : Chain Rat} {V2 : Cx} (ht : ∀ V I, Chain.den (.ac ω) t V I V2 0 → R.Holds V I) {E : Cx}
    {u : Use Cx} (hE : E.normSq ≤ A) : ∀ {r : Chain Rat} {c : Circuit}, Chain.Rel Part.Fits r c →
    ∀ {V1 I1 : Cx} {S : Feed}, S.Holds E V1 I1 → Chain.HasUse (.ac ω) (r ++ t) c V1 I1 V2 0 u →
      Circuit.stressOk h k A W R c S = true → u.Ok h k
  | [], [], _, _, _, _, _, hu, _ => by cases t <;> exact hu.elim
  | _ :: r, p :: c, ⟨h1, h2⟩, V1, I1, S, hS, ⟨Vm, Im, hu⟩, ok => by
    simp only [Circuit.stressOk, Bool.and_eq_true] at ok
    rcases hu with ⟨hu, hd⟩ | ⟨hs, hu⟩
    · exact Stage.stress_sound h0 hω h1 hE hS (Circuit.rest_sound hω ht h2 hd) hu ok.1
    · have ok := ok.2
      split at ok
      · rename_i hS'
        exact stress_sound h0 hω ht hE h2 (Stage.feed_sound hω h1 hs hS hS') hu ok
      · simp only [List.isEmpty_iff] at ok
        subst ok
        cases r with
        | nil => cases t <;> exact hu.elim
        | cons => exact h2.elim
  | [], _ :: _, h, _, _, _, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _, _, _, _ => h.elim

/-! ## From the netlist to the checker -/

/-- Uses of the design's own elements, when a load `t` follows it. -/
theorem hasUse_prefix {K : Type} [Lean.Grind.CommRing K] (M : Model K) (P : Rat → Part → Prop)
    (t : Chain Rat) : ∀ (r : Chain Rat) (c : Circuit) (k : Nat) (V1 I1 V2 I2 : K) (u : Use K)
    (v : Nat → K) (is : List (K × K)), 0 < k → r.Rel P c →
    Netlist.Solves M ((r ++ t).compile k) k (Chain.outNode (r ++ t) k) V1 I1 V2 I2 v is →
    Netlist.UseAt (Chain.compile c k) v is u → Chain.HasUse M (r ++ t) c V1 I1 V2 I2 u
  | [], [], _, _, _, _, _, _, _, _, _, _, _, ⟨_, hx, _⟩ => by simp [Chain.compile] at hx
  | s :: r, p :: c, k, V1, I1, V2, I2, u, v, is, hk, ⟨hp, hr⟩, h, hu => by
    obtain ⟨i1, i2, Im, rfl, hlen, h1, h2⟩ := h.split
    have hk' := Nat.lt_of_lt_of_le hk (s.next_ge k)
    rcases (Netlist.useAt_append (hlen.trans (hp.length k).symm)).1 hu with hu | hu
    · exact ⟨_, Im, .inl ⟨s.use_sound M hp hk h1 hu, compile_sound M _ _ _ _ _ _ hk' ⟨v, i2, h2⟩⟩⟩
    · rw [hp.next k] at hu
      refine ⟨_, Im, .inr ⟨?_, hasUse_prefix M P t r c _ _ _ _ _ u v i2 hk' hr h2 hu⟩⟩
      obtain ⟨_, _, h, rfl, rfl⟩ := compile_sound M [s] k V1 I1 (v (s.next k)) Im hk
        ⟨v, i1, by rw [Chain.compile_single]; exact h1⟩
      exact h
  | [], _ :: _, _, _, _, _, _, _, _, _, _, h, _, _ => h.elim
  | _ :: _, [], _, _, _, _, _, _, _, _, _, h, _, _ => h.elim

/-- Between the rails, clipping op-amps put their resistors through what ideal ones do. -/
theorem Stage.hasUse_linear {s : Stage Rat} (hs : s.Pos) {p : Stage Part} {R : Itv}
    {V1 I1 V2 I2 : Rat} {u : Use Rat} (hl : s.den .dcLinear V1 I1 V2 I2)
    (h : s.HasUse (.dc R) p V1 I1 V2 I2 u) : s.HasUse .dcLinear p V1 I1 V2 I2 u := by
  cases s <;> cases p <;> simp only [Stage.HasUse, Stage.den, Stage.Pos, Model.dc, Model.dcLinear, id]
    at hs hl h ⊢
  case noninv.noninv rf rg _ _ =>
    obtain ⟨h0, Vx, i, h1, h2, h3, hu⟩ := h
    obtain ⟨-, Vy, j, h4, h5, h6⟩ := hl
    have h7 : (rf + rg) * (i - j) = 0 := by grind
    have h8 : i - j = 0 := (Rat.mul_eq_zero.1 h7).resolve_left (by grind)
    exact ⟨h0, Vx, i, by grind, h2, h3, hu⟩
  case inv.inv =>
    obtain ⟨Vx, h1, h2, h3, hu⟩ := h
    obtain ⟨Vy, h4, h5, h6⟩ := hl
    exact ⟨Vx, h1, by grind, h3, hu⟩
  all_goals exact ⟨hl, h.2⟩

theorem Chain.hasUse_linear {R : Itv} {E : Rat} {u : Use Rat} : ∀ {r : Chain Rat} {c : Circuit},
    r.Pos → ∀ {t : Thev}, t.Ok → Chain.WP r t → r.Headroom R E t →
    ∀ {V1 I1 V2 I2 : Rat}, t.a * V1 = t.g * E - t.z * I1 →
    Chain.HasUse (.dc R) r c V1 I1 V2 I2 u → Chain.HasUse .dcLinear r c V1 I1 V2 I2 u
  | s :: r, p :: c, hp, t, ht, hw, ⟨hh, hr⟩, V1, I1, V2, I2, hsrc, ⟨Vm, Im, h⟩ => by
    have hs : s.Pos := hp s (by simp)
    have hp' : Chain.Pos r := fun x hx => hp x (by simp [hx])
    have ht' := Stage.thev_ok hs ht hw.1
    have key := Stage.dc_iff_linear hs ht hw.1 E R hh hsrc
    refine ⟨Vm, Im, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hl := (key Vm Im).1 h1.den
      exact .inl ⟨Stage.hasUse_linear hs hl h1, (Chain.dc_iff_linear hp' ht' hw.2 hr
        (Stage.thev_sound hs hsrc hl) V2 I2).1 h2⟩
    · have hl := (key Vm Im).1 h1
      exact .inr ⟨hl, hasUse_linear hp' ht' hw.2 hr (Stage.thev_sound hs hsrc hl) h2⟩
  | [], _, _, _, _, _, _, _, _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, h => h.elim

/-! DC is AC at frequency 0. -/

def Use.toCx : Use Rat → Use Cx
  | .res p v i => .res p (.ofRat v) (.ofRat i)
  | .cap p v i => .cap p (.ofRat v) (.ofRat i)
  | .ind p v i => .ind p (.ofRat v) (.ofRat i)
  | .diode d v i => .diode d (.ofRat v) (.ofRat i)
  | .npn q a b c d => .npn q (.ofRat a) (.ofRat b) (.ofRat c) (.ofRat d)
  | .nmos m a b c => .nmos m (.ofRat a) (.ofRat b) (.ofRat c)

theorem Cx.ofRat_sub (a b : Rat) : Cx.ofRat (a - b) = .ofRat a - .ofRat b := by
  ext <;> simp [Cx.ofRat]; grind
theorem Cx.ofRat_zero : Cx.ofRat 0 = 0 := rfl

theorem Stage.den_zero {s : Stage Rat} (hs : s.Pos) {V1 I1 V2 I2 : Rat}
    (h : s.den .dcLinear V1 I1 V2 I2) :
    s.den (.ac 0) (.ofRat V1) (.ofRat I1) (.ofRat V2) (.ofRat I2) := by
  have z : ∀ x : Rat, (⟨0, 0 * x⟩ : Cx) = 0 := by intro x; ext <;> simp
  cases s <;> simp only [Stage.den, Stage.Pos, Model.dcLinear, Model.ac, id, z] at hs h ⊢
  case noninv rf rg =>
    obtain ⟨rfl, Vx, i, rfl, h2, h3⟩ := h
    exact ⟨rfl, _, .ofRat i, rfl, by rw [← Cx.ofRat_sub, ← Cx.ofRat_mul, h2],
      by rw [← Cx.ofRat_mul, ← h3]⟩
  case inv rin rf =>
    obtain ⟨Vx, h1, rfl, h3⟩ := h
    exact ⟨0, by rw [← Cx.ofRat_zero, ← Cx.ofRat_sub, ← Cx.ofRat_mul, h1], rfl,
      by rw [← Cx.ofRat_zero, ← Cx.ofRat_sub, ← Cx.ofRat_mul, h3]⟩
  case buffer => exact ⟨by rw [h.1]; rfl, by rw [h.2]⟩
  case series r =>
    exact ⟨by rw [← Cx.ofRat_sub, ← Cx.ofRat_mul, h.1], by rw [h.2]⟩
  case shunt r =>
    exact ⟨by rw [h.1], by rw [← Cx.ofRat_sub, ← Cx.ofRat_mul, ← h.2]⟩
  all_goals
    simp only [← Cx.ofRat_sub, ← Cx.ofRat_zero, ← Cx.ofRat_mul]
    exact ⟨by rw [h.1], by rw [h.2]⟩

theorem Stage.hasUse_zero {s : Stage Rat} (hs : s.Pos) {p : Stage Part} {V1 I1 V2 I2 : Rat} {u : Use Rat}
    (h : s.HasUse .dcLinear p V1 I1 V2 I2 u) :
    s.HasUse (.ac 0) p (.ofRat V1) (.ofRat I1) (.ofRat V2) (.ofRat I2) u.toCx := by
  have hd := Stage.den_zero hs h.den
  cases s <;> cases p <;> simp only [Stage.HasUse, Stage.Pos] at hs h ⊢
  case noninv.noninv =>
    obtain ⟨rfl, Vx, i, h1, h2, h3, hu⟩ := h
    simp only [Model.dcLinear, Model.ac, id] at h1 h2 h3 ⊢
    refine ⟨rfl, .ofRat Vx, .ofRat i, by rw [h1], by rw [← Cx.ofRat_sub, ← Cx.ofRat_mul, h2],
      by rw [← Cx.ofRat_mul, ← h3], ?_⟩
    rcases hu with rfl | rfl
    · exact .inl (by rw [← Cx.ofRat_sub]; rfl)
    · exact .inr rfl
  case inv.inv =>
    obtain ⟨Vx, h1, h2, h3, hu⟩ := h
    simp only [Model.dcLinear, Model.ac, id] at h1 h2 h3 ⊢
    refine ⟨.ofRat Vx, by rw [← Cx.ofRat_sub, ← Cx.ofRat_mul, h1], by rw [← h2]; rfl,
      by rw [← Cx.ofRat_sub, ← Cx.ofRat_mul, h3], ?_⟩
    rcases hu with rfl | rfl
    · exact .inl (by rw [← Cx.ofRat_sub]; rfl)
    · exact .inr (by rw [← Cx.ofRat_sub]; rfl)
  all_goals
    obtain ⟨-, rfl⟩ := h
    exact ⟨hd, by simp only [Use.toCx, Cx.ofRat_sub]⟩

theorem Chain.den_zero : ∀ {r : Chain Rat}, r.Pos → ∀ {V1 I1 V2 I2 : Rat},
    r.den .dcLinear V1 I1 V2 I2 → r.den (.ac 0) (.ofRat V1) (.ofRat I1) (.ofRat V2) (.ofRat I2)
  | [], _, _, _, _, _, ⟨h1, h2⟩ => ⟨by rw [h1], by rw [h2]⟩
  | s :: _, hp, _, _, _, _, ⟨_, _, h1, h2⟩ =>
    ⟨_, _, Stage.den_zero (hp s (by simp)) h1, den_zero (fun x hx => hp x (by simp [hx])) h2⟩

theorem Chain.hasUse_zero {u : Use Rat} : ∀ {r : Chain Rat} {c : Circuit}, r.Pos →
    ∀ {V1 I1 V2 I2 : Rat}, Chain.HasUse .dcLinear r c V1 I1 V2 I2 u →
    Chain.HasUse (.ac 0) r c (.ofRat V1) (.ofRat I1) (.ofRat V2) (.ofRat I2) u.toCx
  | s :: r, _ :: _, hp, _, _, _, _, ⟨_, _, h⟩ => by
    have hs : s.Pos := hp s (by simp)
    have hp' : Chain.Pos r := fun x hx => hp x (by simp [hx])
    exact ⟨_, _, h.imp (fun h => ⟨Stage.hasUse_zero hs h.1, Chain.den_zero hp' h.2⟩)
      (fun h => ⟨Stage.den_zero hs h.1, hasUse_zero hp' h.2⟩)⟩
  | [], _, _, _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, _, _, h => h.elim

theorem Use.Ok.within {k : Rat} : ∀ {u : Use Rat}, u.toCx.Ok 1 k → u.Within k
  | .res .., ⟨w, h1, h2⟩ => ⟨w, h1, by simp only [Cx.ofRat] at h2; grind⟩
  | .cap _ v _, ⟨w, h1, h2, h3⟩ => by
    refine ⟨w, h1, ?_⟩
    simp only [Cx.ofRat, Cx.normSq] at h3
    generalize k * w = x at *
    constructor
    · by_cases h : -x ≤ v
      · exact h
      · have := Rat.mul_pos (a := -v - x) (b := -v + x) (by grind) (by grind); grind
    · by_cases h : v ≤ x
      · exact h
      · have := Rat.mul_pos (a := v - x) (b := v + x) (by grind) (by grind); grind
  | .ind _ _ v, ⟨w, h1, h2, h3⟩ => by
    refine ⟨w, h1, ?_⟩
    simp only [Cx.ofRat, Cx.normSq] at h3
    generalize k * w = x at *
    constructor
    · by_cases h : -x ≤ v
      · exact h
      · have := Rat.mul_pos (a := -v - x) (b := -v + x) (by grind) (by grind); grind
    · by_cases h : v ≤ x
      · exact h
      · have := Rat.mul_pos (a := v - x) (b := v + x) (by grind) (by grind); grind
  | .diode .., h | .npn .., h | .nmos .., h => h.elim

theorem Use.Ok.withinAc {k : Rat} : ∀ {u : Use Cx}, u.Ok (1/2) k → u.WithinAc k
  | .res .., ⟨w, h1, h2⟩ => ⟨w, h1, by simp only [Cx.avgPower]; grind⟩
  | .cap .., h | .ind .., h => h
  | .diode .., h | .npn .., h | .nmos .., h => h.elim

/-! ## Checking -/

/-- What the output looks at. -/
def Spec.loadRest (S : Spec) : Rest :=
  match S.loadI with
  | some L => .y (.ofReal ((Itv.pt 1).quot L))
  | none => .y .zero

/-- What drives the input. -/
def Spec.feed (S : Spec) : Feed := ⟨.one, .one, .ofReal S.srcZ⟩

theorem Spec.feed_holds {S : Spec} {Z : Rat} (hZ : Z ∈ S.srcZ) {E V I : Cx} (h : V = E - .ofRat Z * I) :
    S.feed.Holds E V I :=
  ⟨1, Box.mem_one, 1, Box.mem_one, _, Box.mem_ofReal hZ, by grind⟩

/-- The load, as a chain. -/
def loadChain (l : Option Rat) : Chain Rat := Chain.close [] l
theorem Chain.close_eq (r : Chain Rat) (l : Option Rat) : r.close l = r ++ loadChain l := by
  cases l <;> simp [Chain.close, loadChain]

theorem Spec.load_sound {S : Spec} (hw : S.WF) {l : Option Rat} (hl : S.LoadIs l) {ω : Rat} {V I V2 : Cx}
    (h : Chain.den (.ac ω) (loadChain l) V I V2 0) : S.loadRest.Holds V I := by
  have hw := hw.1
  unfold Spec.LoadIs at hl
  unfold Spec.loadRest
  cases hS : S.loadI <;> cases l <;> simp only [hS] at hl
  · exact ⟨0, Box.mem_zero, by have := h.2; grind⟩
  · rename_i L x
    simp only [hS, optB, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨_, _, ⟨h1, h2⟩, h3, h4⟩ := h
    refine ⟨_, Box.mem_ofReal (Itv.mem_inv hw.1 hl), ?_⟩
    have := Cx.ofRat_inv (r := x) (by simp only [Itv.mem_def] at hl; grind)
    simp only [Model.ac] at h2
    grind

/-- Where to split a frequency range: near the geometric mean, or in the middle below an octave or so. -/
def Itv.split (W : Itv) : Rat :=
  if W.lo ≤ 0 then W.hi / 1024
  else if 4 * W.lo < W.hi then W.lo * (2 : Rat) ^ ((W.hi / W.lo).floor.toNat.log2 / 2)
  else (W.lo + W.hi) / 2

/-- Check a predicate on all of an interval, bisecting where it fails. -/
def Itv.cover (ok : Itv → Bool) : Nat → Itv → Bool
  | 0, W => ok W
  | n + 1, W => ok W || (Itv.cover ok n ⟨W.lo, W.split⟩ && Itv.cover ok n ⟨W.split, W.hi⟩)

theorem Itv.cover_sound {ok : Itv → Bool} : ∀ {n : Nat} {W : Itv}, W.cover ok n = true →
    ∀ {ω}, ω ∈ W → ∃ W' : Itv, ω ∈ W' ∧ ok W' = true
  | 0, W, h, _, hω => ⟨W, hω, h⟩
  | n + 1, W, h, ω, hω => by
    simp only [Itv.cover, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact ⟨W, hω, h⟩
    · generalize W.split = m at h1 h2
      rcases Rat.le_total (a := ω) (b := m) with hm | hm
      · exact cover_sound h1 ⟨hω.1, hm⟩
      · exact cover_sound h2 ⟨hm, hω.2⟩

/-- Bisection depth over a drive's frequency range: a few levels down to octaves, then 0.1 %. -/
def driveDepth : Nat := 14

/-- Are all parts within their ratings? -/
def checkStress (c : Circuit) (S : RatedSpec) : Bool :=
  decide (0 < S.maxStress ∧ S.maxStress ≤ 1) &&
  S.drives.all (fun d => decide (0 ≤ d.omega.lo ∧ d.omega.lo ≤ d.omega.hi ∧ 0 ≤ d.amplitude.si ∧
    (0 < d.omega.lo ∨ d.amplitude.si ≤ S.srcV.mag))) &&
  c.stressOk 1 S.maxStress (S.srcV.mag * S.srcV.mag) (.pt 0) S.loadRest S.feed &&
  S.drives.all fun d => Itv.cover (fun W =>
    c.stressOk (1/2) S.maxStress (d.amplitude.si * d.amplitude.si) W S.loadRest S.feed) driveDepth d.omega

/-- The type checker for `RatedMeets`. -/
def checkRated (c : Circuit) (S : RatedSpec) : Bool := check c S.toSpec && checkStress c S

theorem Circuit.Realizes.fits : ∀ {r : Chain Rat} {c : Circuit}, c.Realizes r → c.Valid →
    Chain.Rel Part.Fits r c
  | [], [], _, _ => trivial
  | s :: r, p :: c, ⟨h1, h2⟩, hv => by
    refine ⟨?_, fits h2 fun x hx => hv x (by simp [hx])⟩
    have := hv p (by simp)
    cases s <;> cases p <;> simp only [Stage.Rel, Stage.All] at h1 this ⊢
    all_goals first
      | exact h1
      | exact ⟨h1, this.pos⟩
      | exact ⟨h1.1, h1.2, this.pos⟩
      | exact ⟨⟨h1.1, this.1.pos⟩, h1.2, this.2.pos⟩
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

/-- **Soundness of the rating checker.** -/
theorem checkRated_sound {c : Circuit} {S : RatedSpec} (h : checkRated c S = true) :
    RatedMeets c S := by
  simp only [checkRated, checkStress, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hc, ⟨⟨hm, hd⟩, dc⟩, ac⟩ := h
  have M := check_sound hc
  refine ⟨M, hm, hd, ?_, ?_⟩
  · intro r hr l hl E hE Z hZ V1 I1 V2 u ⟨h1, v, is, h2, h3⟩
    have hZ0 : 0 ≤ Z := Rat.le_trans M.wf.2.2.1 hZ.1
    have hrp := hr.pos M.valid M.linear M.wf hl
    have hin := Chain.close_in hr.itvs hl
    have pos := Chain.close_pos M.wf (Circuit.itvs_pos M.valid M.linear)
    have nn := PortTy.source_nn (Z := S.srcZ) M.wf.2.2.1
    simp only [check, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, wp, -⟩, head⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
    have hw := Chain.wp_sound hin pos nn (PortTy.mem_source hZ) wp
    have hh := Chain.headroom_sound hE hin pos nn (PortTy.mem_source hZ) head
    rw [Chain.close_eq] at h2 hrp hw hh
    have hu := hasUse_prefix (.dc S.rails) _ _ r c 1 V1 I1 V2 0 u v is (by omega) hr h2 h3
    have hu := Chain.hasUse_zero hrp (Chain.hasUse_linear hrp (Thev.source_ok hZ0) hw hh
      ((source_eq E Z V1 I1).1 h1) hu)
    refine (Circuit.stress_sound (by grind) (Itv.mem_pt 0) (fun V I => S.load_sound M.wf hl)
      (E := .ofRat E) ?_ (hr.fits M.valid) (Spec.feed_holds hZ ?_) hu dc).within
    · have := (Itv.mag_sq hE).2
      simp only [Cx.ofRat, Cx.normSq]; grind
    · rw [h1, Cx.ofRat_sub, Cx.ofRat_mul]
  · intro r hr l hl Z hZ d hd' ω hω Vs hVs V1 I1 V2 u ⟨h1, v, is, h2, h3⟩
    obtain ⟨W, hW, ok⟩ := Itv.cover_sound (ac d hd') hω
    rw [Chain.close_eq] at h2
    have hu := hasUse_prefix (.ac ω) _ _ r c 1 V1 I1 V2 0 u v is (by omega) hr h2 h3
    exact (Circuit.stress_sound (by grind) hW (fun V I => S.load_sound M.wf hl) hVs
      (hr.fits M.valid) (Spec.feed_holds hZ h1) hu ok).withinAc

/-! ## Synthesis -/

/-- Sketches are rejected for their ports only; ratings are a matter for finished circuits. -/
def RatedSpec.goal (S : RatedSpec) : Goal := { S.toSpec.goal with accept := (checkRated · S) }

theorem RatedSpec.goal_sound (S : RatedSpec) : S.goal.RejectSound (RatedMeets · S) :=
  fun k c hf h M => S.toSpec.goal_sound k c hf h M.meets

/-- Find a circuit of type `S`, with all parts within their ratings. -/
def synthesizeRated (kit : Kit) (S : RatedSpec) (size : Nat := 4) (budget : Nat := 4000) : Report :=
  runSketchesTwice S.goal (sketches kit S.toSpec size) budget

/-- **Synthesis with ratings is correct by construction.** -/
theorem synthesizeRated_sound {kit : Kit} {S : RatedSpec} {size budget : Nat} {c : Circuit}
    (h : (synthesizeRated kit S size budget).outcome = .found c) : RatedMeets c S :=
  checkRated_sound (runSketchesTwice_found h)

/-! ## Kits with ratings -/

/-- Give parts a rating. -/
def Kit.rated (w : Rat) (ps : List Part) : List Part := ps.map ({ · with max := some w })

/-- For loudspeaker crossovers, at 5 %: 10 W and 25 W resistors from 1 Ω to 82 Ω, film capacitors
from 1 µF to 68 µF for 50 V and 100 V, ferrite-core inductors from 100 µH to 2.2 mH in two core sizes.
A core stores a certain energy before it saturates, so the current goes down as `1 / √L`. The numbers
are typical; check them against the datasheet of the part you buy. -/
def Kit.crossover : Kit :=
  let rs := (series e12 0 2 (5/100)).flatMap fun p => rated 10 [p] ++ rated 25 [p]
  let cs := (series e6 (-6) 2 (5/100)).flatMap fun p => rated 50 [p] ++ rated 100 [p]
  let ls := [(100, 7), (150, 5.7), (220, 4.7), (330, 3.8), (470, 3.2), (680, 2.7), (1000, 2.2),
      (1500, 1.8), (2200, 1.5)].flatMap fun (l, i) =>
    [(⟨l / 1000000, 5/100, some i⟩ : Part), ⟨l / 1000000, 5/100, some (2 * i)⟩]
  { r0 := rs.headD ⟨10, 5/100, some 10⟩, rs := rs.tail
    c0 := cs.headD ⟨1/1000000, 5/100, some 50⟩, cs := cs.tail
    l0 := ls.headD ⟨1/10000, 5/100, some 7⟩, ls := ls.tail, useL := true }

/-! ## Stress report -/

/-- Relative bounds for every element, for one enclosure of the frequency. -/
def Circuit.stress (W : Itv) (R : Rest) : Circuit → Feed → List (Kind × Part × Option Rat × Option Rat)
  | [], _ => []
  | s :: c, S => s.stress W S (Circuit.rest W R c) ++
      match s.feed W S with
      | some S' => Circuit.stress W R c S'
      | none => []

/-- Square root, for display only. -/
private def sqrt (y : Rat) : Rat :=
  ((Float.sqrt (Float.ofInt y.num / Float.ofNat y.den) * 1000000).toUInt64.toNat : Rat) / 1000000

/-- What counts for a part: power, amplitude of the voltage, or amplitude of the current. -/
private def figure (h A : Rat) : Kind × Part × Option Rat × Option Rat → Option Rat
  | (.res, p, v, i) => Kind.power h A p v i
  | (.cap, _, v, _) => v.map (sqrt <| · * A)
  | (.ind, _, _, i) => i.map (sqrt <| · * A)

/-- Slices of a frequency range, 2 % wide. -/
private def slices (W : Itv) : List Itv :=
  let lo := Itv.rmax W.lo (W.hi / 100000)
  go 1000 lo (if W.lo < lo then [⟨W.lo, lo⟩] else [])
where
  go : Nat → Rat → List Itv → List Itv
    | 0, a, acc => ⟨a, W.hi⟩ :: acc
    | n + 1, a, acc =>
      let b := ((a * 1020).ceil : Rat) / 1000
      if W.hi ≤ b then ⟨a, W.hi⟩ :: acc else go n b (⟨a, b⟩ :: acc)

/-- The worst that can happen to each part, at DC and for each drive of `S`, tolerances included,
next to its rating: average power for resistors, peak voltage for capacitors, peak current for
inductors. Upper bounds, by the same (slightly pessimistic) rules as `checkRated`. -/
def Circuit.worstAc (c : Circuit) (S : RatedSpec) :
    List (String × Kind × Part × Option Rat × Option Rat × Rat) :=
  let at' (h A : Rat) (W : Itv) := (c.stress W S.loadRest S.feed).map (figure h A)
  let dc := at' 1 (S.srcV.mag * S.srcV.mag) (.pt 0)
  let ac := S.drives.flatMap fun d => (slices d.omega).map fun W =>
    (W, at' (1/2) (d.amplitude.si * d.amplitude.si) W)
  let parts : List (String × Kind × Part) := c.flatMap fun s => match s.two, s with
    | some (_, k, p), _ => [((s.map fun p => { p with max := none }).describe, k, p)]
    | none, .noninv rf rg => [("amp Rf " ++ siPrefix rf.nominal ++ "Ω", .res, rf),
        ("amp Rg " ++ siPrefix rg.nominal ++ "Ω", .res, rg)]
    | none, .inv rin rf => [("amp Rin " ++ siPrefix rin.nominal ++ "Ω", .res, rin),
        ("amp Rf " ++ siPrefix rf.nominal ++ "Ω", .res, rf)]
    | _, _ => []
  parts.zipIdx.map fun ((name, k, p), n) =>
    let get (l : List (Option Rat)) : Option Rat := (l[n]?).join
    -- `none`: unbounded
    let worst := ac.foldl (init := (some 0, 0)) fun (m, f) (W, l) => match m, get l with
      | some x, some y => if x < y then (some y, (W.lo + W.hi) / 2) else (m, f)
      | _, _ => (none, 0)
    (name, k, p, get dc, worst)

def Kind.unit : Kind → String | .res => "W" | .cap => "V" | .ind => "A"

/-- `worstAc` for reading: each part's worst case next to its rating. -/
def Circuit.stressAc (c : Circuit) (S : RatedSpec) : String :=
  "\n".intercalate <| (c.worstAc S).map fun (name, k, p, dc, worst) =>
    let u := k.unit
    let num (x : Rat) : String := siPrefix (((x * 1000).ceil : Rat) / 1000) ++ u
    let top := match dc, worst.1 with
      | some x, some y => some (Itv.rmax x y)
      | _, _ => none
    let share := match p.max, top with
      | some w, some x => s!"{(x / w * 100).ceil} % of {siPrefix w}{u}"
      | some w, none => s!"no bound, rated {siPrefix w}{u}"
      | none, _ => "no rating"
    let show' : Option Rat → String | some x => num x | none => "?"
    let ac := if S.drives.isEmpty then "" else s!", AC {show' worst.1}" ++
      (if worst.2 = 0 then "" else s!" at {siPrefix ((worst.2 / (6283185/1000000)).floor)}Hz")
    s!"{name}: {share} (DC {show' dc}{ac})"

end ElectroLean
