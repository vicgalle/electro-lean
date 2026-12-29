import ElectroLean.Typing
/-!
# Behavioural types

`Spec` is what a designer writes down. `Meets c S` is what it *means*: a statement about
Kirchhoff's laws on the compiled netlist, for **every** component value within tolerance, every
source voltage and impedance in range, every load in range, and every frequency in each band.

* `check c S = true → Meets c S` (`check_sound`), by interval type inference;
* `refute C S = true →` no circuit described by the sketch `C` meets `S` (`refute_sound`).
-/
namespace ElectroLean

def Range.itv (r : Range d) : Itv := ⟨r.lo.si, r.hi.si⟩

def optB (o : Option α) (p : α → Bool) : Bool := match o with | some x => p x | none => true
theorem optB_some {o : Option α} {p : α → Bool} (h : optB o p = true) {x : α} (hx : o = some x) :
    p x = true := by subst hx; exact h

/-- A chain with its load attached. -/
def Chain.close (c : Chain α) (l : Option α) : Chain α :=
  match l with
  | some x => c ++ [.shunt x]
  | none => c

/-- A frequency mask: `|Vout / Vsource|` stays within `gain` over the whole band `freq`. -/
structure Band where
  freq : Range .frequency
  gain : Range .one
  deriving DecidableEq, Repr

/-- Angular frequencies `ω = 2πf` of a band, using `6.283185 < 2π < 6.283186`. -/
def Band.omega (b : Band) : Itv := ⟨6283185/1000000 * b.freq.lo.si, 6283186/1000000 * b.freq.hi.si⟩

/-- A behavioural type for circuits. Omitted fields are unconstrained. -/
structure Spec where
  /-- Open-circuit voltage of whatever drives the input. -/
  source : Range .voltage
  /-- Output impedance of whatever drives the input. -/
  sourceZ : Range .resistance := ⟨⟨0⟩, ⟨0⟩⟩
  /-- Op-amp supply rails. Without a supply, only passive circuits are allowed. -/
  supply : Option (Range .voltage) := none
  /-- Resistive load attached to the output. Every other requirement is about the loaded circuit. -/
  load : Option (Range .resistance) := none
  /-- Output voltage (with the load, if any). -/
  vout : Option (Range .voltage) := none
  /-- DC gain from source to output. -/
  gain : Option (Range .one) := none
  /-- Maximum DC output resistance. -/
  zoutMax : Option Resistance := none
  /-- Minimum DC input resistance. -/
  zinMin : Option Resistance := none
  /-- AC gain masks. -/
  bands : List Band := []
  deriving DecidableEq, Repr

namespace Spec
def srcV (S : Spec) : Itv := S.source.itv
def srcZ (S : Spec) : Itv := S.sourceZ.itv
def rails (S : Spec) : Itv := match S.supply with | some r => r.itv | none => ⟨0, 0⟩

def loadI (S : Spec) : Option Itv := S.load.map Range.itv

/-- `l` is a load allowed by the specification. -/
def LoadIs (S : Spec) (l : Option Rat) : Prop :=
  match S.loadI, l with
  | some L, some x => x ∈ L
  | none, none => True
  | _, _ => False

/-- One end of the load range. -/
def loadAt (S : Spec) (hi : Bool) : Option Rat := S.loadI.map fun L => if hi then L.hi else L.lo

/-- Ranges are non-empty and impedances non-negative: rules out vacuous specifications. -/
def WF (S : Spec) : Prop :=
  (optB S.loadI fun L => decide (0 < L.lo) && decide (L.lo ≤ L.hi)) = true ∧ S.srcV.lo ≤ S.srcV.hi ∧ 0 ≤ S.srcZ.lo ∧ S.srcZ.lo ≤ S.srcZ.hi ∧
  ∀ b ∈ S.bands, 0 ≤ b.omega.lo ∧ b.omega.lo ≤ b.omega.hi ∧ 0 ≤ b.gain.lo.si
instance (S : Spec) : Decidable S.WF := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

theorem loadAt_is {S : Spec} (h : S.WF) (b : Bool) : S.LoadIs (S.loadAt b) := by
  have h := h.1
  unfold LoadIs loadAt
  cases hl : S.loadI with
  | none => simp
  | some L =>
    simp only [hl, optB, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Option.map]
    cases b
    · exact ⟨Rat.le_refl, h.2⟩
    · exact ⟨h.2, Rat.le_refl⟩
end Spec

/-! ## Meaning -/

/-- Parts have positive values and a tolerance in `[0, 1)`. -/
def Part.Valid (p : Part) : Prop := 0 < p.nominal ∧ 0 ≤ p.tol ∧ p.tol < 1
instance (p : Part) : Decidable p.Valid := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem Part.Valid.pos {p : Part} (h : p.Valid) : 0 < p.nominal * (1 - p.tol) :=
  Rat.mul_pos h.1 (by have := h.2.2; grind)

def Stage.All (P : α → Prop) : Stage α → Prop
  | .series r | .shunt r | .shuntC r | .seriesC r | .seriesL r | .shuntL r => P r
  | .buffer | .seriesD _ | .shuntD _ | .follower _ => True
  | .npnInv _ r | .nmosInv _ r => P r
  | .noninv a b | .inv a b => P a ∧ P b
instance (P : α → Prop) [DecidablePred P] (s : Stage α) : Decidable (s.All P) := by
  cases s <;> simp only [Stage.All] <;> infer_instance

def Circuit.Valid (c : Circuit) : Prop := ∀ s ∈ c, Stage.All Part.Valid s
instance (c : Circuit) : Decidable c.Valid := inferInstanceAs (Decidable (∀ s ∈ c, _))

def Chain.passive (c : Chain α) : Bool := c.all fun s => !s.active

/-- Linear in the sense of this type system: no diodes or transistors. -/
def Stage.linear : Stage α → Bool
  | .seriesD _ | .shuntD _ | .follower _ | .npnInv .. | .nmosInv .. => false
  | _ => true
def Chain.linear (c : Chain α) : Bool := c.all Stage.linear

/-- Port behaviour of realization `r`'s netlist when driven by a source `(E, Z)`. -/
def Driven [Lean.Grind.CommRing K] (M : Model K) (r : Chain Rat) (E Z V1 I1 V2 I2 : K) : Prop :=
  V1 = E - Z * I1 ∧ Netlist.Behaves M (r.compile 1) 1 (r.outNode 1) V1 I1 V2 I2

/-- DC obligations for one realization (load included) and one source. They are about the ports: an
op-amp that clips behind a series capacitor would not show here, although `check` rejects it. Gain and
input resistance mean nothing for a source fixed at 0 V. -/
structure DcOk (S : Spec) (r : Chain Rat) (E Z : Rat) : Prop where
  /-- With clipping op-amps, the driven circuit is *indistinguishable* from a Thévenin source
  whose parameters satisfy the specification: solutions exist, and there are no others. -/
  port : ∃ g z : Rat,
    (∀ x, S.gain = some x → g ∈ x.itv) ∧ (∀ x, S.vout = some x → g * E ∈ x.itv) ∧
    0 ≤ z ∧ (∀ x, S.zoutMax = some x → z ≤ x.si) ∧
    ∀ V2 I2, (∃ V1 I1, Driven (.dc S.rails) r E Z V1 I1 V2 I2) ↔ V2 = g * E - z * I2
  /-- Well-typed circuits don't clip. -/
  linear : ∀ V1 I1 V2 I2, Driven (.dc S.rails) r E Z V1 I1 V2 I2 → Driven .dcLinear r E Z V1 I1 V2 I2
  /-- Input conductance `y`. -/
  zin : ∀ x, S.zinMin = some x → ∀ V1 I1 V2, Driven (.dc S.rails) r E Z V1 I1 V2 0 →
    ∃ y, 0 ≤ y ∧ I1 = y * V1 ∧ y * x.si ≤ 1

/-- AC obligations for one realization, one source resistance and one frequency. -/
structure AcOk (b : Band) (r : Chain Rat) (Z ω : Rat) : Prop where
  bound : ∀ Vs V1 I1 V2, Driven (.ac ω) r Vs (.ofRat Z) V1 I1 V2 0 →
    b.gain.lo.si * b.gain.lo.si * Vs.normSq ≤ V2.normSq ∧
    V2.normSq ≤ b.gain.hi.si * b.gain.hi.si * Vs.normSq
  exist : ∀ Vs, ∃ V1 I1 V2, Driven (.ac ω) r Vs (.ofRat Z) V1 I1 V2 0

/-- `c` has behavioural type `S`. -/
structure Meets (c : Circuit) (S : Spec) : Prop where
  wf : S.WF
  valid : c.Valid
  /-- Specifications of this kind are for linear circuits. -/
  linear : c.linear = true
  powered : S.supply = none → c.passive = true
  dc : ∀ r, c.Realizes r → ∀ l, S.LoadIs l → ∀ E ∈ S.srcV, ∀ Z ∈ S.srcZ, DcOk S (r.close l) E Z
  ac : ∀ r, c.Realizes r → ∀ l, S.LoadIs l → ∀ Z ∈ S.srcZ, ∀ b ∈ S.bands, ∀ ω ∈ b.omega,
    AcOk b (r.close l) Z ω

/-- `Impl S`: circuits of type `S`. Inhabiting this type is the synthesis problem. -/
def Impl (S : Spec) := { c : Circuit // Meets c S }

/-! ## Checking -/

def Circuit.itvs (c : Circuit) : Chain Itv := List.map (Stage.map Part.itv) c

theorem Circuit.itvs_pos {c : Circuit} (h : c.Valid) (hl : c.linear = true) :
    (Circuit.itvs c).posB = true := by
  simp only [Chain.posB, Circuit.itvs, List.all_map, List.all_eq_true, Function.comp]
  intro s hs
  have := h s hs
  have hl := List.all_eq_true.1 hl s hs
  cases s <;> simp only [Stage.map, Stage.posB, Stage.All, Part.itv, Stage.linear,
    Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at *
  all_goals first
    | exact this.pos
    | exact ⟨this.1.pos, this.2.pos⟩

theorem Circuit.Realizes.itvs {r : Chain Rat} {c : Circuit} (h : c.Realizes r) :
    Chain.In r c.itvs := Chain.Rel.map (P := fun x (I : Itv) => x ∈ I) Part.itv h

theorem Chain.Rel.append {P : α → β → Prop} : ∀ {x : Chain α} {y : Chain β} {x' : Chain α}
    {y' : Chain β}, Rel P x y → Rel P x' y' → Rel P (x ++ x') (y ++ y')
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, ⟨h1, h2⟩, h => ⟨h1, Rel.append h2 h⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem Chain.close_in {r : Chain Rat} {C : Chain Itv} (h : r.In C) {S : Spec} {l : Option Rat}
    (hl : S.LoadIs l) : (r.close l).In (C.close S.loadI) := by
  unfold Spec.LoadIs at hl
  cases hS : S.loadI <;> cases l <;> simp only [hS] at hl
  · exact h
  · exact Chain.Rel.append h ⟨hl, trivial⟩

theorem Chain.close_pos {S : Spec} (hw : S.WF) {C : Chain Itv} (h : C.posB = true) :
    (C.close S.loadI).posB = true := by
  have hw := hw.1
  cases hS : S.loadI with
  | none => exact h
  | some L =>
    simp only [hS, optB, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [Chain.posB, Chain.close, List.all_append] at *
    simp [Stage.posB, hw.1, h]

theorem Circuit.Realizes.pos {r : Chain Rat} {c : Circuit} (h : c.Realizes r) (hv : c.Valid)
    (hl : c.linear = true) {S : Spec} (hw : S.WF) {l : Option Rat} (hS : S.LoadIs l) :
    (Chain.close r l).Pos :=
  Chain.pos_of_posB (Chain.close_in h.itvs hS) (Chain.close_pos hw (itvs_pos hv hl))

def Band.okOn (b : Band) (C : Chain Itv) (Z W : Itv) : Bool :=
  let N := C.attenI W Z
  (!C.singular || 0 < W.lo) &&
  b.gain.lo.si * b.gain.lo.si * N.hi ≤ 1 && 1 ≤ b.gain.hi.si * b.gain.hi.si * N.lo

/-- Check a mask over a band, bisecting (geometrically, roughly) where intervals are too coarse. -/
def Band.okB (b : Band) (C : Chain Itv) (Z : Itv) : Nat → Itv → Bool
  | 0, W => b.okOn C Z W
  | n + 1, W => b.okOn C Z W ||
      let m := if 4 * W.lo < W.hi then (if W.lo = 0 then W.hi / 4 else 2 * W.lo) else (W.lo + W.hi) / 2
      Band.okB b C Z n ⟨W.lo, m⟩ && Band.okB b C Z n ⟨m, W.hi⟩

theorem Band.okB_sound {b : Band} {C : Chain Itv} {Z : Itv} : ∀ {n : Nat} {W : Itv},
    b.okB C Z n W = true → ∀ {ω}, ω ∈ W → ∃ W', ω ∈ W' ∧ b.okOn C Z W' = true
  | 0, W, h, _, hω => ⟨W, hω, h⟩
  | n + 1, W, h, ω, hω => by
    simp only [Band.okB, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact ⟨W, hω, h⟩
    · generalize (if 4 * W.lo < W.hi then _ else _ : Rat) = m at h1 h2
      rcases Rat.le_total (a := ω) (b := m) with hm | hm
      · exact okB_sound h1 ⟨hω.1, hm⟩
      · exact okB_sound h2 ⟨hm, hω.2⟩


/-- Bisection depth for frequency masks. Resonant circuits may need many slices. -/
def bandDepth : Nat := 9

/-- The type checker. -/
def check (c : Circuit) (S : Spec) : Bool :=
  let C := Chain.close c.itvs S.loadI
  let T0 := PortTy.source S.srcZ
  let T := C.infer T0
  decide S.WF && decide c.Valid && c.linear && (S.supply.isSome || c.passive) &&
  (C.wpB T0 && decide (0 < T.a.lo)) &&
  C.headroomB S.rails S.srcV T0 &&
  optB S.gain (fun x => T.gain.sub x.itv) &&
  optB S.vout (fun x => (T.gain.mul S.srcV).sub x.itv) &&
  optB S.zoutMax (fun x => decide (T.zout.hi ≤ x.si)) &&
  optB S.zinMin (fun x => C.ginB && decide (0 ≤ x.si) && decide (C.ginI.hi * x.si ≤ 1)) &&
  -- the ends of each band first: cheap, and where most candidates fail
  S.bands.all (fun b => (!C.singular || decide (0 < b.omega.lo)) &&
    b.okOn C S.srcZ (.pt b.omega.lo) && b.okOn C S.srcZ (.pt b.omega.hi)) &&
  S.bands.all (fun b => b.okB C S.srcZ bandDepth b.omega)

theorem source_eq (E Z V1 I1 : Rat) :
    V1 = E - Z * I1 ↔ (Thev.source Z).a * V1 = (Thev.source Z).g * E - (Thev.source Z).z * I1 := by
  simp only [Thev.source, Rat.one_mul]

/-- Linear DC behaviour of a driven realization, exactly. -/
theorem driven_linear {r : Chain Rat} (hr : r.Pos) {Z : Rat} (hZ : 0 ≤ Z)
    (hw : Chain.WP r (.source Z)) (ha : 0 < (r.thev (.source Z)).a) (E V2 I2 : Rat) :
    (∃ V1 I1, Driven .dcLinear r E Z V1 I1 V2 I2) ↔
      V2 = (r.thev (.source Z)).gain * E - (r.thev (.source Z)).zout * I2 := by
  have h := Chain.thev_exact hr (Thev.source_ok hZ) hw E V2 I2
  simp only [← source_eq] at h
  simp only [Driven, compile_correct, h, Thev.gain, Thev.zout]
  constructor <;> intro h <;> grind

/-- AC behaviour of a driven realization: attenuation is exactly `atten`. -/
theorem driven_ac {r : Chain Rat} (hr : r.Pos) {ω Z : Rat} (hω : r.singular = true → 0 < ω) {Vs V1 I1 V2 : Cx}
    (h : Driven (.ac ω) r Vs (.ofRat Z) V1 I1 V2 0) :
    Vs.normSq = r.atten ω Z * V2.normSq := by
  obtain ⟨h1, h2⟩ := h
  rw [compile_correct, Chain.acRow_exact ω hr hω] at h2
  rw [Chain.atten, ← Cx.normSq_mul]
  congr 1
  grind

theorem driven_ac_exists {r : Chain Rat} (hr : r.Pos) {ω Z : Rat}
    (hω : r.singular = true → 0 < ω) (hN : r.atten ω Z ≠ 0) (Vs : Cx) :
    ∃ V1 I1 V2, Driven (.ac ω) r Vs (.ofRat Z) V1 I1 V2 0 := by
  -- V2 = Vs * conj(A) / |A|²
  let A := (r.acRow ω).1 + .ofRat Z * (r.acRow ω).2
  let V2 := Vs * ⟨A.re / A.normSq, -A.im / A.normSq⟩
  have hA : A * V2 = Vs := by
    have hN' : A.normSq ≠ 0 := hN
    have hu : A * ⟨A.re / A.normSq, -A.im / A.normSq⟩ = (1 : Cx) := by
      have e : A.normSq = A.re * A.re + A.im * A.im := rfl
      generalize A.normSq = n at *
      ext <;> simp <;> grind
    show A * (Vs * _) = Vs
    generalize (⟨A.re / A.normSq, -A.im / A.normSq⟩ : Cx) = u at *
    grind
  refine ⟨(r.acRow ω).1 * V2, (r.acRow ω).2 * V2, V2, ?_, ?_⟩
  · have : ((r.acRow ω).1 + .ofRat Z * (r.acRow ω).2) * V2 = Vs := hA
    grind
  · rw [compile_correct, Chain.acRow_exact ω hr hω]; exact ⟨rfl, rfl⟩

/-- **Soundness of the type checker.** -/
theorem check_sound {c : Circuit} {S : Spec} (h : check c S = true) : Meets c S := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨wf, valid⟩, lin⟩, pow⟩, wp, ha⟩, head⟩, gain⟩, vout⟩, zout⟩, zin⟩, -⟩, bands⟩ := h
  have pos := Chain.close_pos wf (Circuit.itvs_pos valid lin)
  have nn := PortTy.source_nn (Z := S.srcZ) wf.2.2.1
  refine ⟨wf, valid, lin, fun h => by simpa [h] using pow, ?_, ?_⟩
  · intro r hr l hl E hE Z hZ
    have hZ0 : 0 ≤ Z := Rat.le_trans wf.2.2.1 hZ.1
    have hrp := hr.pos valid lin wf hl
    have hin := Chain.close_in hr.itvs hl
    generalize Chain.close (α := Rat) r l = r at *
    generalize Chain.close (Circuit.itvs c) S.loadI = C at *
    have ht := PortTy.mem_source hZ
    have hT := Chain.infer_sound hin pos nn ht
    have hw := Chain.wp_sound hin pos nn ht wp
    have hh := Chain.headroom_sound hE hin pos nn ht head
    have ha' : 0 < (Chain.thev r (.source Z)).a := by have := hT.1.1.1; grind
    have hg := PortTy.gain_sound hT.1 ha
    have hz := PortTy.zout_sound hT.1 hT.2 ha
    have hz0 : 0 ≤ (Chain.thev r (.source Z)).zout :=
      Itv.div_nonneg (Chain.thev_ok hrp (Thev.source_ok hZ0) hw).2.1 ha'
    have key : ∀ V1 I1 V2 I2, Driven (.dc S.rails) r E Z V1 I1 V2 I2 ↔
        Driven .dcLinear r E Z V1 I1 V2 I2 := by
      intro V1 I1 V2 I2
      simp only [Driven, compile_correct]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, (Chain.dc_iff_linear hrp (Thev.source_ok hZ0) hw hh
          ((source_eq E Z V1 I1).1 h1) V2 I2).1 h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, (Chain.dc_iff_linear hrp (Thev.source_ok hZ0) hw hh
          ((source_eq E Z V1 I1).1 h1) V2 I2).2 h2⟩
    refine ⟨⟨(Chain.thev r (.source Z)).gain, (Chain.thev r (.source Z)).zout, ?_, ?_, hz0, ?_, ?_⟩,
      fun V1 I1 V2 I2 => (key V1 I1 V2 I2).1, ?_⟩
    · intro x hx; exact Itv.sub_sound (optB_some gain hx) hg
    · intro x hx; exact Itv.sub_sound (optB_some vout hx) (Itv.mem_mul hg hE)
    · intro x hx
      have := optB_some zout hx
      simp only [decide_eq_true_eq] at this
      exact Rat.le_trans hz.2 this
    · intro V2 I2
      simp only [key]
      exact driven_linear hrp hZ0 hw ha' E V2 I2
    · intro x hx V1 I1 V2 hd
      have := optB_some zin hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      have hd := (key _ _ _ _).1 hd
      have hgin := Chain.gin_exact hrp ((Chain.ginB_eq hin).trans this.1.1)
        ((compile_correct _ _ _ _ _ _).1 hd.2)
      exact ⟨_, Chain.gin_nonneg hrp, hgin, Rat.le_trans
        (Rat.mul_le_mul_of_nonneg_right (Chain.ginI_sound hin pos).1.2 this.1.2) this.2⟩
  · intro r hr l hl Z hZ b hb ω hω
    have hrp := hr.pos valid lin wf hl
    have hin := Chain.close_in hr.itvs hl
    generalize Chain.close (α := Rat) r l = r at *
    generalize Chain.close (Circuit.itvs c) S.loadI = C at *
    simp only [List.all_eq_true] at bands
    obtain ⟨W, hW, ok⟩ := Band.okB_sound (bands b hb) hω
    simp only [Band.okOn, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      Bool.not_eq_true'] at ok
    obtain ⟨⟨ok0, ok1⟩, ok2⟩ := ok
    have hs : C.singular = true → 0 < W.lo := fun h => ok0.resolve_left (by simp [h])
    have hsr : Chain.singular r = true → 0 < ω := fun h => by
      have := hs ((Chain.singular_eq hin).symm.trans h)
      have := hW.1
      grind
    have hN := Chain.attenI_sound hin pos hW hs hZ
    have hl := Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_left hN.2 (Itv.mul_self_nonneg b.gain.lo.si)) ok1
    have hu := Rat.le_trans ok2
      (Rat.mul_le_mul_of_nonneg_left hN.1 (Itv.mul_self_nonneg b.gain.hi.si))
    refine ⟨fun Vs V1 I1 V2 hd => ?_, fun Vs => driven_ac_exists hrp hsr ?_ Vs⟩
    · have hv := Cx.normSq_nonneg V2
      have h1 := Rat.mul_le_mul_of_nonneg_right hl hv
      have h2 := Rat.mul_le_mul_of_nonneg_right hu hv
      rw [driven_ac hrp hsr hd]
      constructor <;> grind
    · intro h0; rw [h0] at hu; grind

/-! ## Refuting -/

/-- A part at one end of its tolerance. -/
def Part.atEnd (hi : Bool) (p : Part) : Rat := p.nominal * (if hi then 1 + p.tol else 1 - p.tol)

/-- Assign tolerance ends so that a chain attenuates most (`b = true`) or least. -/
def Stage.corner (f : Bool → α → β) (b : Bool) : Stage α → Stage β
  | .series r => .series (f b r)
  | .shunt r => .shunt (f (!b) r)
  | .shuntC c => .shuntC (f b c)
  | .buffer => .buffer
  | .noninv rf rg => .noninv (f (!b) rf) (f b rg)
  | .inv rin rf => .inv (f b rin) (f (!b) rf)
  | .seriesC c => .seriesC (f (!b) c)
  | .seriesL l => .seriesL (f b l)
  | .shuntL l => .shuntL (f (!b) l)
  | .seriesD d => .seriesD d
  | .shuntD d => .shuntD d
  | .follower q => .follower q
  | .npnInv q rc => .npnInv q (f b rc)
  | .nmosInv m rd => .nmosInv m (f b rd)

def Chain.corner (f : Bool → α → β) (b : Bool) (c : Chain α) : Chain β := c.map (Stage.corner f b)

theorem Part.atEnd_mem {p : Part} (h : p.Valid) (b : Bool) : p.atEnd b ∈ p.itv := by
  have := Rat.mul_nonneg (a := p.nominal) (b := p.tol) (by have := h.1; grind) h.2.1
  simp only [Part.atEnd, Part.itv, Itv.mem_def]
  cases b <;> simp <;> grind

theorem Circuit.corner_realizes : ∀ {c : Circuit}, c.Valid → ∀ b, c.Realizes (c.corner Part.atEnd b)
  | [], _, _ => trivial
  | s :: c, h, b => by
    refine ⟨?_, corner_realizes (c := c) (fun x hx => h x (by simp [hx])) b⟩
    have := h s (by simp)
    cases s <;> simp only [Stage.All, Stage.corner, Stage.Rel] at *
    all_goals first
      | exact trivial
      | exact Part.atEnd_mem this _
      | exact ⟨by simp, Part.atEnd_mem this _⟩
      | exact ⟨Part.atEnd_mem this.1 _, Part.atEnd_mem this.2 _⟩

/-- Can the specification be ruled out, looking only at realizations in `C` (load included), one
source resistance, and the ends of the source voltage range and frequency bands? -/
def refuteAt (C : Chain Itv) (S : Spec) (Z : Rat) : Bool :=
  let T := C.infer (.source (.pt Z))
  let ends (V : Rat) : Bool :=
    (decide (0 < T.a.lo) && !optB S.vout (fun x => !(T.gain.mul (.pt V)).disj x.itv)) ||
    (V != 0 && ((decide (0 < T.a.lo) && !optB S.gain (fun x => !T.gain.disj x.itv)) ||
      !optB S.zinMin (fun x =>
        !(C.ginB && decide (0 ≤ x.si) && decide (1 < C.ginI.lo * x.si)))))
  let band (b : Band) (ω : Rat) : Bool :=
    let N := C.attenI (.pt ω) (.pt Z)
    (!C.singular || decide (0 < ω)) &&
    (decide (1 < b.gain.lo.si * b.gain.lo.si * N.lo) || decide (b.gain.hi.si * b.gain.hi.si * N.hi < 1))
  C.posB && (
    -- the output is an open circuit
    (decide (T.a.hi ≤ 0) && decide (0 < T.z.lo)) ||
    ends S.srcV.lo || ends S.srcV.hi ||
    (decide (0 < T.a.lo) && !optB S.zoutMax (fun x => !decide (x.si < T.zout.lo))) ||
    S.bands.any (fun b => band b b.omega.lo || band b b.omega.hi))

/-- Refute a sketch, given (an enclosure of) its two extreme tolerance corners. -/
def refute (C : Bool → Chain Itv) (S : Spec) : Bool :=
  let load (b : Bool) := (S.loadAt b).map Itv.pt
  !(C true).linear || (S.supply.isNone && !(C true).passive) ||
    refuteAt ((C true).close (load false)) S S.srcZ.hi ||
    refuteAt ((C false).close (load true)) S S.srcZ.lo

theorem not_optB {o : Option α} {p : α → Bool} (h : (!optB o fun x => !p x) = true) :
    ∃ x, o = some x ∧ p x = true := by
  cases o <;> simp_all [optB]

/-- The Thévenin parameters promised by a specification are the ones `thev` computes. -/
theorem port_unique {S : Spec} {r : Chain Rat} (hrp : r.Pos) {E Z : Rat}
    (h : DcOk S r E Z) {g z : Rat}
    (hiff : ∀ V2 I2, (∃ V1 I1, Driven (.dc S.rails) r E Z V1 I1 V2 I2) ↔ V2 = g * E - z * I2) :
    (r.thev (.source Z)).a * (g * E) = (r.thev (.source Z)).g * E ∧
      (r.thev (.source Z)).a * z = (r.thev (.source Z)).z := by
  have at' : ∀ I2, (r.thev (.source Z)).a * (g * E - z * I2) =
      (r.thev (.source Z)).g * E - (r.thev (.source Z)).z * I2 := by
    intro I2
    obtain ⟨V1, I1, hs⟩ := (hiff _ I2).2 rfl
    have hl := h.linear _ _ _ _ hs
    exact Chain.thev_sound hrp ((source_eq E Z V1 I1).1 hl.1) ((compile_correct _ _ _ _ _ _).1 hl.2)
  have h0 := at' 0
  have h1 := at' 1
  constructor <;> grind

theorem port_unique' {S : Spec} {r : Chain Rat} (hrp : r.Pos) {E Z : Rat}
    (h : DcOk S r E Z) {g z : Rat}
    (hiff : ∀ V2 I2, (∃ V1 I1, Driven (.dc S.rails) r E Z V1 I1 V2 I2) ↔ V2 = g * E - z * I2)
    (ha : 0 < (r.thev (.source Z)).a) :
    g * E = (r.thev (.source Z)).gain * E ∧ z = (r.thev (.source Z)).zout := by
  have := port_unique hrp h hiff
  simp only [Thev.gain, Thev.zout]
  constructor <;> grind

theorem refuteAt_sound {c : Circuit} {S : Spec} {r : Chain Rat} {l : Option Rat} {C : Chain Itv}
    {Z : Rat} (hr : c.Realizes r) (hl : S.LoadIs l) (hC : (r.close l).In C) (hZ : Z ∈ S.srcZ)
    (h : refuteAt C S Z = true) : ¬ Meets c S := by
  intro m
  simp only [refuteAt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨pos, h⟩ := h
  have dc := m.dc r hr l hl
  have ac := m.ac r hr l hl
  have hZ0 : 0 ≤ Z := Rat.le_trans m.wf.2.2.1 hZ.1
  have hrp := Chain.pos_of_posB hC pos
  generalize Chain.close (α := Rat) r l = r at *
  have hT := Chain.infer_sound hC pos (PortTy.source_nn (Z := .pt Z) hZ0)
    (PortTy.mem_source (Itv.mem_pt Z))
  have hlo : S.srcV.lo ∈ S.srcV := ⟨Rat.le_refl, m.wf.2.1⟩
  have hhi : S.srcV.hi ∈ S.srcV := ⟨m.wf.2.1, Rat.le_refl⟩
  generalize hTT : Chain.infer C (.source (.pt Z)) = T at *
  have ha : 0 < T.a.lo → 0 < (Chain.thev r (.source Z)).a := fun h => by
    have := hT.1.1.1; grind
  have ends : ∀ V ∈ S.srcV,
      ((0 < T.a.lo ∧ (!optB S.vout fun x => !(T.gain.mul (.pt V)).disj x.itv) = true) ∨
      (V != 0) = true ∧ ((0 < T.a.lo ∧ (!optB S.gain fun x => !T.gain.disj x.itv) = true) ∨
        (!optB S.zinMin fun x =>
          !(C.ginB && decide (0 ≤ x.si) && decide (1 < C.ginI.lo * x.si))) = true)) → False := by
    intro V hV h
    have ok := dc V hV Z hZ
    obtain ⟨g, z, hg, hv, -, hz, hiff⟩ := ok.port
    have hp := fun h => port_unique' hrp ok hiff (ha h)
    rcases h with ⟨h0, h⟩ | ⟨hV0, ⟨h0, h⟩ | h⟩
    · obtain ⟨x, hx, hd⟩ := not_optB h
      have := hv x hx
      rw [(hp h0).1] at this
      exact Itv.disj_sound hd (Itv.mem_mul (PortTy.gain_sound hT.1 h0) (Itv.mem_pt V)) this
    · obtain ⟨x, hx, hd⟩ := not_optB h
      have hV0 : V ≠ 0 := by simpa using hV0
      have : g = (Chain.thev r (.source Z)).gain := by have := (hp h0).1; grind
      have hg := hg x hx
      rw [this] at hg
      exact Itv.disj_sound hd (PortTy.gain_sound hT.1 h0) hg
    · obtain ⟨x, hx, hd⟩ := not_optB h
      have hV0 : V ≠ 0 := by simpa using hV0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      obtain ⟨V1, I1, hs⟩ := (hiff _ 0).2 rfl
      obtain ⟨y, _, hy, h1⟩ := ok.zin x hx V1 I1 _ hs
      have hl := ok.linear _ _ _ _ hs
      have hgin := Chain.gin_exact hrp ((Chain.ginB_eq hC).trans hd.1.1)
        ((compile_correct _ _ _ _ _ _).1 hl.2)
      have hV1 : V1 ≠ 0 := by
        intro h0
        have := hl.1
        rw [hgin, h0] at this
        grind
      have hyg : y = Chain.gin r := by
        have : y * V1 = Chain.gin r * V1 := by rw [← hy, ← hgin]
        generalize Chain.gin r = γ at this
        grind
      rw [hyg] at h1
      have := Rat.mul_le_mul_of_nonneg_right (Chain.ginI_sound hC pos).1.1 hd.1.2
      exact absurd (Rat.le_trans this h1) (Rat.not_le.2 hd.2)
  have band : ∀ b ∈ S.bands, ∀ ω ∈ b.omega, ((!C.singular) = true ∨ 0 < ω) →
      (1 < b.gain.lo.si * b.gain.lo.si * (C.attenI (.pt ω) (.pt Z)).lo ∨
        b.gain.hi.si * b.gain.hi.si * (C.attenI (.pt ω) (.pt Z)).hi < 1) → False := by
    intro b hb ω hω hs h
    obtain ⟨bound, exist⟩ := ac Z hZ b hb ω hω
    obtain ⟨V1, I1, V2, hd⟩ := exist 1
    have hb := bound _ _ _ _ hd
    have hs : C.singular = true → 0 < ω := fun h => hs.resolve_left (by simp [h])
    have ha := driven_ac hrp (fun h => hs ((Chain.singular_eq hC).symm.trans h)) hd
    have h1 : (1 : Cx).normSq = 1 := by simp [Cx.normSq]; grind
    rw [h1] at ha hb
    have hN := Chain.attenI_sound hC pos (Itv.mem_pt ω) hs (Itv.mem_pt Z)
    have hN0 : 0 ≤ Chain.atten r ω Z := Cx.normSq_nonneg _
    have b1 := Rat.mul_le_mul_of_nonneg_right hb.1 hN0
    have b2 := Rat.mul_le_mul_of_nonneg_right hb.2 hN0
    have c1 := Rat.mul_le_mul_of_nonneg_left hN.1 (Itv.mul_self_nonneg b.gain.lo.si)
    have c2 := Rat.mul_le_mul_of_nonneg_left hN.2 (Itv.mul_self_nonneg b.gain.hi.si)
    have e : V2.normSq * Chain.atten r ω Z = 1 := by rw [ha]; grind
    rw [e] at b1 b2
    generalize b.gain.lo.si * b.gain.lo.si = p at *
    generalize b.gain.hi.si * b.gain.hi.si = q at *
    rcases h with h | h <;> grind
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨g, z, -, -, -, -, hiff⟩ := (dc _ hlo Z hZ).port
    have h1 := (port_unique hrp (dc _ hlo Z hZ) hiff).2
    have h2 := hT.1.1
    have h3 := hT.1.2.2
    have h4 := hT.2.1
    simp only [Itv.mem_def] at h2 h3
    have : (Chain.thev r (.source Z)).a = 0 := by grind
    rw [this] at h1
    grind
  · exact ends _ hlo h
  · exact ends _ hhi h
  · obtain ⟨x, hx, hd⟩ := not_optB h.2
    simp only [decide_eq_true_eq] at hd
    have ok := dc _ hlo Z hZ
    obtain ⟨g, z, hg, hv, -, hz, hiff⟩ := ok.port
    have := hz x hx
    rw [(port_unique' hrp ok hiff (ha h.1)).2] at this
    exact absurd (Rat.le_trans (PortTy.zout_sound hT.1 hT.2 h.1).1 this) (Rat.not_le.2 hd)
  · simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨b, hb, h⟩ := h
    have hw := (m.wf.2.2.2.2 b hb).2.1
    rcases h with h | h
    · exact band b hb _ ⟨Rat.le_refl, hw⟩ h.1 h.2
    · exact band b hb _ ⟨hw, Rat.le_refl⟩ h.1 h.2

theorem Chain.passive_eq {P : α → β → Prop} : ∀ {c : Chain α} {C : Chain β}, c.Rel P C →
    c.passive = C.passive
  | [], [], _ => rfl
  | s :: c, S :: C, ⟨h1, h2⟩ => by
    have := passive_eq h2
    simp only [Chain.passive, List.all_cons] at *
    rw [this, Stage.active_eq h1]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem Chain.passive_corner (f : Bool → α → β) (b : Bool) (c : Chain α) :
    (c.corner f b).passive = c.passive := by
  induction c with
  | nil => rfl
  | cons s c ih =>
    simp only [Chain.passive, Chain.corner, List.map_cons, List.all_cons] at *
    rw [ih]; cases s <;> rfl

theorem Chain.linear_eq {P : α → β → Prop} : ∀ {c : Chain α} {C : Chain β}, c.Rel P C →
    c.linear = C.linear
  | [], [], _ => rfl
  | s :: c, S :: C, ⟨h1, h2⟩ => by
    have := linear_eq h2
    simp only [Chain.linear, List.all_cons] at *
    rw [this]
    cases s <;> cases S <;> simp_all [Stage.Rel, Stage.linear]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem Chain.linear_corner (f : Bool → α → β) (b : Bool) (c : Chain α) :
    (c.corner f b).linear = c.linear := by
  induction c with
  | nil => rfl
  | cons s c ih =>
    simp only [Chain.linear, Chain.corner, List.map_cons, List.all_cons] at *
    rw [ih]; cases s <;> rfl

theorem Chain.close_in_pt {r : Chain Rat} {C : Chain Itv} (h : r.In C) (l : Option Rat) :
    (r.close l).In (C.close (l.map .pt)) := by
  cases l with
  | none => exact h
  | some x => exact Chain.Rel.append h ⟨Itv.mem_pt x, trivial⟩

/-- **Soundness of refutation.** If `C` encloses the tolerance corners of `c` and is refuted, then
`c` does not have type `S`. -/
theorem refute_sound {c : Circuit} {S : Spec} {C : Bool → Chain Itv}
    (hC : ∀ b, (c.corner Part.atEnd b).In (C b)) (h : refute C S = true) : ¬ Meets c S := by
  intro m
  simp only [refute, Bool.or_eq_true, Bool.and_eq_true] at h
  have hz := m.wf.2.2.2.1
  rcases h with ((h | h) | h) | h
  · rw [← Chain.linear_eq (hC true), Chain.linear_corner, m.linear] at h
    simp at h
  · have h1 := m.powered (by simpa using h.1)
    rw [← Chain.passive_eq (hC true), Chain.passive_corner, h1] at h
    simp at h
  · exact refuteAt_sound (Circuit.corner_realizes m.valid true) (Spec.loadAt_is m.wf false)
      (Chain.close_in_pt (hC true) _) ⟨hz, Rat.le_refl⟩ h m
  · exact refuteAt_sound (Circuit.corner_realizes m.valid false) (Spec.loadAt_is m.wf true)
      (Chain.close_in_pt (hC false) _) ⟨Rat.le_refl, hz⟩ h m

end ElectroLean
