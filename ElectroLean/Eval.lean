import ElectroLean.Netlist
/-!
# Exact evaluation of realizations

For a chain with known component values, three small functions compute its behaviour exactly,
and are proved equivalent to the relational semantics:

* `thev`: which Thévenin source the output looks like (forward, projective: a capacitor in series
  is an open circuit at DC),
* `gin`: input conductance with open output (backward),
* `acRow`: `V1` and `I1` per unit of `V2` with open output, at frequency `ω` (backward).
-/
namespace ElectroLean

/-- Linear stages with positive component values. Nonlinear devices have no linear type. -/
def Stage.Pos : Stage Rat → Prop
  | .series r | .shunt r | .shuntC r | .seriesC r | .seriesL r | .shuntL r => 0 < r
  | .buffer => True
  | .noninv a b | .inv a b => 0 < a ∧ 0 < b
  | .seriesD _ | .shuntD _ | .follower _ | .npnInv .. | .nmosInv .. => False

def Chain.Pos (c : Chain Rat) : Prop := ∀ s ∈ c, Stage.Pos s

/-- A Thévenin source in projective form, relative to an input voltage `E`: the port relation is
`a * V = g * E - z * I`. The usual form is `a = 1`; `a = 0` is an open circuit. -/
structure Thev where
  a : Rat
  g : Rat
  z : Rat
  deriving DecidableEq, Repr

/-- Open-circuit voltage gain. -/
def Thev.gain (t : Thev) : Rat := t.g / t.a
/-- Output resistance. -/
def Thev.zout (t : Thev) : Rat := t.z / t.a

/-- The relation `a * V = g * E - z * I` is a line with non-negative slope. -/
def Thev.Ok (t : Thev) : Prop := 0 ≤ t.a ∧ 0 ≤ t.z ∧ 0 < t.a + t.z

def Stage.thev (t : Thev) : Stage Rat → Thev
  | .series r => ⟨t.a, t.g, t.z + t.a * r⟩
  | .shunt r => ⟨t.a + t.z / r, t.g, t.z⟩
  | .shuntC _ | .seriesL _ => t
  | .shuntL _ => ⟨1, 0, 0⟩
  | .seriesC _ => ⟨0, 0, 1⟩
  | .buffer => ⟨t.a, t.g, 0⟩
  | .noninv rf rg => ⟨t.a, t.g * (1 + rf / rg), 0⟩
  | .inv rin rf => ⟨t.a * rin + t.z, -(t.g * rf), 0⟩
  | .seriesD _ | .shuntD _ | .follower _ | .npnInv .. | .nmosInv .. => t

def Chain.thev : Chain Rat → Thev → Thev
  | [], t => t
  | s :: c, t => Chain.thev c (s.thev t)

/-- DC well-posedness: an inductor must not short an ideal source, and a node between a capacitor
and a capacitor or an op-amp input must not float. -/
def Stage.WP (t : Thev) : Stage Rat → Prop
  | .shuntL _ => 0 < t.z
  | .seriesC _ | .buffer | .noninv .. => 0 < t.a
  | _ => True

def Chain.WP : Chain Rat → Thev → Prop
  | [], _ => True
  | s :: c, t => s.WP t ∧ Chain.WP c (s.thev t)

theorem Stage.thev_ok {s : Stage Rat} (hs : s.Pos) {t : Thev} (ht : t.Ok) (hw : s.WP t) :
    (s.thev t).Ok := by
  obtain ⟨h1, h2, h3⟩ := ht
  cases s <;> simp only [Stage.thev, Stage.Pos, Stage.WP, Thev.Ok] at *
  case series r => have := Rat.mul_nonneg h1 (Rat.le_of_lt hs); grind
  case shunt r => have := Itv.div_nonneg h2 hs; grind
  case inv rin rf =>
    have := Rat.mul_nonneg h1 (Rat.le_of_lt hs.1)
    refine ⟨by grind, by grind, ?_⟩
    by_cases h : t.a = 0
    · grind
    · have := Rat.mul_pos (a := t.a) (b := rin) (by grind) hs.1; grind
  all_goals grind

theorem Chain.thev_ok : ∀ {c : Chain Rat}, c.Pos → ∀ {t : Thev}, t.Ok → Chain.WP c t →
    (Chain.thev c t).Ok
  | [], _, _, h, _ => h
  | s :: c, hc, t, h, hw => thev_ok (c := c) (t := s.thev t) (fun x hx => hc x (by simp [hx]))
      (Stage.thev_ok (hc s (by simp)) h hw.1) hw.2

/-- Whatever a stage does to a Thévenin source, `thev` describes (even if ill-posed). -/
theorem Stage.thev_sound {s : Stage Rat} (hs : s.Pos) {t : Thev} {E V1 I1 V2 I2 : Rat}
    (h1 : t.a * V1 = t.g * E - t.z * I1) (h : s.den .dcLinear V1 I1 V2 I2) :
    (s.thev t).a * V2 = (s.thev t).g * E - (s.thev t).z * I2 := by
  cases s <;> simp only [Stage.thev, Stage.Pos, Stage.den, Model.dcLinear, id] at *
  case inv rin rf => obtain ⟨Vx, h2, h3, h4⟩ := h; grind
  case noninv rf rg =>
    obtain ⟨h2, Vx, i, h3, h4, h5⟩ := h
    have : i = Vx / rg := by grind
    grind
  all_goals grind

/-- One stage turns a Thévenin source into the Thévenin source computed by `thev`. -/
theorem Stage.thev_exact {s : Stage Rat} (hs : s.Pos) {t : Thev} (ht : t.Ok) (hw : s.WP t)
    (E V2 I2 : Rat) :
    (∃ V1 I1, t.a * V1 = t.g * E - t.z * I1 ∧ s.den .dcLinear V1 I1 V2 I2) ↔
      (s.thev t).a * V2 = (s.thev t).g * E - (s.thev t).z * I2 := by
  refine ⟨fun ⟨V1, I1, h1, h2⟩ => Stage.thev_sound hs h1 h2, fun h => ?_⟩
  have hD := (Stage.thev_ok hs ht hw)
  obtain ⟨h1, h2, h3⟩ := ht
  cases s <;> simp only [Stage.thev, Stage.Pos, Stage.den, Model.dcLinear, id, Stage.WP, Thev.Ok] at *
  case series r => exact ⟨V2 + r * I2, I2, by grind, by grind, rfl⟩
  case shunt r => exact ⟨V2, V2 / r + I2, by grind, rfl, by grind⟩
  case shuntC c => exact ⟨V2, I2, h, rfl, by grind⟩
  case seriesL c => exact ⟨V2, I2, h, by grind, rfl⟩
  case shuntL c => exact ⟨V2, t.g * E / t.z, by grind, rfl, by grind⟩
  case seriesC c => exact ⟨t.g * E / t.a, I2, by grind, by grind, rfl⟩
  case buffer => exact ⟨V2, 0, by grind, rfl, rfl⟩
  case noninv rf rg =>
    refine ⟨t.g * E / t.a, 0, by grind, rfl, t.g * E / t.a, t.g * E / t.a / rg, rfl, ?_, by grind⟩
    have : V2 = t.g * E * (1 + rf / rg) / t.a := by grind
    grind
  case inv rin rf =>
    have hd : t.a * rin + t.z ≠ 0 := by grind
    refine ⟨rin * (t.g * E / (t.a * rin + t.z)), t.g * E / (t.a * rin + t.z), by grind, 0,
      by grind, rfl, ?_⟩
    have : V2 = -(t.g * rf) * E / (t.a * rin + t.z) := by grind
    grind

theorem Chain.thev_sound : ∀ {c : Chain Rat}, c.Pos → ∀ {t : Thev} {E V1 I1 V2 I2 : Rat},
    t.a * V1 = t.g * E - t.z * I1 → c.den .dcLinear V1 I1 V2 I2 →
    (Chain.thev c t).a * V2 = (Chain.thev c t).g * E - (Chain.thev c t).z * I2
  | [], _, _, _, _, _, _, _, h, ⟨h1, h2⟩ => by subst h1 h2; exact h
  | s :: c, hc, t, E, _, _, _, _, h, ⟨_, _, h1, h2⟩ =>
    thev_sound (c := c) (t := s.thev t) (fun x hx => hc x (by simp [hx]))
      (Stage.thev_sound (hc s (by simp)) h h1) h2

theorem Chain.thev_exact : ∀ {c : Chain Rat}, c.Pos → ∀ {t : Thev}, t.Ok → Chain.WP c t →
    ∀ (E V2 I2 : Rat),
    ((∃ V1 I1, t.a * V1 = t.g * E - t.z * I1 ∧ c.den .dcLinear V1 I1 V2 I2) ↔
      (Chain.thev c t).a * V2 = (Chain.thev c t).g * E - (Chain.thev c t).z * I2)
  | [], _, t, _, _, E, V2, I2 => by
    constructor
    · rintro ⟨V1, I1, h, rfl, rfl⟩; exact h
    · intro h; exact ⟨V2, I2, h, rfl, rfl⟩
  | s :: c, hc, t, ht, hw, E, V2, I2 => by
    have hs : s.Pos := hc s (by simp)
    have ih := thev_exact (c := c) (fun x hx => hc x (by simp [hx]))
      (Stage.thev_ok hs ht hw.1) hw.2 E V2 I2
    rw [Chain.thev, ← ih]
    constructor
    · rintro ⟨V1, I1, h1, Vm, Im, h2, h3⟩
      exact ⟨Vm, Im, (Stage.thev_exact hs ht hw.1 E Vm Im).1 ⟨V1, I1, h1, h2⟩, h3⟩
    · rintro ⟨Vm, Im, h2, h3⟩
      obtain ⟨V1, I1, h1, h4⟩ := (Stage.thev_exact hs ht hw.1 E Vm Im).2 h2
      exact ⟨V1, I1, h1, Vm, Im, h4, h3⟩

/-- An op-amp stage whose ideal output lies strictly between the rails does not clip: clipping
and ideal semantics agree. -/
theorem Stage.dc_iff_linear {s : Stage Rat} (hs : s.Pos) {t : Thev} (ht : t.Ok) (hw : s.WP t)
    (E : Rat) (R : Itv)
    (hR : s.active = true → R.lo < (s.thev t).gain * E ∧ (s.thev t).gain * E < R.hi)
    {V1 I1 : Rat} (hsrc : t.a * V1 = t.g * E - t.z * I1) (V2 I2 : Rat) :
    s.den (.dc R) V1 I1 V2 I2 ↔ s.den .dcLinear V1 I1 V2 I2 := by
  have hD := Stage.thev_ok hs ht hw
  obtain ⟨p1, p2, p3⟩ := ht
  cases s <;> simp only [Stage.thev, Stage.Pos, Stage.den, Model.dc, Model.dcLinear, id, Stage.WP,
    Stage.active, forall_const, reduceCtorEq, false_implies, Thev.gain, Thev.Ok] at *
  case buffer =>
    have h : I1 = 0 → V1 = t.g / t.a * E := by grind
    generalize t.g / t.a * E = E' at h hR
    clear hsrc hD
    grind
  case noninv rf rg =>
    obtain ⟨h1, h2⟩ := hR
    have hk : 0 ≤ 1 + rf / rg := by
      have := Itv.div_nonneg (a := rf) (b := rg) (by grind) hs.2; grind
    have e' : I1 = 0 → V1 * (1 + rf / rg) = t.g * (1 + rf / rg) / t.a * E := by
      intro h0
      have : V1 = t.g / t.a * E := by grind
      grind
    generalize t.g * (1 + rf / rg) / t.a * E = E' at *
    constructor
    · rintro ⟨rfl, Vx, i, h3, h4, h5⟩
      have e : V2 = Vx * (1 + rf / rg) := by grind
      have e' := e' rfl
      refine ⟨rfl, Vx, i, ?_, h4, h5⟩
      rcases h3 with h3 | ⟨h3, h6⟩ | ⟨h3, h6⟩
      · exact h3.2.2
      all_goals
        have h7 := Rat.mul_le_mul_of_nonneg_right h6 hk
        rw [← e, e', h3] at h7
        exact absurd h7 (by grind)
    · rintro ⟨rfl, Vx, i, h3, h4, h5⟩
      have e : V2 = Vx * (1 + rf / rg) := by grind
      have e' : V2 = E' := by rw [e, ← h3]; exact e' rfl
      rw [← e'] at h1 h2
      exact ⟨rfl, Vx, i, .inl ⟨by grind, by grind, h3⟩, h4, h5⟩
  case inv rin rf =>
    obtain ⟨h1, h2⟩ := hR
    have hp : 0 < t.a * rin + t.z := by grind
    have hk : 0 ≤ 1 + rf * t.a / (t.a * rin + t.z) := by
      have := Itv.div_nonneg (Rat.mul_nonneg (Rat.le_of_lt hs.2) p1) hp; grind
    have key : ∀ Vx, V1 - Vx = rin * I1 → Vx - V2 = rf * I1 →
        V2 = Vx * (1 + rf * t.a / (t.a * rin + t.z)) + -(t.g * rf) / (t.a * rin + t.z) * E := by
      intro Vx h3 h5
      have hi : I1 = (t.g * E - t.a * Vx) / (t.a * rin + t.z) := by grind
      grind
    generalize -(t.g * rf) / (t.a * rin + t.z) * E = E' at *
    generalize 1 + rf * t.a / (t.a * rin + t.z) = k at *
    constructor
    · rintro ⟨Vx, h3, h4, h5⟩
      have e := key Vx h3 h5
      refine ⟨Vx, h3, ?_, h5⟩
      rcases h4 with h4 | ⟨h4, h6⟩ | ⟨h4, h6⟩
      · exact h4.2.2
      all_goals
        have h7 := Rat.mul_le_mul_of_nonneg_right h6 hk
        generalize Vx * k = a at *
        have h8 : 0 * k = 0 := by grind
        rw [h8] at h7
        exact absurd h7 (by grind)
    · rintro ⟨Vx, h3, h4, h5⟩
      have e := key Vx h3 h5
      have e' : V2 = E' := by rw [e, ← h4]; grind
      rw [← e'] at h1 h2
      exact ⟨Vx, h3, .inl ⟨by grind, by grind, h4⟩, h5⟩

/-- Every op-amp's ideal output is strictly between the rails. -/
def Chain.Headroom (R : Itv) (E : Rat) : Chain Rat → Thev → Prop
  | [], _ => True
  | s :: c, t => (s.active = true → R.lo < (s.thev t).gain * E ∧ (s.thev t).gain * E < R.hi) ∧
      Chain.Headroom R E c (s.thev t)

theorem Chain.dc_iff_linear {R : Itv} {E : Rat} : ∀ {c : Chain Rat}, c.Pos → ∀ {t : Thev},
    t.Ok → Chain.WP c t → c.Headroom R E t →
    ∀ {V1 I1 : Rat}, t.a * V1 = t.g * E - t.z * I1 → ∀ V2 I2,
    (c.den (.dc R) V1 I1 V2 I2 ↔ c.den .dcLinear V1 I1 V2 I2)
  | [], _, _, _, _, _, _, _, _, _, _ => Iff.rfl
  | s :: c, hc, t, ht, hw, ⟨hh, hr⟩, V1, I1, hsrc, V2, I2 => by
    have hs : s.Pos := hc s (by simp)
    have key := Stage.dc_iff_linear hs ht hw.1 E R hh hsrc
    have ih := fun {V I} => dc_iff_linear (c := c) (fun x hx => hc x (by simp [hx]))
      (Stage.thev_ok hs ht hw.1) hw.2 hr (V1 := V) (I1 := I)
    constructor
    · rintro ⟨Vm, Im, h1, h2⟩
      have h1' := (key Vm Im).1 h1
      exact ⟨Vm, Im, h1', (ih (Stage.thev_sound hs hsrc h1') V2 I2).1 h2⟩
    · rintro ⟨Vm, Im, h1, h2⟩
      exact ⟨Vm, Im, (key Vm Im).2 h1, (ih (Stage.thev_sound hs hsrc h1) V2 I2).2 h2⟩

/-! ## Input conductance -/

def Stage.gin (g : Rat) : Stage Rat → Rat
  | .series r => g / (1 + r * g)
  | .shunt r => g + 1 / r
  | .shuntC _ | .seriesL _ => g
  | .inv rin _ => 1 / rin
  | _ => 0

def Chain.gin : Chain Rat → Rat
  | [] => 0
  | s :: c => s.gin (Chain.gin c)

/-- Is the DC input conductance finite? It is not if an inductor to ground is reached before a
stage that isolates the input from what follows. -/
def Chain.ginB : Chain α → Bool
  | [] => true
  | s :: c => match s with
    | .seriesC _ | .buffer | .noninv .. | .inv .. => true
    | .series _ | .shunt _ | .shuntC _ | .seriesL _ => Chain.ginB c
    | _ => false

theorem Stage.gin_nonneg {s : Stage Rat} (hs : s.Pos) {g : Rat} (hg : 0 ≤ g) : 0 ≤ s.gin g := by
  cases s <;> simp only [Stage.gin, Stage.Pos] at *
  case series r =>
    have := Rat.mul_nonneg (a := r) (b := g) (by grind) hg
    exact Itv.div_nonneg hg (by grind)
  case shunt r => have := Itv.div_nonneg (a := 1) (b := r) (by grind) hs; grind
  case inv a b => exact Itv.div_nonneg (by grind) hs.1
  all_goals grind

theorem Chain.gin_nonneg : ∀ {c : Chain Rat}, c.Pos → 0 ≤ c.gin
  | [], _ => Rat.le_refl
  | s :: _, hc => Stage.gin_nonneg (hc s (by simp)) (gin_nonneg fun x hx => hc x (by simp [hx]))

theorem Chain.gin_exact : ∀ {c : Chain Rat}, c.Pos → c.ginB = true → ∀ {V1 I1 V2 : Rat},
    c.den .dcLinear V1 I1 V2 0 → I1 = c.gin * V1
  | [], _, _, V1, I1, V2, ⟨_, h⟩ => by simp only [Chain.gin]; grind
  | s :: c, hc, hb, V1, I1, V2, ⟨Vm, Im, h1, h2⟩ => by
    have hs : s.Pos := hc s (by simp)
    have hc' : Chain.Pos c := fun x hx => hc x (by simp [hx])
    have ih := fun hb => gin_exact hc' hb h2
    have hg := gin_nonneg hc'
    cases s <;> simp only [Chain.gin, Stage.gin, Stage.Pos, Stage.den, Model.dcLinear, id,
      Chain.ginB, Bool.false_eq_true] at *
    case series r =>
      have ih := ih hb
      have := Rat.mul_nonneg (a := r) (b := Chain.gin c) (by grind) hg
      have : 1 + r * Chain.gin c ≠ 0 := by grind
      grind
    all_goals grind

/-! ## AC -/

/-- `j ω c`. -/
def jw (ω c : Rat) : Cx := ⟨0, ω * c⟩
/-- `1 / (j ω c)`. -/
def jwInv (ω c : Rat) : Cx := ⟨0, -(1 / (ω * c))⟩

theorem jwInv_mul {ω c : Rat} (h : ω * c ≠ 0) : jwInv ω c * jw ω c = 1 := by
  simp only [jwInv, jw]
  generalize ω * c = x at *
  ext <;> simp <;> grind

/-- `(V1, I1)` per unit of `V2`, given the same for the rest of the chain. -/
def Stage.acRow (ω : Rat) (p : Cx × Cx) : Stage Rat → Cx × Cx
  | .series r => (p.1 + .ofRat r * p.2, p.2)
  | .shunt r => (p.1, p.2 + .ofRat (1 / r) * p.1)
  | .shuntC c => (p.1, p.2 + jw ω c * p.1)
  | .seriesC c => (p.1 + jwInv ω c * p.2, p.2)
  | .seriesL l => (p.1 + jw ω l * p.2, p.2)
  | .shuntL l => (p.1, p.2 + jwInv ω l * p.1)
  | .buffer => (p.1, 0)
  | .noninv rf rg => (.ofRat (rg / (rg + rf)) * p.1, 0)
  | .inv rin rf => (.ofRat (-(rin / rf)) * p.1, .ofRat (-(1 / rf)) * p.1)
  | .seriesD _ | .shuntD _ | .follower _ | .npnInv .. | .nmosInv .. => p

def Chain.acRow (ω : Rat) : Chain Rat → Cx × Cx
  | [] => (1, 0)
  | s :: c => s.acRow ω (Chain.acRow ω c)

/-- Stages whose AC behaviour is singular at `ω = 0`. -/
def Stage.singular : Stage α → Bool
  | .seriesC _ | .shuntL _ => true
  | _ => false
def Chain.singular (c : Chain α) : Bool := c.any Stage.singular

theorem Cx.ofRat_mul (a b : Rat) : Cx.ofRat (a * b) = .ofRat a * .ofRat b := by
  ext <;> simp [Cx.ofRat] <;> grind
theorem Cx.ofRat_add (a b : Rat) : Cx.ofRat (a + b) = .ofRat a + .ofRat b := by
  ext <;> simp [Cx.ofRat] <;> grind
theorem Cx.ofRat_neg (a : Rat) : Cx.ofRat (-a) = -.ofRat a := by
  ext <;> simp [Cx.ofRat]
theorem Cx.ofRat_inv {r : Rat} (h : r ≠ 0) : Cx.ofRat (1 / r) * .ofRat r = 1 := by
  rw [← Cx.ofRat_mul]; have : 1 / r * r = 1 := by grind
  rw [this]; rfl

theorem Stage.acRow_exact {s : Stage Rat} (hs : s.Pos) (ω : Rat) (hω : s.singular = true → 0 < ω)
    (p : Cx × Cx) (V1 I1 V2 : Cx) :
    (∃ Vm Im, s.den (.ac ω) V1 I1 Vm Im ∧ Vm = p.1 * V2 ∧ Im = p.2 * V2) ↔
      V1 = (s.acRow ω p).1 * V2 ∧ I1 = (s.acRow ω p).2 * V2 := by
  cases s <;> simp only [Stage.acRow, Stage.Pos, Stage.den, Model.ac, ← jw.eq_1, Stage.singular,
    forall_const] at *
  case series r =>
    constructor
    · rintro ⟨_, _, h, rfl, rfl⟩; grind
    · rintro ⟨h1, h2⟩; exact ⟨_, _, ⟨by grind, by grind⟩, rfl, rfl⟩
  case shunt r =>
    have e := Cx.ofRat_inv (r := r) (by grind)
    generalize Cx.ofRat (1 / r) = y at *
    generalize Cx.ofRat r = x at *
    constructor
    · rintro ⟨_, _, h, rfl, rfl⟩; grind
    · rintro ⟨h1, h2⟩; exact ⟨_, _, ⟨by grind, by grind⟩, rfl, rfl⟩
  case shuntC c =>
    constructor
    · rintro ⟨_, _, h, rfl, rfl⟩; grind
    · rintro ⟨h1, h2⟩; exact ⟨_, _, ⟨by grind, by grind⟩, rfl, rfl⟩
  case seriesL c =>
    constructor
    · rintro ⟨_, _, h, rfl, rfl⟩; grind
    · rintro ⟨h1, h2⟩; exact ⟨_, _, ⟨by grind, by grind⟩, rfl, rfl⟩
  case seriesC c =>
    have e := jwInv_mul (ω := ω) (c := c) (by have := Rat.mul_pos hω hs; grind)
    generalize jwInv ω c = y at *
    generalize jw ω c = x at *
    constructor
    · rintro ⟨_, _, h, rfl, rfl⟩; grind
    · rintro ⟨h1, h2⟩; exact ⟨_, _, ⟨by grind, by grind⟩, rfl, rfl⟩
  case shuntL c =>
    have e := jwInv_mul (ω := ω) (c := c) (by have := Rat.mul_pos hω hs; grind)
    generalize jwInv ω c = y at *
    generalize jw ω c = x at *
    constructor
    · rintro ⟨_, _, h, rfl, rfl⟩; grind
    · rintro ⟨h1, h2⟩; exact ⟨_, _, ⟨by grind, by grind⟩, rfl, rfl⟩
  case buffer =>
    constructor
    · rintro ⟨_, _, h, rfl, rfl⟩; grind
    · rintro ⟨h1, h2⟩; exact ⟨_, _, ⟨by grind, by grind⟩, rfl, rfl⟩
  case noninv rf rg =>
    have e := Cx.ofRat_inv (r := rg + rf) (by grind)
    have e1 : Cx.ofRat (rg / (rg + rf)) = .ofRat (1 / (rg + rf)) * .ofRat rg := by
      rw [← Cx.ofRat_mul]; congr 1; grind
    rw [Cx.ofRat_add] at e
    rw [e1]
    generalize Cx.ofRat (1 / (rg + rf)) = y at *
    generalize Cx.ofRat rg = x at *
    generalize Cx.ofRat rf = w at *
    constructor
    · rintro ⟨_, _, ⟨rfl, Vx, i, rfl, h1, h2⟩, h3, rfl⟩
      have : i = y * (p.1 * V2) := by grind
      grind
    · rintro ⟨h1, h2⟩
      exact ⟨_, _, ⟨by grind, V1, y * (p.1 * V2), rfl, by grind, by grind⟩, rfl, rfl⟩
  case inv rin rf =>
    have e := Cx.ofRat_inv (r := rf) (by grind)
    have e1 : Cx.ofRat (-(rin / rf)) = -(.ofRat (1 / rf) * .ofRat rin) := by
      rw [← Cx.ofRat_mul, ← Cx.ofRat_neg]; congr 1; grind
    rw [e1, Cx.ofRat_neg]
    generalize Cx.ofRat (1 / rf) = y at *
    generalize Cx.ofRat rin = x at *
    generalize Cx.ofRat rf = w at *
    constructor
    · rintro ⟨_, _, ⟨Vx, h0, rfl, h1⟩, h3, rfl⟩
      have : I1 = -(y * (p.1 * V2)) := by grind
      grind
    · rintro ⟨h1, h2⟩
      exact ⟨_, _, ⟨0, by grind, rfl, by grind⟩, rfl, rfl⟩

theorem Chain.acRow_exact (ω : Rat) : ∀ {c : Chain Rat}, c.Pos → (c.singular = true → 0 < ω) →
    ∀ (V1 I1 V2 : Cx),
    (c.den (.ac ω) V1 I1 V2 0 ↔ V1 = (c.acRow ω).1 * V2 ∧ I1 = (c.acRow ω).2 * V2)
  | [], _, _, V1, I1, V2 => by
    simp only [Chain.den, Chain.acRow]; constructor <;> (rintro ⟨h1, h2⟩; constructor <;> grind)
  | s :: c, hc, hω, V1, I1, V2 => by
    have hs : s.Pos := hc s (by simp)
    simp only [Chain.singular, List.any_cons, Bool.or_eq_true] at hω
    have ih := acRow_exact ω (c := c) (fun x hx => hc x (by simp [hx])) fun h => hω (.inr h)
    rw [Chain.acRow, ← Stage.acRow_exact hs ω fun h => hω (.inl h)]
    simp only [Chain.den, ih]

end ElectroLean
