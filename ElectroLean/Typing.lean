import ElectroLean.Eval
/-!
# Type inference

`infer`, `gin` and `acRow` from `Eval`, run on intervals instead of numbers. Each typing rule is
sound: whatever the actual component values, the exact result lies in the inferred type.

The same rules serve three purposes in this library: checking a design (intervals = tolerances),
refuting a sketch (intervals = everything a hole could be), and composing typed blocks.
-/
namespace ElectroLean

/-- `r` is described by the intervals `c`. -/
abbrev Chain.In (r : Chain Rat) (c : Chain Itv) : Prop := Chain.Rel (fun x (I : Itv) => x ∈ I) r c

namespace Itv
/-- Product of intervals of non-negative numbers. -/
def mulNN (I J : Itv) : Itv := ⟨I.lo * J.lo, I.hi * J.hi⟩
theorem mem_mulNN {I J : Itv} {x y : Rat} (hI : 0 ≤ I.lo) (hJ : 0 ≤ J.lo) (hx : x ∈ I)
    (hy : y ∈ J) : x * y ∈ I.mulNN J :=
  ⟨Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hy.1 hI)
      (Rat.mul_le_mul_of_nonneg_right hx.1 (Rat.le_trans hJ hy.1)),
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hx.2 (Rat.le_trans hJ hy.1))
      (Rat.mul_le_mul_of_nonneg_left hy.2 (Rat.le_trans hI (Rat.le_trans hx.1 hx.2)))⟩
theorem mem_inv {Y : Itv} {y : Rat} (hY : 0 < Y.lo) (hy : y ∈ Y) : 1 / y ∈ (pt 1).quot Y :=
  mem_quot (by simp only [pt]; grind) hY (mem_pt 1) hy
end Itv

/-- Is the stage linear, with positive values? -/
def Stage.posB : Stage Itv → Bool
  | .series r | .shunt r | .shuntC r | .seriesC r | .seriesL r | .shuntL r => 0 < r.lo
  | .buffer => true
  | .noninv a b | .inv a b => 0 < a.lo && 0 < b.lo
  | .seriesD _ | .shuntD _ | .follower _ | .npnInv .. | .nmosInv .. => false

def Chain.posB (c : Chain Itv) : Bool := c.all Stage.posB

theorem Stage.pos_of_posB {s : Stage Rat} {S : Stage Itv} (h : s.Rel (fun x (I : Itv) => x ∈ I) S)
    (hS : S.posB = true) : s.Pos := by
  cases s <;> cases S <;> simp only [Stage.Rel, Stage.posB, Stage.Pos, Itv.mem_def,
    Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at * <;> grind

theorem Chain.pos_of_posB : ∀ {c : Chain Rat} {C : Chain Itv}, c.In C → C.posB = true → c.Pos
  | [], [], _, _ => by intro s hs; simp at hs
  | s :: c, S :: C, ⟨h1, h2⟩, hp => by
    simp only [Chain.posB, List.all_cons, Bool.and_eq_true] at hp
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Stage.pos_of_posB h1 hp.1
    · exact pos_of_posB h2 hp.2 x hx
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

/-! ## Forward: output port types -/

/-- The type of a port that can drive others: a Thévenin source `a * V = g * E - z * I`
(relative to the input voltage `E`), with each coefficient known up to an interval. -/
structure PortTy where
  a : Itv
  g : Itv
  z : Itv
  deriving DecidableEq, Repr

instance : Membership Thev PortTy := ⟨fun T t => t.a ∈ T.a ∧ t.g ∈ T.g ∧ t.z ∈ T.z⟩

/-- The source driving the input: gain 1, resistance in `Z`. -/
def PortTy.source (Z : Itv) : PortTy := ⟨.pt 1, .pt 1, Z⟩
def Thev.source (Z : Rat) : Thev := ⟨1, 1, Z⟩
theorem PortTy.mem_source {z : Rat} {Z : Itv} (h : z ∈ Z) : Thev.source z ∈ PortTy.source Z :=
  ⟨Itv.mem_pt 1, Itv.mem_pt 1, h⟩
theorem Thev.source_ok {z : Rat} (h : 0 ≤ z) : (Thev.source z).Ok := by
  simp only [Thev.source, Thev.Ok]; grind

/-- Open-circuit gain; meaningful if `0 < T.a.lo`. -/
def PortTy.gain (T : PortTy) : Itv := T.g.mul ((Itv.pt 1).quot T.a)
/-- Output resistance; meaningful if `0 < T.a.lo`. -/
def PortTy.zout (T : PortTy) : Itv := T.z.quot T.a

def PortTy.NN (T : PortTy) : Prop := 0 ≤ T.a.lo ∧ 0 ≤ T.z.lo
theorem PortTy.source_nn {Z : Itv} (h : 0 ≤ Z.lo) : (PortTy.source Z).NN :=
  ⟨by simp only [source, Itv.pt]; grind, h⟩

theorem PortTy.gain_sound {t : Thev} {T : PortTy} (h : t ∈ T) (ha : 0 < T.a.lo) :
    t.gain ∈ T.gain := by
  have := Itv.mem_mul h.2.1 (Itv.mem_inv ha h.1)
  have e : t.g / t.a = t.g * (1 / t.a) := by grind
  rw [Thev.gain, e]; exact this

theorem PortTy.zout_sound {t : Thev} {T : PortTy} (h : t ∈ T) (hT : T.NN) (ha : 0 < T.a.lo) :
    t.zout ∈ T.zout := Itv.mem_quot hT.2 ha h.2.2 h.1

def Stage.infer (T : PortTy) : Stage Itv → PortTy
  | .series r => ⟨T.a, T.g, T.z.add (T.a.mulNN r)⟩
  | .shunt r => ⟨T.a.add (T.z.quot r), T.g, T.z⟩
  | .shuntC _ | .seriesL _ => T
  | .shuntL _ => ⟨.pt 1, .pt 0, .pt 0⟩
  | .seriesC _ => ⟨.pt 0, .pt 0, .pt 1⟩
  | .buffer => ⟨T.a, T.g, .pt 0⟩
  | .noninv rf rg => ⟨T.a, T.g.mul ((Itv.pt 1).add (rf.quot rg)), .pt 0⟩
  | .inv rin rf => ⟨(T.a.mulNN rin).add T.z, (T.g.mul rf).neg, .pt 0⟩
  | .seriesD _ | .shuntD _ | .follower _ | .npnInv .. | .nmosInv .. => T

def Chain.infer : Chain Itv → PortTy → PortTy
  | [], T => T
  | s :: c, T => Chain.infer c (s.infer T)

theorem Stage.infer_nn {S : Stage Itv} (hS : S.posB = true) {T : PortTy} (hT : T.NN)
    (hr : ∀ r, S = .shunt r → r.lo ≤ r.hi) : (S.infer T).NN := by
  obtain ⟨h1, h2⟩ := hT
  cases S <;> simp only [Stage.infer, Stage.posB, Itv.add, Itv.mulNN, Itv.quot, Itv.pt,
    PortTy.NN, decide_eq_true_eq, Bool.and_eq_true, Bool.false_eq_true] at *
  case series r => have := Rat.mul_nonneg h1 (Rat.le_of_lt hS); grind
  case shunt r =>
    have := hr r rfl
    have := Itv.div_nonneg (a := T.z.lo) (b := r.hi) h2 (by grind); grind
  case inv a b => have := Rat.mul_nonneg h1 (Rat.le_of_lt hS.1); grind
  all_goals grind

theorem Stage.infer_sound {s : Stage Rat} {S : Stage Itv}
    (h : s.Rel (fun x (I : Itv) => x ∈ I) S) (hS : S.posB = true) {t : Thev} {T : PortTy}
    (hT : T.NN) (ht : t ∈ T) : s.thev t ∈ S.infer T ∧ (S.infer T).NN := by
  refine ⟨?_, Stage.infer_nn hS hT ?_⟩
  · obtain ⟨ha, hg, hz⟩ := ht
    have p1 := Itv.mem_pt 1
    have p0 := Itv.mem_pt 0
    cases s <;> cases S <;> simp only [Stage.Rel, Stage.posB, Bool.and_eq_true,
      decide_eq_true_eq, Bool.false_eq_true] at h hS <;> simp only [Stage.thev, Stage.infer]
    case series.series =>
      exact ⟨ha, hg, Itv.mem_add hz (Itv.mem_mulNN hT.1 (Rat.le_of_lt hS) ha h)⟩
    case shunt.shunt => exact ⟨Itv.mem_add ha (Itv.mem_quot hT.2 hS hz h), hg, hz⟩
    case shuntC.shuntC | seriesL.seriesL => exact ⟨ha, hg, hz⟩
    case shuntL.shuntL => exact ⟨p1, p0, p0⟩
    case seriesC.seriesC => exact ⟨p0, p0, p1⟩
    case buffer.buffer => exact ⟨ha, hg, p0⟩
    case noninv.noninv =>
      exact ⟨ha, Itv.mem_mul hg (Itv.mem_add p1 (Itv.mem_quot (by grind) hS.2 h.1 h.2)), p0⟩
    case inv.inv =>
      exact ⟨Itv.mem_add (Itv.mem_mulNN hT.1 (Rat.le_of_lt hS.1) ha h.1) hz,
        Itv.mem_neg (Itv.mem_mul hg h.2), p0⟩
  · rintro r rfl
    cases s <;> simp only [Stage.Rel, Itv.mem_def] at h
    grind

theorem Chain.infer_sound : ∀ {c : Chain Rat} {C : Chain Itv}, c.In C → C.posB = true →
    ∀ {t : Thev} {T : PortTy}, T.NN → t ∈ T → c.thev t ∈ C.infer T ∧ (C.infer T).NN
  | [], [], _, _, _, _, hT, ht => ⟨ht, hT⟩
  | s :: c, S :: C, ⟨h1, h2⟩, hp, t, T, hT, ht => by
    simp only [Chain.posB, List.all_cons, Bool.and_eq_true] at hp
    have h := Stage.infer_sound h1 hp.1 hT ht
    exact infer_sound h2 hp.2 h.2 h.1
  | [], _ :: _, h, _, _, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _, _, _ => h.elim

/-- DC well-posedness: no shorted ideal source, no floating node. -/
def Stage.wpB (T : PortTy) : Stage Itv → Bool
  | .shuntL _ => 0 < T.z.lo
  | .seriesC _ | .buffer | .noninv .. => 0 < T.a.lo
  | _ => true

def Chain.wpB : Chain Itv → PortTy → Bool
  | [], _ => true
  | s :: c, T => s.wpB T && Chain.wpB c (s.infer T)

theorem Chain.wp_sound : ∀ {c : Chain Rat} {C : Chain Itv}, c.In C → C.posB = true →
    ∀ {t : Thev} {T : PortTy}, T.NN → t ∈ T → C.wpB T = true → Chain.WP c t
  | [], [], _, _, _, _, _, _, _ => trivial
  | s :: c, S :: C, ⟨h1, h2⟩, hp, t, T, hT, ht, hw => by
    simp only [Chain.posB, List.all_cons, Bool.and_eq_true] at hp
    simp only [Chain.wpB, Bool.and_eq_true] at hw
    have h := Stage.infer_sound h1 hp.1 hT ht
    refine ⟨?_, wp_sound h2 hp.2 h.2 h.1 hw.2⟩
    have hw := hw.1
    obtain ⟨ha, -, hz⟩ := ht
    simp only [Itv.mem_def] at ha hz
    cases s <;> cases S <;> simp only [Stage.Rel, Stage.wpB, Stage.WP, decide_eq_true_eq] at * <;>
      grind
  | [], _ :: _, h, _, _, _, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _, _, _, _ => h.elim

/-- Effect check: every op-amp output stays strictly within the rails, for input voltages in `V`. -/
def Chain.headroomB (R V : Itv) : Chain Itv → PortTy → Bool
  | [], _ => true
  | s :: c, T =>
    let T' := s.infer T
    (!s.active || (0 < T'.a.lo && R.lo < (T'.gain.mul V).lo && (T'.gain.mul V).hi < R.hi)) &&
      Chain.headroomB R V c T'

theorem Stage.active_eq {P : α → β → Prop} {s : Stage α} {S : Stage β} (h : s.Rel P S) :
    s.active = S.active := by
  cases s <;> cases S <;> simp_all [Stage.Rel, Stage.active]

theorem Chain.headroom_sound {R V : Itv} {E : Rat} (hE : E ∈ V) :
    ∀ {c : Chain Rat} {C : Chain Itv}, c.In C → C.posB = true → ∀ {t : Thev} {T : PortTy},
    T.NN → t ∈ T → C.headroomB R V T = true → c.Headroom R E t
  | [], [], _, _, _, _, _, _, _ => trivial
  | s :: c, S :: C, ⟨h1, h2⟩, hp, t, T, hT, ht, hh => by
    simp only [Chain.posB, List.all_cons, Bool.and_eq_true] at hp
    simp only [Chain.headroomB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hh
    have ht' := Stage.infer_sound h1 hp.1 hT ht
    refine ⟨fun ha => ?_, headroom_sound hE h2 hp.2 ht'.2 ht'.1 hh.2⟩
    rw [Stage.active_eq h1] at ha
    have hr := hh.1.resolve_left (by simp [ha])
    have hm := Itv.mem_mul (PortTy.gain_sound ht'.1 hr.1.1) hE
    rw [Itv.mem_def] at hm
    generalize (s.thev t).gain * E = x at *
    grind
  | [], _ :: _, h, _, _, _, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _, _, _, _ => h.elim

/-! ## Backward: input conductance -/

def Stage.ginI (G : Itv) : Stage Itv → Itv
  | .series r => ⟨G.lo / (1 + r.hi * G.lo), G.hi / (1 + r.lo * G.hi)⟩
  | .shunt r => G.add ((Itv.pt 1).quot r)
  | .shuntC _ | .seriesL _ => G
  | .inv rin _ => (Itv.pt 1).quot rin
  | _ => .pt 0

def Chain.ginI : Chain Itv → Itv
  | [] => .pt 0
  | s :: c => s.ginI (Chain.ginI c)

theorem Stage.ginI_nonneg {S : Stage Itv} (hS : S.posB = true) {G : Itv} (hG : 0 ≤ G.lo)
    (hr : ∀ r, S = .series r ∨ S = .shunt r ∨ (∃ f, S = .inv r f) → r.lo ≤ r.hi) :
    0 ≤ (S.ginI G).lo := by
  cases S <;> simp only [Stage.ginI, Stage.posB, Itv.add, Itv.pt, Itv.quot, Bool.and_eq_true,
    decide_eq_true_eq, Bool.false_eq_true] at *
  case series r =>
    have := hr r (.inl rfl)
    have := Rat.mul_nonneg (a := r.hi) (b := G.lo) (by grind) hG
    exact Itv.div_nonneg hG (by grind)
  case shunt r =>
    have := hr r (.inr (.inl rfl))
    have := Itv.div_nonneg (a := 1) (b := r.hi) (by grind) (by grind)
    grind
  case inv a b =>
    have := hr a (.inr (.inr ⟨b, rfl⟩))
    exact Itv.div_nonneg (by grind) (by grind)
  all_goals grind

theorem Stage.ginI_sound {s : Stage Rat} {S : Stage Itv}
    (h : s.Rel (fun x (I : Itv) => x ∈ I) S) (hS : S.posB = true) {g : Rat} {G : Itv}
    (hG : 0 ≤ G.lo) (hg : g ∈ G) : s.gin g ∈ S.ginI G ∧ 0 ≤ (S.ginI G).lo := by
  have hn : 0 ≤ (S.ginI G).lo := by
    apply Stage.ginI_nonneg hS hG
    rintro r (rfl | rfl | ⟨f, rfl⟩) <;> cases s <;> simp only [Stage.Rel, Itv.mem_def] at h <;> grind
  refine ⟨?_, hn⟩
  cases s <;> cases S <;> simp only [Stage.Rel, Stage.posB, Bool.and_eq_true,
    decide_eq_true_eq, Bool.false_eq_true] at h hS <;> simp only [Stage.gin, Stage.ginI]
  case series.series r R =>
    simp only [Itv.mem_def] at *
    have p1 := Rat.mul_nonneg (a := R.hi) (b := G.lo) (by grind) hG
    have p2 := Rat.mul_nonneg (a := r) (b := g) (by grind) (by grind)
    have p3 := Rat.mul_nonneg (a := R.lo) (b := G.hi) (by grind) (by grind)
    constructor
    · apply Itv.div_le_div (by grind) (by grind)
      have h1 : r * (g * G.lo) ≤ R.hi * (g * G.lo) :=
        Rat.mul_le_mul_of_nonneg_right h.2 (Rat.mul_nonneg (by grind) hG)
      grind
    · apply Itv.div_le_div (by grind) (by grind)
      have h1 : R.lo * (g * G.hi) ≤ r * (g * G.hi) :=
        Rat.mul_le_mul_of_nonneg_right h.1 (Rat.mul_nonneg (by grind) (by grind))
      grind
  case shunt.shunt =>
    exact Itv.mem_add hg (Itv.mem_quot (by simp only [Itv.pt]; grind) hS (Itv.mem_pt 1) h)
  case shuntC.shuntC | seriesL.seriesL => exact hg
  case buffer.buffer | noninv.noninv | seriesC.seriesC | shuntL.shuntL => exact Itv.mem_pt 0
  case inv.inv =>
    exact Itv.mem_quot (by simp only [Itv.pt]; grind) hS.1 (Itv.mem_pt 1) h.1

theorem Chain.ginI_sound : ∀ {c : Chain Rat} {C : Chain Itv}, c.In C → C.posB = true →
    c.gin ∈ C.ginI ∧ 0 ≤ C.ginI.lo
  | [], [], _, _ => ⟨Itv.mem_pt 0, Rat.le_refl⟩
  | s :: c, S :: C, ⟨h1, h2⟩, hp => by
    simp only [Chain.posB, List.all_cons, Bool.and_eq_true] at hp
    have ih := ginI_sound h2 hp.2
    exact Stage.ginI_sound h1 hp.1 ih.2 ih.1
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

/-! ## Backward: AC response over a band -/

/-- Encloses `-1 / (ω c)`. -/
def Itv.negInv (W C : Itv) : Itv := ((pt 1).quot (W.mulNN C)).neg
theorem Itv.mem_negInv {W C : Itv} {ω c : Rat} (hW : 0 < W.lo) (hC : 0 < C.lo) (hω : ω ∈ W)
    (hc : c ∈ C) : -(1 / (ω * c)) ∈ W.negInv C :=
  mem_neg (mem_inv (Rat.mul_pos hW hC)
    (mem_mulNN (Rat.le_of_lt hW) (Rat.le_of_lt hC) hω hc))

def Stage.acRowI (W : Itv) (p : Box × Box) : Stage Itv → Box × Box
  | .series r => (p.1.add (.smul r p.2), p.2)
  | .shunt r => (p.1, p.2.add (.smul ((Itv.pt 1).quot r) p.1))
  | .shuntC c => (p.1, p.2.add (.jmul (W.mul c) p.1))
  | .seriesC c => (p.1.add (.jmul (W.negInv c) p.2), p.2)
  | .seriesL l => (p.1.add (.jmul (W.mul l) p.2), p.2)
  | .shuntL l => (p.1, p.2.add (.jmul (W.negInv l) p.1))
  | .buffer => (p.1, .ofReal (.pt 0))
  | .noninv rf rg => (.smul (rg.frac rf) p.1, .ofReal (.pt 0))
  | .inv rin rf => (.smul (rin.quot rf).neg p.1, .smul ((Itv.pt 1).quot rf).neg p.1)
  | .seriesD _ | .shuntD _ | .follower _ | .npnInv .. | .nmosInv .. => p

def Chain.acRowI (W : Itv) : Chain Itv → Box × Box
  | [] => (.ofReal (.pt 1), .ofReal (.pt 0))
  | s :: c => s.acRowI W (Chain.acRowI W c)

theorem Stage.acRowI_sound {s : Stage Rat} {S : Stage Itv}
    (h : s.Rel (fun x (I : Itv) => x ∈ I) S) (hS : S.posB = true) {ω : Rat} {W : Itv} (hω : ω ∈ W)
    (hW : S.singular = true → 0 < W.lo)
    {p : Cx × Cx} {P : Box × Box} (hp : p.1 ∈ P.1 ∧ p.2 ∈ P.2) :
    (s.acRow ω p).1 ∈ (S.acRowI W P).1 ∧ (s.acRow ω p).2 ∈ (S.acRowI W P).2 := by
  have h1 : 0 ≤ (Itv.pt 1).lo := by simp only [Itv.pt]; grind
  have z : (0 : Cx) ∈ Box.ofReal (.pt 0) := Box.mem_ofReal (Itv.mem_pt 0)
  cases s <;> cases S <;> simp only [Stage.Rel, Stage.posB, Bool.and_eq_true,
    decide_eq_true_eq, Bool.false_eq_true] at h hS <;>
    simp only [Stage.acRow, Stage.acRowI, jw, jwInv, Stage.singular, forall_const] at *
  case series.series => exact ⟨Box.mem_add hp.1 (Box.mem_smul h hp.2), hp.2⟩
  case shunt.shunt =>
    exact ⟨hp.1, Box.mem_add hp.2 (Box.mem_smul (Itv.mem_quot h1 hS (Itv.mem_pt 1) h) hp.1)⟩
  case shuntC.shuntC => exact ⟨hp.1, Box.mem_add hp.2 (Box.mem_jmul (Itv.mem_mul hω h) hp.1)⟩
  case seriesC.seriesC =>
    exact ⟨Box.mem_add hp.1 (Box.mem_jmul (Itv.mem_negInv hW hS hω h) hp.2), hp.2⟩
  case seriesL.seriesL => exact ⟨Box.mem_add hp.1 (Box.mem_jmul (Itv.mem_mul hω h) hp.2), hp.2⟩
  case shuntL.shuntL =>
    exact ⟨hp.1, Box.mem_add hp.2 (Box.mem_jmul (Itv.mem_negInv hW hS hω h) hp.1)⟩
  case buffer.buffer => exact ⟨hp.1, z⟩
  case noninv.noninv =>
    exact ⟨Box.mem_smul (Itv.mem_frac hS.2 (by grind) h.2 h.1) hp.1, z⟩
  case inv.inv =>
    exact ⟨Box.mem_smul (Itv.mem_neg (Itv.mem_quot (by grind) hS.2 h.1 h.2)) hp.1,
      Box.mem_smul (Itv.mem_neg (Itv.mem_quot h1 hS.2 (Itv.mem_pt 1) h.2)) hp.1⟩

theorem Chain.acRowI_sound {ω : Rat} {W : Itv} (hω : ω ∈ W) : ∀ {c : Chain Rat} {C : Chain Itv},
    c.In C → C.posB = true → (C.singular = true → 0 < W.lo) →
    (c.acRow ω).1 ∈ (C.acRowI W).1 ∧ (c.acRow ω).2 ∈ (C.acRowI W).2
  | [], [], _, _, _ => ⟨Box.mem_ofReal (Itv.mem_pt 1), Box.mem_ofReal (Itv.mem_pt 0)⟩
  | s :: c, S :: C, ⟨h1, h2⟩, hp, hW => by
    simp only [Chain.posB, List.all_cons, Bool.and_eq_true] at hp
    simp only [Chain.singular, List.any_cons, Bool.or_eq_true] at hW
    exact Stage.acRowI_sound h1 hp.1 hω (fun h => hW (.inl h))
      (acRowI_sound hω h2 hp.2 fun h => hW (.inr h))
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

/-- Squared attenuation `|Vs / V2|²` including the source resistance. -/
def Chain.atten (c : Chain Rat) (ω Z : Rat) : Rat :=
  ((c.acRow ω).1 + .ofRat Z * (c.acRow ω).2).normSq
def Chain.attenI (C : Chain Itv) (W Z : Itv) : Itv :=
  let p := C.acRowI W
  (p.1.add (.smul Z p.2)).normSq

theorem Chain.attenI_sound {c : Chain Rat} {C : Chain Itv} (h : c.In C) (hp : C.posB = true)
    {ω Z : Rat} {W Zs : Itv} (hω : ω ∈ W) (hW : C.singular = true → 0 < W.lo) (hZ : Z ∈ Zs) :
    c.atten ω Z ∈ C.attenI W Zs :=
  have := acRowI_sound hω h hp hW
  Box.mem_normSq (Box.mem_add this.1 (Box.mem_smul hZ this.2))

theorem Stage.singular_eq {P : α → β → Prop} {s : Stage α} {S : Stage β} (h : s.Rel P S) :
    s.singular = S.singular := by
  cases s <;> cases S <;> simp_all [Stage.Rel, Stage.singular]

theorem Chain.singular_eq {P : α → β → Prop} : ∀ {c : Chain α} {C : Chain β}, c.Rel P C →
    c.singular = C.singular
  | [], [], _ => rfl
  | s :: c, S :: C, ⟨h1, h2⟩ => by
    have := singular_eq h2
    simp only [Chain.singular, List.any_cons] at *
    rw [this, Stage.singular_eq h1]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem Chain.ginB_eq {P : α → β → Prop} : ∀ {c : Chain α} {C : Chain β}, c.Rel P C →
    c.ginB = C.ginB
  | [], [], _ => rfl
  | s :: c, S :: C, ⟨h1, h2⟩ => by
    have := ginB_eq h2
    cases s <;> cases S <;> simp_all [Stage.Rel, Chain.ginB]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

end ElectroLean
