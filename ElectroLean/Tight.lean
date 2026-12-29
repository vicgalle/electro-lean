import ElectroLean.Corners
/-!
# A type checker that is tight on filters

`checkTight c S = true → Meets c S`, like `check`, but frequency masks of passive circuits are
checked with the corner analysis of `Corners`. Meant for ladders whose tolerances use up most of the
mask, which `check` cannot decide at any bisection depth.
-/
namespace ElectroLean

/-- `|Steps.mult|²`, packed. -/
def Steps.sq (S Y : Nat) : List Step → Nat
  | [] => 1
  | s :: ss =>
    let d := s.den * s.den
    (match s.kind with
      | .const => d
      | .up => d * (S * S)
      | .down => d * (S * Y)) * Steps.sq S Y ss

theorem Steps.mult_pos {σ υ : Rat} (hσ : 0 < σ) : ∀ {ss : List Step}, (∀ s ∈ ss, 0 < s.den) →
    (∀ s ∈ ss, s.kind = .down → υ ≠ 0) → 0 < (Steps.mult σ υ ss).normSq
  | [], _, _ => by simp only [Steps.mult, Cx.normSq, Cx.one_re, Cx.one_im]; grind
  | s :: ss, hd, hυ => by
    rw [Steps.mult, Cx.normSq_mul]
    apply Rat.mul_pos _ (mult_pos hσ (fun t ht => hd t (by simp [ht])) (fun t ht => hυ t (by simp [ht])))
    have h1 := Rat.natCast_pos.2 (hd s (by simp))
    have h2 := Rat.mul_pos h1 h1
    have h3 := Rat.mul_pos h2 (Rat.mul_pos hσ hσ)
    unfold Step.mult
    cases h : s.kind
    · simp only [Cx.normSq, Cx.ofRat]; grind
    · simp only [Cx.normSq, Cx.ofRat]; grind
    · have h4 := Itv.mul_self_nonneg υ
      have h5 : υ * υ ≠ 0 := by have := hυ s (by simp) h; grind
      have h6 := Rat.mul_pos h3 (b := υ * υ) (by grind)
      simp only [Cx.normSq, Cx.ofRat, Cx.mul_re, Cx.mul_im]; grind

theorem Steps.sq_rep {X : Nat} {τ υ : Rat} {K S Y : Nat} {σ : Rat}
    (G : Grid X τ υ K S Y σ) : ∀ ss : List Step,
    Rep X τ (Steps.size K ss * Steps.size K ss) (Steps.sq S Y ss) (Steps.mult σ υ ss).normSq
  | [] => by
    have h : (Steps.mult σ υ []).normSq = ((1 : Nat) : Rat) := by
      simp only [Steps.mult, Cx.normSq, Cx.one_re, Cx.one_im]; grind
    rw [h]; exact Rep.nat 1
  | s :: ss => by
    have hd := (Rep.nat (X := X) (τ := τ) s.den).mul (.nat s.den)
    have e : s.den ≤ s.den + s.lo + s.hi := by omega
    have b1 : s.den * s.den * (K * K) ≤ s.size K * s.size K := by
      rw [show s.den * s.den * (K * K) = (s.den * K) * (s.den * K) by grind]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ e) (Nat.mul_le_mul_right _ e)
    have b2 : s.den * s.den ≤ s.den * s.den * (K * K) :=
      Nat.le_mul_of_pos_right _ (Nat.mul_pos G.one G.one)
    have key : Rep X τ (s.size K * s.size K) ((match s.kind with
        | .const => s.den * s.den
        | .up => s.den * s.den * (S * S)
        | .down => s.den * s.den * (S * Y) : Nat) : Int) (s.mult σ υ).normSq := by
      unfold Step.mult
      cases s.kind <;> simp only [Int.natCast_mul]
      · have h : (Cx.ofRat s.den).normSq = s.den * s.den := by
          simp only [Cx.normSq, Cx.ofRat]; grind
        rw [h]; exact hd.mono (Nat.le_trans b2 b1)
      · have h : (Cx.ofRat (s.den * σ)).normSq = s.den * s.den * (σ * σ) := by
          simp only [Cx.normSq, Cx.ofRat]; grind
        rw [h]; exact (hd.mul (G.S.mul G.S)).mono b1
      · have h : (Cx.ofRat s.den * ⟨0, σ * υ⟩).normSq = s.den * s.den * (σ * (σ * (υ * υ))) := by
          simp only [Cx.normSq, Cx.ofRat, Cx.mul_re, Cx.mul_im]; grind
        rw [h]; exact (hd.mul (G.S.mul G.Y)).mono b1
    have := key.mul (sq_rep G ss)
    rw [← Cx.normSq_mul, ← Int.natCast_mul] at this
    refine this.mono (Nat.le_of_eq ?_)
    simp only [Steps.size]; grind

/-! ## Bands

Frequencies are normalized to `υ ≤ 1`, and `υ²` is given in units of `2⁻²⁰`: a band is a pair of
natural numbers `p < q` and contains `p ≤ 2²⁰ υ² < q`. -/

def unit : Nat := 1048576

def gridS (X : Nat) : Nat := unit + unit * X
def gridY (X p q : Nat) : Nat := p + q * X
def gridK (p q : Nat) : Nat := unit + unit + p + q

theorem grid {p q : Nat} {υ : Rat} (h1 : p ≤ unit * (υ * υ)) (h2 : unit * (υ * υ) < q) :
    ∃ τ σ : Rat, 0 ≤ τ ∧ ∀ X, Grid X τ υ (gridK p q) (gridS X) (gridY X p q) σ := by
  have hd : 0 < q - unit * (υ * υ) := by grind
  have hu : (0 : Rat) < unit := by decide +kernel
  have hτ := Itv.div_nonneg (a := unit * (υ * υ) - p) (b := q - unit * (υ * υ)) (by grind) hd
  refine ⟨(unit * (υ * υ) - p) / (q - unit * (υ * υ)),
    unit * (1 + (unit * (υ * υ) - p) / (q - unit * (υ * υ))), hτ, fun X => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact Rat.mul_pos hu (by grind)
  · unfold gridK unit; omega
  · have := Rep.line (X := X) (τ := (unit * (υ * υ) - p) / (q - unit * (υ * υ))) unit unit
    have e : unit * (1 + (unit * (υ * υ) - p) / (q - unit * (υ * υ))) =
        unit + unit * ((unit * (υ * υ) - p) / (q - unit * (υ * υ))) := by grind
    rw [e]
    exact this.mono (by unfold gridK; omega)
  · have := Rep.line (X := X) (τ := (unit * (υ * υ) - p) / (q - unit * (υ * υ))) p q
    have e : unit * (1 + (unit * (υ * υ) - p) / (q - unit * (υ * υ))) * (υ * υ) =
        p + q * ((unit * (υ * υ) - p) / (q - unit * (υ * υ))) := by grind
    rw [e]
    exact this.mono (by unfold gridK; omega)

theorem CornerFits.den_pos : ∀ {as : List (CornerArm Rat)} {ss : List Step}, CornerFits as ss → ∀ s ∈ ss, 0 < s.den
  | [], [], _, _, hs => by simp at hs
  | a :: as, s :: ss, ⟨h1, h2⟩, t, ht => by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h1.2.2.1
    · exact den_pos h2 t ht
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

/-- `walk_sound` for a circuit driven at its first arm. -/
theorem walk_start {Q : Cx → Prop} (hQ : Cvx Q) {X : Nat} {τ υ : Rat} {K S Y : Nat} {σ : Rat}
    (G : Grid X τ υ K S Y σ) {leaf : Pk → Bool} {as : List (CornerArm Rat)} {ss : List Step}
    (hf : CornerFits as ss) (hυ : ∀ s ∈ ss, s.kind = .down → υ ≠ 0)
    (hl : ∀ q D, leaf q = true → q.Is X τ υ (Steps.size K ss) (Steps.mult σ υ ss * D) → Q D)
    (h : walk S Y leaf ss ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ = true) : Q (Arms.row υ as).1 := by
  have e : ∀ p : Cx × Cx, pair (1, 0) p = p.1 := by intro p; simp only [pair]; grind
  have h0 : Rep X τ 1 0 0 := (Rep.nat 0).mono (by decide)
  rw [← e]
  refine walk_sound hQ G hf hυ (B := 1) (c := 1) (fun q D hq he => hl q D hq ?_) ?_ ?_ h
  · have e1 : (1 : Cx) * Steps.mult σ υ ss * D = Steps.mult σ υ ss * D := by grind
    rwa [e1, Nat.mul_one] at he
  · have e1 : (1 : Cx) * 1 = 1 := by grind
    rw [e1]; exact ⟨Rep.nat 1, 0, h0, by simp only [Cx.one_im]; grind⟩
  · have e1 : (1 : Cx) * 0 = 0 := by grind
    rw [e1]; exact ⟨h0, 0, h0, by simp only [Cx.zero_im]; grind⟩

/-- `|a - b|`. -/
def dist (a b : Nat) : Nat := (a - b) + (b - a)

theorem dist_sq (a b : Nat) : ((dist a b ^ 2 : Nat) : Int) = (a - b) * (a - b) := by
  rw [Nat.pow_two, Int.natCast_mul]
  rcases Nat.le_total a b with h | h
  · rw [show (dist a b : Int) = b - a by unfold dist; omega]; grind
  · rw [show (dist a b : Int) = a - b by unfold dist; omega]

theorem natAbs_sq (a : Int) : ((a.natAbs * a.natAbs : Nat) : Rat) = a * a := by
  rw [← Rat.intCast_natCast, Int.natAbs_mul_self, Rat.intCast_mul]

/-- Number of digits that hold every polynomial below. -/
def Steps.digits (ss : List Step) : Nat := 2 * ss.length + 3

/-- How often a band is halved before giving up. -/
def tightDepth : Nat := 7

/-! ## Lower bounds on the gain -/

/-- Is the attenuation at most `1 / g` at every corner, for the band `[p, q)`? -/
def floorAt (g : Rat) (ss : List Step) (p q : Nat) : Bool :=
  let K := gridK p q
  let b := Steps.size K ss * Steps.size K ss
  let n₂ := g.num.natAbs * g.num.natAbs
  let d₂ := g.den * g.den
  let k := Nat.log2 (d₂ * (b * K) + n₂ * (K * b + K * b)) + 1
  let X := 2 ^ (k + 1)
  let S := gridS X
  let Y := gridY X p q
  let top := d₂ * (Steps.sq S Y ss * S)
  let n := Steps.digits ss
  walk S Y (fun D => signsOk k n top (n₂ * (S * dist D.a D.b ^ 2 + Y * dist D.c D.d ^ 2))) ss
    ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩

def floorOk (g : Rat) (ss : List Step) : Nat → Nat → Nat → Bool
  | 0, p, q => floorAt g ss p q
  | n + 1, p, q => floorAt g ss p q ||
      (floorOk g ss n p ((p + q) / 2) && floorOk g ss n ((p + q) / 2) q)

theorem floorAt_sound {g : Rat} {as : List (CornerArm Rat)} {ss : List Step} {p q : Nat} {υ : Rat}
    (hf : CornerFits as ss) (hυ : ∀ s ∈ ss, s.kind = .down → υ ≠ 0) (h1 : p ≤ unit * (υ * υ))
    (h2 : unit * (υ * υ) < q) (h : floorAt g ss p q = true) :
    g * g * (Arms.row υ as).1.normSq ≤ 1 := by
  by_cases hg : g = 0
  · subst hg; grind
  · have hg' : 0 < g * g := by
      have := Itv.mul_self_nonneg g
      have : g * g ≠ 0 := by grind
      grind
    obtain ⟨τ, σ, hτ, G⟩ := grid h1 h2
    simp only [floorAt] at h
    generalize hk : Nat.log2 _ + 1 = k at *
    have hk := hk ▸ Nat.lt_log2_self
    have G := G (2 ^ (k + 1))
    have key : (Arms.row υ as).1.normSq ≤ 1 / (g * g) := by
      refine walk_start (cvx_disc _) G hf hυ (fun D w hq he => ?_) h
      obtain ⟨r1, i, r2, r3⟩ := he
      have r := ((Rep.nat (g.den * g.den)).mul ((Steps.sq_rep G ss).mul G.S)).sub
        ((Rep.nat (g.num.natAbs * g.num.natAbs)).mul ((G.S.mul (r1.mul r1)).add (G.Y.mul (r2.mul r2))))
      simp only [Pk.re, Pk.im, ← dist_sq, ← Int.natCast_mul, ← Int.natCast_add] at r
      have r := r.nonneg hk hτ hq
      have hpos := Steps.mult_pos G.pos hf.den_pos hυ
      have hN := Cx.normSq_mul (Steps.mult σ υ ss) w
      simp only [Cx.normSq] at hN
      rw [r3] at hN
      have hd : (0 : Rat) < g.den := by exact_mod_cast g.den_pos
      simp only [natAbs_sq] at r
      simp only [Rat.natCast_mul, num_eq] at r
      change _ = (Steps.mult σ υ ss).normSq * w.normSq at hN
      generalize (Steps.mult σ υ ss).normSq = m at *
      generalize (g.den : Rat) = d at *
      generalize w.normSq = N at *
      have h2 := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hd hd) hpos) G.pos
      generalize (Steps.mult σ υ ss * w).re = x at *
      have h3 : 0 ≤ (d * d * m * σ) * (1 - g * g * N) := by
        have e : σ * (x * x) + σ * (υ * υ) * (i * i) = σ * (m * N) := by rw [← hN]; grind
        rw [e] at r
        clear h hk hq r1 r2 G
        grind
      apply Rat.not_lt.1
      intro h4
      have h5 := Rat.mul_pos h2 (b := g * g * N - 1) (by
        have := Rat.mul_pos hg' (b := N - 1 / (g * g)) (by grind)
        grind)
      grind
    have := Rat.mul_le_mul_of_nonneg_left key (Rat.le_of_lt hg')
    grind

theorem floorOk_sound {g : Rat} {as : List (CornerArm Rat)} {ss : List Step} {υ : Rat} (hf : CornerFits as ss)
    (hυ : ∀ s ∈ ss, s.kind = .down → υ ≠ 0) : ∀ {n p q : Nat}, p ≤ unit * (υ * υ) →
    unit * (υ * υ) < q → floorOk g ss n p q = true → g * g * (Arms.row υ as).1.normSq ≤ 1
  | 0, _, _, h1, h2, h => floorAt_sound hf hυ h1 h2 h
  | n + 1, p, q, h1, h2, h => by
    simp only [floorOk, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h3, h4⟩
    · exact floorAt_sound hf hυ h1 h2 h
    · generalize (p + q) / 2 = m at *
      by_cases hm : unit * (υ * υ) < m
      · exact floorOk_sound hf hυ h1 hm h3
      · exact floorOk_sound hf hυ (Rat.not_lt.1 hm) h2 h4

/-! ## Upper bounds on the gain

For every frequency there has to be a half-plane that contains the attenuation at all corners and
keeps its distance from the origin. In a narrow band one direction `(U, υ V)` does. The distance it
has to keep is a square root; a straight line `t₀ + t₁ υ²` above that root replaces it. -/

structure Half where
  U : Int
  V : Int
  t₀ : Nat
  t₁ : Nat
  deriving Repr

/-- Number of reactive arms. -/
def Steps.order (ss : List Step) : Nat := ss.countP (·.kind != .const)

/-- Does `H` bound the attenuation from below by `1 / g`, for the band `[p, q)`? -/
def Half.ok (g : Rat) (ss : List Step) (p q : Nat) (H : Half) : Bool :=
  let K := gridK p q
  let b := Steps.size K ss
  let n₂ := g.num.natAbs * g.num.natAbs
  let d₂ := g.den * g.den
  let r := Steps.order ss
  let U₂ := H.U.natAbs * H.U.natAbs
  let V₂ := H.V.natAbs * H.V.natAbs
  let bt := K ^ r * (H.t₀ * K + H.t₁ * K)
  let k := Nat.log2 ((H.U.natAbs * K * b + H.V.natAbs * K * b + bt) +
    (n₂ * (bt * bt) + d₂ * (b * b * ((U₂ * K + V₂ * K) * K)))) + 1
  let X := 2 ^ (k + 1)
  let S := gridS X
  let Y := gridY X p q
  let T := S ^ r * (H.t₀ * S + H.t₁ * Y)
  let n := Steps.digits ss + 2
  -- positive and negative parts
  let U := H.U.toNat * S
  let U' := (-H.U).toNat * S
  let V := H.V.toNat * Y
  let V' := (-H.V).toNat * Y
  (H.U != 0 || (H.V != 0 && decide (0 < p))) &&
  signsOk k n (n₂ * (T * T)) (d₂ * (Steps.sq S Y ss * ((U₂ * S + V₂ * Y) * S))) &&
  walk S Y (fun D => signsOk k n (U * D.a + U' * D.b + (V * D.c + V' * D.d))
    (U * D.b + U' * D.a + (V * D.d + V' * D.c) + T)) ss ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩

theorem Rep.pow {X : Nat} {τ : Rat} {B : Nat} {n : Int} {r : Rat} (h : Rep X τ B n r) :
    ∀ e : Nat, Rep X τ (B ^ e) (n ^ e) (r ^ e)
  | 0 => by
    have : r ^ 0 = ((1 : Nat) : Rat) := Rat.pow_zero r
    rw [this, Int.pow_zero, Nat.pow_zero]; exact Rep.nat 1
  | e + 1 => by rw [Nat.pow_succ, Int.pow_succ, Rat.pow_succ]; exact (h.pow e).mul h

theorem Rep.int (a : Int) : Rep X τ a.natAbs a (a : Rat) :=
  ⟨[a], by simp only [ev]; grind, by simp only [ev]; grind, by simp only [Poly.norm]; omega⟩

theorem Half.ok_sound {g : Rat} {as : List (CornerArm Rat)} {ss : List Step} {p q : Nat} {υ : Rat}
    {H : Half} (hf : CornerFits as ss) (hυ : ∀ s ∈ ss, s.kind = .down → υ ≠ 0) (h1 : p ≤ unit * (υ * υ))
    (h2 : unit * (υ * υ) < q) (h : H.ok g ss p q = true) :
    1 ≤ g * g * (Arms.row υ as).1.normSq := by
  obtain ⟨τ, σ, hτ, G⟩ := grid h1 h2
  simp only [Half.ok, Bool.and_eq_true] at h
  obtain ⟨⟨h0, hn⟩, hw⟩ := h
  generalize hk : Nat.log2 _ + 1 = k at *
  have hk := hk ▸ Nat.lt_log2_self
  have G := G (2 ^ (k + 1))
  have rT := (G.S.pow (Steps.order ss)).mul
    (((Rep.nat H.t₀).mul G.S).add ((Rep.nat H.t₁).mul G.Y))
  have ht : 0 ≤ σ ^ Steps.order ss * (H.t₀ * σ + H.t₁ * (σ * (υ * υ))) := by
    have hσ := Rat.le_of_lt G.pos
    exact Rat.mul_nonneg (Rat.pow_nonneg hσ) (Rat.add_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hσ)
      (Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg hσ (Itv.mul_self_nonneg υ))))
  have hn' := ((Rep.nat (g.num.natAbs * g.num.natAbs)).mul (rT.mul rT)).sub
    ((Rep.nat (g.den * g.den)).mul ((Steps.sq_rep G ss).mul
      ((((Rep.nat (H.U.natAbs * H.U.natAbs)).mul G.S).add
        ((Rep.nat (H.V.natAbs * H.V.natAbs)).mul G.Y)).mul G.S)))
  simp only [← Int.natCast_mul, ← Int.natCast_add, ← Int.natCast_pow] at hn'
  have hn := hn'.nonneg (Nat.lt_of_le_of_lt (by omega) hk) hτ hn
  have hpos := Steps.mult_pos G.pos hf.den_pos hυ
  have key := walk_start (cvx_half (Steps.mult σ υ ss) (H.U * σ) (H.V * σ * υ)
      (σ ^ Steps.order ss * (H.t₀ * σ + H.t₁ * (σ * (υ * υ))))) G hf hυ (fun D w hq he => ?_) hw
  · generalize σ ^ Steps.order ss * (H.t₀ * σ + H.t₁ * (σ * (υ * υ))) = t at *
    simp only [natAbs_sq] at hn
    simp only [Rat.natCast_mul, num_eq] at hn
    have hN := Cx.normSq_mul (Steps.mult σ υ ss) (Arms.row υ as).1
    generalize Steps.mult σ υ ss * (Arms.row υ as).1 = P at *
    generalize (Arms.row υ as).1.normSq = N at *
    generalize (Steps.mult σ υ ss).normSq = m at *
    have hσ := G.pos
    have hd : (0 : Rat) < g.den := by exact_mod_cast g.den_pos
    have hu : (0 : Rat) < unit := by decide +kernel
    generalize (g.den : Rat) = d at *
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h0
    have hU : H.U ≠ 0 → (H.U : Rat) ≠ 0 := fun h h' => h (Rat.intCast_eq_zero_iff.1 h')
    have hV : H.V ≠ 0 → (H.V : Rat) ≠ 0 := fun h h' => h (Rat.intCast_eq_zero_iff.1 h')
    have hp : 0 < p → 0 < υ * υ := by
      intro h
      have := Rat.natCast_pos.2 h
      have h5 := Itv.mul_self_nonneg υ
      have : υ * υ ≠ 0 := by intro h6; rw [h6] at h1; grind
      grind
    generalize (H.U : Rat) = U at *
    generalize (H.V : Rat) = V at *
    have hw : 0 < U * U + υ * υ * (V * V) := by
      have a1 := Itv.mul_self_nonneg U
      have a2 := Itv.mul_self_nonneg V
      have a3 := Rat.mul_nonneg (Itv.mul_self_nonneg υ) a2
      rcases h0 with h0 | ⟨h0, h0'⟩
      · have := hU h0
        have : U * U ≠ 0 := by grind
        grind
      · have := hV h0
        have : V * V ≠ 0 := by grind
        have := Rat.mul_pos (hp h0') (b := V * V) (by grind)
        grind
    -- Cauchy–Schwarz
    have hc := Rat.mul_nonneg (Itv.mul_self_nonneg σ)
      (Itv.mul_self_nonneg (U * P.im - V * υ * P.re))
    have h1 : t * t ≤ σ * σ * ((U * U + υ * υ * (V * V)) * (m * N)) := by
      have b1 := Rat.mul_le_mul_of_nonneg_left key ht
      have b2 := Rat.mul_le_mul_of_nonneg_right key (Rat.le_trans ht key)
      rw [← hN]; simp only [Cx.normSq]
      grind
    have h2 := Rat.mul_le_mul_of_nonneg_left h1
      (Rat.mul_nonneg (Itv.mul_self_nonneg g) (Itv.mul_self_nonneg d))
    have h3 := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hd hd) hpos) hw) (Rat.mul_pos hσ hσ)
    apply Rat.not_lt.1
    intro h4
    have h5 := Rat.mul_pos h3 (b := 1 - g * g * N) (by grind)
    grind
  · obtain ⟨r1, i, r2, r3⟩ := he
    have := (((((Rep.int H.U).mul G.S).mul r1).add (((Rep.int H.V).mul G.Y).mul r2)).sub rT)
    have e : ∀ a b c d S Y T : Nat, H.U * S * ((a : Int) - b) + H.V * Y * ((c : Int) - d) - T =
        ((H.U.toNat * S * a + (-H.U).toNat * S * b +
          (H.V.toNat * Y * c + (-H.V).toNat * Y * d) : Nat) : Int) -
        ((H.U.toNat * S * b + (-H.U).toNat * S * a +
          (H.V.toNat * Y * d + (-H.V).toNat * Y * c) + T : Nat) : Int) := by
      intro a b c d S Y T
      have hU : H.U = H.U.toNat - (-H.U).toNat := by omega
      have hV : H.V = H.V.toNat - (-H.V).toNat := by omega
      generalize H.U.toNat = x at *
      generalize (-H.U).toNat = x' at *
      generalize H.V.toNat = y at *
      generalize (-H.V).toNat = y' at *
      rw [hU, hV]; simp only [Int.natCast_add, Int.natCast_mul]; grind
    simp only [Pk.re, Pk.im, ← Int.natCast_mul, ← Int.natCast_add, ← Int.natCast_pow, e] at this
    have := this.nonneg (Nat.lt_of_le_of_lt (by omega) hk) hτ hq
    rw [r3]; grind

/-- Upper estimate of a square root (Newton's method). -/
def sqrtUp (n : Nat) : Nat :=
  Nat.repeat (fun x => (x + n / x) / 2 + 1) 10 (2 ^ (Nat.log2 n / 2 + 1))

/-- The attenuation at the centre of the box. -/
def centre (S Y : Nat) : List Step → Pk → Pk → Pk
  | [], q₁, _ => q₁
  | s :: ss, q₁, q₂ =>
    let v := (s.lo + s.hi) / 2
    match s.shunt with
    | true => centre S Y ss (s.next S Y v q₂ q₁) (s.keep S Y q₂)
    | false => centre S Y ss (s.keep S Y q₁) (s.next S Y v q₁ q₂)

/-- A guess: the direction of the central design at the lower end of the band, and the tangent to the
square root there. -/
def Half.guess (g : Rat) (ss : List Step) (p q : Nat) : Half :=
  let D := centre unit p ss ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
  let d : Int := 2 ^ (Nat.log2 (D.re.natAbs + D.im.natAbs) - 20)
  let U := D.re / d
  let V := D.im / d
  let u : Rat := p / unit
  let need : Rat := g.den * g.den * Steps.sq unit q ss /
    (g.num * g.num * (unit ^ (2 * Steps.order ss) : Nat))
  let r := sqrtUp (need * (U * U + u * (V * V))).ceil.toNat
  let t₁ := (need * (V * V) / (2 * r)).ceil.toNat
  ⟨U, V, r + 1 - (t₁ * u).floor.toNat, t₁⟩

/-- Is the attenuation at least `1 / g` in the whole box, for the band `[p, q)`? -/
def ceilOk (g : Rat) (ss : List Step) : Nat → Nat → Nat → Bool
  | 0, p, q => (Half.guess g ss p q).ok g ss p q
  | n + 1, p, q => (Half.guess g ss p q).ok g ss p q ||
      let m := if 4 * p < q then (if p = 0 then q / 4 else 2 * p) else (p + q) / 2
      ceilOk g ss n p m && ceilOk g ss n m q

theorem ceilOk_sound {g : Rat} {as : List (CornerArm Rat)} {ss : List Step} {υ : Rat} (hf : CornerFits as ss)
    (hυ : ∀ s ∈ ss, s.kind = .down → υ ≠ 0) : ∀ {n p q : Nat}, p ≤ unit * (υ * υ) →
    unit * (υ * υ) < q → ceilOk g ss n p q = true → 1 ≤ g * g * (Arms.row υ as).1.normSq
  | 0, _, _, h1, h2, h => Half.ok_sound hf hυ h1 h2 h
  | n + 1, p, q, h1, h2, h => by
    simp only [ceilOk, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h3, h4⟩
    · exact Half.ok_sound hf hυ h1 h2 h
    · generalize (if 4 * p < q then _ else _ : Nat) = m at h3 h4
      by_cases hm : unit * (υ * υ) < m
      · exact ceilOk_sound hf hυ h1 hm h3
      · exact ceilOk_sound hf hυ (Rat.not_lt.1 hm) h2 h4

/-! ## Frequency masks -/

/-- A value at the reference frequency `w` of its arm. -/
def CornerKind.ref (w : Rat) : CornerKind → Rat
  | .const => 1
  | .up => w
  | .down => 1 / w

def CornerArm.atRef (w : Rat) (a : CornerArm Rat) : CornerArm Rat := { a with val := a.val * a.kind.ref w }

theorem Arms.row_atRef (w υ : Rat) : ∀ as : List (CornerArm Rat),
    Arms.row (w * υ) as = Arms.row υ (as.map (CornerArm.atRef w))
  | [] => rfl
  | a :: as => by
    have e : a.imm (w * υ) = (a.atRef w).imm υ := by
      simp only [CornerArm.imm, CornerArm.atRef]
      cases a.kind <;> ext <;> simp only [CornerKind.imm, CornerKind.ref] <;> grind
    simp only [Arms.row, List.map_cons, Arms.row_atRef w υ as, CornerArm.row, e]
    rfl

/-- The box between two terminations, at the reference frequency `w`. -/
def Arms.steps (w : Rat) (as : List (CornerArm Itv)) (Z g : Rat) : List Step :=
  .of ⟨false, .const, .pt Z⟩ ::
    (as.map fun a => .of ⟨a.shunt, a.kind, ⟨a.val.lo * a.kind.ref w, a.val.hi * a.kind.ref w⟩⟩) ++
    [.of ⟨true, .const, .pt g⟩]

/-- Does the mask hold for all values of the arms, source resistances in `Z` and load conductances
in `g`? -/
def Band.tight (b : Band) (as : List (CornerArm Itv)) (Z g : Itv) : Bool :=
  let w := b.omega.hi
  let p := (unit * (b.omega.lo / w * (b.omega.lo / w))).floor.toNat
  decide (0 < w) && decide (0 ≤ b.omega.lo) && decide (0 ≤ Z.lo) && decide (0 ≤ g.lo) &&
  as.all (fun a => decide (0 ≤ a.val.lo) && (a.kind != .down || decide (0 < b.omega.lo))) &&
  (b.gain.lo.si == 0 || floorOk b.gain.lo.si (Arms.steps w as Z.hi g.hi) tightDepth p (unit + 1)) &&
  (decide (1 ≤ b.gain.hi.si * b.gain.hi.si * (4 * (Z.lo * g.lo))) ||
    ceilOk b.gain.hi.si (Arms.steps w as Z.lo g.lo) tightDepth p (unit + 1))

/-- Values within their intervals. -/
def Arms.In : List (CornerArm Rat) → List (CornerArm Itv) → Prop
  | [], [] => True
  | a :: as, A :: As => a.shunt = A.shunt ∧ a.kind = A.kind ∧ a.val ∈ A.val ∧ Arms.In as As
  | _, _ => False

theorem Arms.steps_fit {w Z g : Rat} (hw : 0 < w) (hZ : 0 ≤ Z) (hg : 0 ≤ g) {as : List (CornerArm Rat)}
    {As : List (CornerArm Itv)} (h : Arms.In as As) (h0 : ∀ A ∈ As, 0 ≤ A.val.lo) :
    CornerFits (⟨false, .const, Z⟩ :: as.map (CornerArm.atRef w) ++ [.load g]) (Arms.steps w As Z g) := by
  refine ⟨Step.of_fits rfl rfl hZ (Itv.mem_pt Z), ?_⟩
  revert As
  induction as with
  | nil =>
    intro As h _
    cases As with
    | nil => exact ⟨Step.of_fits rfl rfl hg (Itv.mem_pt g), trivial⟩
    | cons => exact h.elim
  | cons a as ih =>
    intro As h h0
    cases As with
    | nil => exact h.elim
    | cons A As =>
      obtain ⟨h1, h2, h3, h4⟩ := h
      have hr : 0 ≤ A.kind.ref w := by
        cases A.kind <;> simp only [CornerKind.ref]
        · grind
        · grind
        · exact Itv.div_nonneg (by grind) hw
      refine ⟨Step.of_fits h1 h2 (Rat.mul_nonneg (h0 A (by simp)) hr) ?_,
        ih h4 fun B hB => h0 B (by simp [hB])⟩
      simp only [CornerArm.atRef, h2]
      exact ⟨Rat.mul_le_mul_of_nonneg_right h3.1 hr, Rat.mul_le_mul_of_nonneg_right h3.2 hr⟩

theorem Arms.steps_kind {w Z g : Rat} {As : List (CornerArm Itv)} {P : Prop}
    (h : ∀ a ∈ As, a.kind = .down → P) : ∀ s ∈ Arms.steps w As Z g, s.kind = .down → P := by
  have hk (A : CornerArm Itv) : (Step.of A).kind = A.kind := by unfold Step.of; split <;> rfl
  intro s hs hd
  simp only [Arms.steps, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
    List.not_mem_nil, or_false] at hs
  rcases hs with rfl | ⟨a, ha, rfl⟩ | rfl
  · rw [hk] at hd; simp at hd
  · rw [hk] at hd; exact h a ha hd
  · rw [hk] at hd; simp at hd

theorem Arms.In.passive : ∀ {as : List (CornerArm Rat)} {As : List (CornerArm Itv)}, Arms.In as As →
    (∀ A ∈ As, 0 ≤ A.val.lo) → ∀ a ∈ as, a.Passive
  | [], [], _, _, a, ha => by simp at ha
  | a :: as, A :: As, ⟨_, _, h3, h4⟩, h, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Rat.le_trans (h A (by simp)) h3.1
    · exact passive h4 (fun B hB => h B (by simp [hB])) x hx
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim

/-- Attenuation at the reference frequency, source resistance as the first arm. -/
theorem mag_atRef (w υ Z g : Rat) (as : List (CornerArm Rat)) :
    mag (w * υ) Z as g =
      (Arms.row υ (⟨false, .const, Z⟩ :: as.map (CornerArm.atRef w) ++ [.load g])).1.normSq := by
  have e : CornerArm.atRef w (.load g) = .load g := by
    simp only [CornerArm.atRef, CornerArm.load, CornerKind.ref]; congr 1; grind
  simp only [mag, Arms.row_atRef, List.map_append, List.map_cons, List.map_nil, e, List.cons_append,
    Arms.row, CornerArm.row, CornerArm.imm, CornerKind.imm, Bool.false_eq_true, if_false, Cx.ofRat]

theorem Band.tight_sound {b : Band} {As : List (CornerArm Itv)} {Zs gs : Itv}
    (h : b.tight As Zs gs = true) {as : List (CornerArm Rat)} (hin : Arms.In as As) {Z g ω : Rat}
    (hZ : Z ∈ Zs) (hg : g ∈ gs) (hω : ω ∈ b.omega) :
    b.gain.lo.si * b.gain.lo.si * mag ω Z as g ≤ 1 ∧
      1 ≤ b.gain.hi.si * b.gain.hi.si * mag ω Z as g := by
  simp only [Band.tight, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
    List.all_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨hw, hlo⟩, hZ0⟩, hg0⟩, hall⟩, hf⟩, hc⟩ := h
  generalize hwe : b.omega.hi = w at *
  have hp := hin.passive fun A hA => (hall A hA).1
  have hh := hω.2
  rw [hwe] at hh
  have e : ω = w * (ω / w) := by grind
  have hυ : ∀ a ∈ As, a.kind = .down → ω / w ≠ 0 := by
    intro a ha hd h0
    have := (hall a ha).2.resolve_left (by simp [hd])
    have := hω.1
    rw [h0] at e; grind
  have h0 : 0 ≤ b.omega.lo / w := Itv.div_nonneg hlo hw
  have h1 : b.omega.lo / w ≤ ω / w := Itv.div_le_div hw hw (Rat.mul_le_mul_of_nonneg_right hω.1 (by grind))
  have h2 : ω / w ≤ 1 := by
    have := Itv.div_nonneg (a := w - ω) (b := w) (by grind) hw
    have : (w - ω) / w = 1 - ω / w := by grind
    grind
  have hu : b.omega.lo / w * (b.omega.lo / w) ≤ ω / w * (ω / w) :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h1 h0) (Rat.mul_le_mul_of_nonneg_right h1 (by grind))
  have hun : (0 : Rat) < unit := by decide +kernel
  have hu := toNat_le (Rat.mul_nonneg (Rat.le_of_lt hun) (Itv.mul_self_nonneg _))
    (Rat.le_trans (Rat.floor_le _) (Rat.mul_le_mul_of_nonneg_left hu (Rat.le_of_lt hun)))
  have hv : unit * (ω / w * (ω / w)) < ((unit + 1 : Nat) : Rat) := by
    have h3 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_trans h0 h1)
    have h4 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h3 (by grind : ω / w * 1 ≤ 1)) (Rat.le_of_lt hun)
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]; grind
  constructor
  · rcases hf with hf | hf
    · rw [hf]; grind
    · have k := floorOk_sound (Arms.steps_fit hw (Rat.le_trans hZ0 (Rat.le_trans hZ.1 hZ.2))
        (Rat.le_trans hg0 (Rat.le_trans hg.1 hg.2)) hin fun A hA => (hall A hA).1) (Arms.steps_kind hυ) hu hv hf
      rw [← mag_atRef, ← e] at k
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (mag_mono (Rat.le_trans hZ0 hZ.1) hZ.2
        (Rat.le_trans hg0 hg.1) hg.2 hp) (Itv.mul_self_nonneg _)) k
  · have m := mag_mono (ω := ω) hZ0 hZ.1 hg0 hg.1 hp
    rcases hc with hc | hc
    · exact Rat.le_trans hc (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (mag_available hZ0 hp) m)
        (Itv.mul_self_nonneg _))
    · have k := ceilOk_sound (Arms.steps_fit hw hZ0 hg0 hin fun A hA => (hall A hA).1) (Arms.steps_kind hυ) hu hv hc
      rw [← mag_atRef, ← e] at k
      exact Rat.le_trans k (Rat.mul_le_mul_of_nonneg_left m (Itv.mul_self_nonneg _))

/-! ## The checker -/

/-- The specification without its frequency masks. -/
def Spec.atDc (S : Spec) : Spec := { S with bands := [] }

/-- Conductance of a load; none is an open circuit. -/
def loadCond : Option Rat → Rat
  | some x => 1 / x
  | none => 0

/-- Conductances that a load may have. -/
def Spec.loadG (S : Spec) : Itv :=
  match S.loadI with
  | some L => (Itv.pt 1).quot L
  | none => .pt 0

/-- Like `check`, with a worst-case analysis of passive filters that is nearly exact. Accepts
everything that `check` accepts. -/
def checkTight (c : Circuit) (S : Spec) : Bool :=
  decide S.WF && check c S.atDc && S.bands.all fun b =>
    (c.passive && b.tight (c.itvs.arms fun I => (Itv.pt 1).quot I) S.srcZ S.loadG) ||
      b.okB (c.itvs.close S.loadI) S.srcZ bandDepth b.omega

theorem Chain.arms_in : ∀ {r : Chain Rat} {C : Chain Itv}, r.In C → C.posB = true →
    Arms.In (r.arms (1 / ·)) (C.arms fun I => (Itv.pt 1).quot I)
  | [], [], _, _ => trivial
  | s :: r, S :: C, ⟨h1, h2⟩, hp => by
    simp only [Chain.posB, List.all_cons, Bool.and_eq_true] at hp
    have ih := arms_in h2 hp.2
    have hp := hp.1
    have inv {I : Itv} {x : Rat} (h0 : 0 < I.lo) (h : x ∈ I) : 1 / x ∈ (Itv.pt 1).quot I :=
      Itv.mem_inv h0 h
    cases s <;> cases S <;> simp only [Stage.Rel, Stage.posB, decide_eq_true_eq] at h1 hp <;>
      simp only [Chain.arms, List.filterMap_cons, Stage.arm] at ih ⊢ <;>
      first | exact ih | exact ⟨rfl, rfl, h1, ih⟩ | exact ⟨rfl, rfl, inv hp h1, ih⟩
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

/-- The attenuation of a loaded passive circuit in terms of arms. -/
theorem atten_mag {r : Chain Rat} (hr : r.Pos) (hp : r.passive = true) (l : Option Rat)
    (hl : ∀ x, l = some x → 0 < x) (ω Z : Rat) :
    (r.close l).atten ω Z =
      mag ω Z (r.arms (1 / ·)) (loadCond l) := by
  cases l with
  | none =>
    simp only [Chain.close, Chain.atten, mag, loadCond, Chain.arms_row ω hr hp]
    have e : ∀ as : List (CornerArm Rat), Arms.row ω (as ++ [.load 0]) = Arms.row ω as := by
      intro as
      induction as with
      | nil =>
        have : (⟨0, 0⟩ : Cx) = 0 := rfl
        simp only [List.nil_append, Arms.row, CornerArm.row, CornerArm.load, CornerArm.imm, CornerKind.imm, if_true, this]
        congr 1; grind
      | cons a as ih => simp only [List.cons_append, Arms.row, ih]
    rw [e]
  | some x =>
    have h1 : Chain.Pos (r ++ [.shunt x]) := by
      intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact hr s hs
      · simp only [List.mem_singleton] at hs; subst hs; exact hl x rfl
    have h2 : Chain.passive (r ++ [.shunt x]) = true := by
      simp only [Chain.passive, List.all_append, Bool.and_eq_true] at *
      exact ⟨hp, rfl⟩
    simp only [Chain.close, Chain.atten, mag, Chain.arms_row ω h1 h2, Chain.arms,
      List.filterMap_append, loadCond]
    rfl

/-- An attenuation within the mask is all that AC obligations require. -/
theorem AcOk.of_atten {b : Band} {r : Chain Rat} {Z ω : Rat} (hr : r.Pos)
    (hω : r.singular = true → 0 < ω) (h1 : b.gain.lo.si * b.gain.lo.si * r.atten ω Z ≤ 1)
    (h2 : 1 ≤ b.gain.hi.si * b.gain.hi.si * r.atten ω Z) : AcOk b r Z ω := by
  refine ⟨fun Vs V1 I1 V2 hd => ?_, fun Vs => driven_ac_exists hr hω ?_ Vs⟩
  · have hv := Cx.normSq_nonneg V2
    have h1 := Rat.mul_le_mul_of_nonneg_right h1 hv
    have h2 := Rat.mul_le_mul_of_nonneg_right h2 hv
    rw [driven_ac hr hω hd]
    constructor <;> grind
  · intro h0; rw [h0] at h2; grind

/-- **Soundness of the tight checker.** -/
theorem checkTight_sound {c : Circuit} {S : Spec} (h : checkTight c S = true) : Meets c S := by
  simp only [checkTight, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨wf, hdc⟩, bands⟩ := h
  have m := check_sound hdc
  refine ⟨wf, m.valid, m.linear, m.powered, fun r hr l hl E hE Z hZ =>
    have k := m.dc r hr l hl E hE Z hZ; ⟨k.port, k.linear, k.zin⟩, ?_⟩
  intro r hr l hl Z hZ b hb ω hω
  have hrp := hr.pos m.valid m.linear wf hl
  have pos := Circuit.itvs_pos m.valid m.linear
  have hin := Chain.close_in hr.itvs hl
  have hlpos : ∀ x, l = some x → 0 < x := by
    rintro x rfl
    exact hrp (.shunt x) (by simp [Chain.close])
  rcases bands b hb with ⟨hp, ht⟩ | hok
  · have hrp0 : Chain.Pos r := Chain.pos_of_posB hr.itvs pos
    have hrpass : Chain.passive r = true := by rw [← hp]; exact Chain.passive_eq hr
    have harms := Chain.arms_in hr.itvs pos
    have hG : loadCond l ∈ S.loadG := by
      have hl' := hl
      have w1 := wf.1
      unfold Spec.LoadIs at hl'
      unfold Spec.loadG
      cases hS : S.loadI <;> cases l <;> simp only [hS, optB, Bool.and_eq_true,
        decide_eq_true_eq] at hl' w1
      · exact Itv.mem_pt 0
      · exact Itv.mem_inv w1.1 hl'
    have key := Band.tight_sound ht harms hZ hG hω
    rw [← atten_mag hrp0 hrpass l hlpos] at key
    refine .of_atten hrp (fun hs => ?_) key.1 key.2
    -- a singular circuit has an arm of kind `down`
    simp only [Band.tight, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      bne_iff_ne] at ht
    have hall := ht.1.1.2
    rw [Chain.singular_eq hin] at hs
    simp only [Chain.singular, List.any_eq_true] at hs
    obtain ⟨s, hs, hsing⟩ := hs
    have hs' : s ∈ Circuit.itvs c := by
      unfold Chain.close at hs
      split at hs
      · rcases List.mem_append.1 hs with hs | hs
        · exact hs
        · simp only [List.mem_singleton] at hs; subst hs; simp [Stage.singular] at hsing
      · exact hs
    have : ∃ a, Stage.arm (fun I => (Itv.pt 1).quot I) s = some a ∧ a.kind = .down := by
      cases s <;> simp [Stage.singular] at hsing <;> exact ⟨_, rfl, rfl⟩
    obtain ⟨a, ha, hk⟩ := this
    have := (hall a (List.mem_filterMap.2 ⟨s, hs', ha⟩)).2.resolve_left (by simp [hk])
    have := hω.1
    grind
  · obtain ⟨W, hW, ok⟩ := Band.okB_sound hok hω
    simp only [Band.okOn, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      Bool.not_eq_true'] at ok
    obtain ⟨⟨ok0, ok1⟩, ok2⟩ := ok
    have hs := fun h => ok0.resolve_left (Bool.not_eq_false _ ▸ h)
    have hN := Chain.attenI_sound hin (Chain.close_pos wf pos) hW hs hZ
    refine .of_atten hrp (fun h => by have := hs ((Chain.singular_eq hin).symm.trans h); have := hW.1; grind)
      (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hN.2 (Itv.mul_self_nonneg _)) ok1)
      (Rat.le_trans ok2 (Rat.mul_le_mul_of_nonneg_left hN.1 (Itv.mul_self_nonneg _)))

end ElectroLean
