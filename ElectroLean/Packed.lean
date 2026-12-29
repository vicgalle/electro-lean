import ElectroLean.Interval
/-!
# Polynomials packed into integers

A polynomial with small integer coefficients is stored as its value at a large power of two, so that
the kernel adds and multiplies whole polynomials with one operation on big numbers. The coefficients
can be read off the binary digits: all of them are non-negative if the top bit of every digit is
clear, which again is a single operation.

`Rep X B τ n r` says that `n` is the packed form of a polynomial with value `r` at `τ`.
-/
namespace ElectroLean

/-- Value of the polynomial `a₀ + a₁ x + a₂ x² + …`. -/
def ev : List Int → Rat → Rat
  | [], _ => 0
  | a :: p, x => a + x * ev p x

/-- The same at an integer. -/
def evI : List Int → Int → Int
  | [], _ => 0
  | a :: p, x => a + x * evI p x

theorem ev_int : ∀ (p : List Int) (x : Int), ev p x = evI p x
  | [], _ => rfl
  | a :: p, x => by simp only [ev, evI, ev_int p x, Rat.intCast_add, Rat.intCast_mul]

def Poly.add : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: Poly.add p q

def Poly.smul (c : Int) (p : List Int) : List Int := p.map (c * ·)

def Poly.mul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => Poly.add (Poly.smul a q) (0 :: Poly.mul p q)

theorem ev_add : ∀ (p q : List Int) (x : Rat), ev (Poly.add p q) x = ev p x + ev q x
  | [], q, x => by simp only [Poly.add, ev]; grind
  | a :: p, [], x => by simp only [Poly.add, ev]; grind
  | a :: p, b :: q, x => by simp only [Poly.add, ev, ev_add p q x, Rat.intCast_add]; grind

theorem ev_smul (c : Int) : ∀ (p : List Int) (x : Rat), ev (Poly.smul c p) x = c * ev p x
  | [], x => by simp only [Poly.smul, List.map_nil, ev]; grind
  | a :: p, x => by
    have := ev_smul c p x
    simp only [Poly.smul, List.map_cons, ev, Rat.intCast_mul] at *; grind

theorem ev_mul : ∀ (p q : List Int) (x : Rat), ev (Poly.mul p q) x = ev p x * ev q x
  | [], q, x => by simp only [Poly.mul, ev]; grind
  | a :: p, q, x => by simp only [Poly.mul, ev_add, ev_smul, ev_mul p q x, ev, Rat.intCast_zero]; grind

/-- Sum of the magnitudes of the coefficients. -/
def Poly.norm : List Int → Nat
  | [] => 0
  | a :: p => a.natAbs + Poly.norm p

theorem Poly.norm_add : ∀ p q : List Int, norm (add p q) ≤ norm p + norm q
  | [], q => by simp only [add, norm]; omega
  | a :: p, [] => by simp only [add, norm]; omega
  | a :: p, b :: q => by have := norm_add p q; simp only [add, norm]; omega

theorem Poly.norm_smul (c : Int) : ∀ p : List Int, norm (smul c p) = c.natAbs * norm p
  | [] => rfl
  | a :: p => by
    have := norm_smul c p
    simp only [smul, List.map_cons, norm, Int.natAbs_mul, Nat.mul_add] at *; omega

theorem Poly.norm_mul : ∀ p q : List Int, norm (mul p q) ≤ norm p * norm q
  | [], q => by simp only [mul, norm]; omega
  | a :: p, q => by
    have h1 := norm_add (smul a q) (0 :: mul p q)
    have h2 := norm_mul p q
    simp only [mul, norm, norm_smul, Nat.add_mul] at *; omega

/-! ## Reading the signs -/

/-- The top bits of `n` digits of `k + 1` bits. -/
def mask (k : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 2 ^ k + 2 ^ (k + 1) * mask k n

/-- Are the coefficients of `a - b` non-negative? The difference has to consist of `n` digits of
`k + 1` bits, all less than half their range. -/
def signsOk (k n a b : Nat) : Bool :=
  Nat.ble b a && Nat.beq (Nat.land (a - b) (mask k n)) 0 && Nat.blt (a - b) (2 ^ ((k + 1) * n))

theorem small_multiple {x : Nat} {e d : Int} (h : (x : Int) * e = d) (hd : d.natAbs < x) : e = 0 := by
  rcases Int.lt_trichotomy e 0 with he | he | he
  · have := Int.mul_le_mul_of_nonneg_left (a := e) (b := -1) (c := x) (by omega) (by omega)
    omega
  · exact he
  · have := Int.mul_le_mul_of_nonneg_left (a := 1) (b := e) (c := x) (by omega) (by omega)
    omega

theorem ev_zero {k : Nat} : ∀ {c : List Int}, Poly.norm c < 2 ^ k →
    evI c ((2 ^ (k + 1) : Nat) : Int) = 0 →
    ∀ a ∈ c, a = 0
  | [], _, _, a, ha => by simp at ha
  | b :: c, hn, h, a, ha => by
    simp only [Poly.norm, evI] at hn h
    have hp : (2 : Nat) ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have hb : b = 0 := by
      have he := small_multiple (d := -b) (by omega) (by omega) (x := 2 ^ (k + 1))
        (e := evI c ((2 ^ (k + 1) : Nat) : Int))
      rw [he] at h; omega
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hb
    · refine ev_zero (k := k) (c := c) (by omega) ?_ a ha
      subst hb
      have : ((2 ^ (k + 1) : Nat) : Int) ≠ 0 := by
        have := Nat.pow_pos (n := k + 1) (a := 2) (by omega); omega
      have h : ((2 ^ (k + 1) : Nat) : Int) * evI c ((2 ^ (k + 1) : Nat) : Int) = 0 := by omega
      exact (Int.mul_eq_zero.1 h).resolve_left this

theorem coeffs_nonneg {k : Nat} : ∀ {n : Nat} {c : List Int} {m : Nat}, Poly.norm c < 2 ^ k →
    evI c ((2 ^ (k + 1) : Nat) : Int) = m → Nat.land m (mask k n) = 0 → m < 2 ^ ((k + 1) * n) →
    ∀ a ∈ c, 0 ≤ a
  | 0, c, m, hn, h, _, hm, a, ha => by
    have hm : m = 0 := by simpa using hm
    subst hm
    have := ev_zero hn h a ha; omega
  | n + 1, [], _, _, _, _, _, a, ha => by simp at ha
  | n + 1, b :: c, m, hn, h, hl, hm, a, ha => by
    simp only [Poly.norm, evI] at hn h
    have hX : 0 < 2 ^ (k + 1) := Nat.pow_pos (by omega)
    have hp : (2 : Nat) ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have hl' : m &&& (2 ^ k + 2 ^ (k + 1) * mask k n) = 0 := hl
    -- low digit
    have l1 : m % 2 ^ (k + 1) < 2 ^ k := by
      have e := congrArg (Nat.testBit · k) hl'
      simp only [Nat.testBit_and, Nat.zero_testBit] at e
      have e2 : (2 ^ k + 2 ^ (k + 1) * mask k n).testBit k = true := by
        rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ (by omega)]
        simp [Nat.testBit_two_pow_self]
      rw [e2, Bool.and_true] at e
      have e3 := Nat.testBit_mod_two_pow m (k + 1) k
      rw [e] at e3
      apply Nat.lt_of_not_le
      intro h4
      have h5 := Nat.mod_lt m hX
      have : (m % 2 ^ (k + 1)).testBit k = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : m % 2 ^ (k + 1) / 2 ^ k = 1 := by
          apply Nat.div_eq_of_lt_le <;> omega
        simp [this]
      simp [this] at e3
    -- the other digits
    have l2 : Nat.land (m / 2 ^ (k + 1)) (mask k n) = 0 := by
      have e : (m &&& (2 ^ k + 2 ^ (k + 1) * mask k n)) / 2 ^ (k + 1) = 0 := by rw [hl']; simp
      rw [Nat.and_div_two_pow, Nat.add_mul_div_left _ _ hX, Nat.div_eq_of_lt (a := 2 ^ k) (by omega),
        Nat.zero_add] at e
      exact e
    have l3 : m / 2 ^ (k + 1) < 2 ^ ((k + 1) * n) := by
      apply Nat.div_lt_of_lt_mul
      rwa [← Nat.pow_add, Nat.add_comm, ← Nat.mul_succ]
    have dm := Nat.div_add_mod m (2 ^ (k + 1))
    generalize he : evI c ((2 ^ (k + 1) : Nat) : Int) = e at h
    have hb : e = (m / 2 ^ (k + 1) : Nat) ∧ 0 ≤ b := by
      generalize m / 2 ^ (k + 1) = q at *
      generalize m % 2 ^ (k + 1) = r at *
      rw [hp] at h dm
      generalize 2 ^ k = x at *
      have key : ((2 * x : Nat) : Int) * (e - q) = r - b := by
        have : (m : Int) = ((2 * x : Nat) : Int) * q + r := by exact_mod_cast dm.symm
        grind
      have : e - q = 0 := small_multiple key (by omega)
      rw [this] at key
      constructor <;> omega
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hb.2
    · exact coeffs_nonneg (n := n) (by omega) (he.trans hb.1) l2 l3 a ha

theorem ev_nonneg {τ : Rat} (hτ : 0 ≤ τ) : ∀ {c : List Int}, (∀ a ∈ c, 0 ≤ a) → 0 ≤ ev c τ
  | [], _ => Rat.le_refl
  | a :: c, h => by
    have h1 := Rat.intCast_nonneg.2 (h a (by simp))
    have h2 := Rat.mul_nonneg hτ (ev_nonneg hτ (c := c) fun x hx => h x (by simp [hx]))
    simp only [ev]; grind

/-! ## Representation -/

/-- `n` is the value at `X` of a polynomial whose coefficients add up to at most `B` in magnitude,
and which has the value `r` at `τ`. -/
def Rep (X : Nat) (τ : Rat) (B : Nat) (n : Int) (r : Rat) : Prop :=
  ∃ c : List Int, ev c X = n ∧ ev c τ = r ∧ Poly.norm c ≤ B

namespace Rep
variable {X : Nat} {τ : Rat} {B B' : Nat} {n n' : Int} {r r' : Rat}

theorem mono (h : Rep X τ B n r) (hB : B ≤ B') : Rep X τ B' n r :=
  let ⟨c, h1, h2, h3⟩ := h; ⟨c, h1, h2, Nat.le_trans h3 hB⟩

theorem nat (a : Nat) : Rep X τ a (a : Int) (a : Rat) :=
  ⟨[(a : Int)], by simp only [ev]; grind, by simp only [ev, Rat.intCast_natCast]; grind,
    by simp only [Poly.norm]; omega⟩

/-- The polynomial `a + b x`. -/
theorem line (a b : Nat) : Rep X τ (a + b) ((a + b * X : Nat) : Int) (a + b * τ) :=
  ⟨[(a : Int), (b : Int)], by
    simp only [ev, Rat.intCast_natCast, Rat.natCast_add, Rat.natCast_mul]; grind,
    by simp only [ev, Rat.intCast_natCast]; grind, by simp only [Poly.norm]; omega⟩

theorem add (h : Rep X τ B n r) (h' : Rep X τ B' n' r') : Rep X τ (B + B') (n + n') (r + r') := by
  obtain ⟨c, h1, h2, h3⟩ := h
  obtain ⟨d, k1, k2, k3⟩ := h'
  exact ⟨Poly.add c d, by rw [ev_add, h1, k1, Rat.intCast_add], by rw [ev_add, h2, k2],
    Nat.le_trans (Poly.norm_add c d) (Nat.add_le_add h3 k3)⟩

theorem mul (h : Rep X τ B n r) (h' : Rep X τ B' n' r') : Rep X τ (B * B') (n * n') (r * r') := by
  obtain ⟨c, h1, h2, h3⟩ := h
  obtain ⟨d, k1, k2, k3⟩ := h'
  exact ⟨Poly.mul c d, by rw [ev_mul, h1, k1, Rat.intCast_mul], by rw [ev_mul, h2, k2],
    Nat.le_trans (Poly.norm_mul c d) (Nat.mul_le_mul h3 k3)⟩

theorem neg (h : Rep X τ B n r) : Rep X τ B (-n) (-r) := by
  obtain ⟨c, h1, h2, h3⟩ := h
  refine ⟨Poly.smul (-1) c, ?_, ?_, by rw [Poly.norm_smul]; simpa using h3⟩
  · rw [ev_smul, h1]; simp only [Rat.intCast_neg, Rat.intCast_one]; grind
  · rw [ev_smul, h2]; simp only [Rat.intCast_neg, Rat.intCast_one]; grind

theorem sub (h : Rep X τ B n r) (h' : Rep X τ B' n' r') : Rep X τ (B + B') (n - n') (r - r') := by
  have := h.add h'.neg
  rwa [← Int.sub_eq_add_neg, ← Rat.sub_eq_add_neg] at this

/-- The sign test. -/
theorem nonneg {k d a b : Nat} (h : Rep (2 ^ (k + 1)) τ B ((a : Int) - b) r) (hB : B < 2 ^ k)
    (hτ : 0 ≤ τ) (hs : signsOk k d a b = true) : 0 ≤ r := by
  obtain ⟨c, h1, rfl, h3⟩ := h
  simp only [signsOk, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at hs
  rw [show (a : Int) - b = ((a - b : Nat) : Int) by omega, ← Rat.intCast_natCast, ev_int,
    Rat.intCast_inj] at h1
  exact ev_nonneg hτ (coeffs_nonneg (by omega) h1 hs.1.2 hs.2)
end Rep

end ElectroLean
