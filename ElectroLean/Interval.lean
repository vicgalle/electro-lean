/-!
# Rational intervals

The abstract domain of the type system. Every operation comes with a containment lemma:
if the inputs are in the input intervals, the exact result is in the output interval.
-/
namespace ElectroLean

structure Itv where
  lo : Rat
  hi : Rat
  deriving DecidableEq, Repr

namespace Itv

def Mem (x : Rat) (I : Itv) : Prop := I.lo ≤ x ∧ x ≤ I.hi
instance : Membership Rat Itv := ⟨fun I x => Mem x I⟩
theorem mem_def {x : Rat} {I : Itv} : x ∈ I ↔ I.lo ≤ x ∧ x ≤ I.hi := Iff.rfl
instance (x : Rat) (I : Itv) : Decidable (x ∈ I) := inferInstanceAs (Decidable (_ ∧ _))

def pt (x : Rat) : Itv := ⟨x, x⟩
theorem mem_pt (x : Rat) : x ∈ pt x := ⟨Rat.le_refl, Rat.le_refl⟩

/-- Subtyping of refinements is interval inclusion. -/
def sub (I J : Itv) : Bool := J.lo ≤ I.lo && I.hi ≤ J.hi
theorem sub_sound {I J : Itv} (h : I.sub J = true) {x : Rat} (hx : x ∈ I) : x ∈ J := by
  simp only [sub, Bool.and_eq_true, decide_eq_true_eq, mem_def] at *; grind

def disj (I J : Itv) : Bool := I.hi < J.lo || J.hi < I.lo
theorem disj_sound {I J : Itv} (h : I.disj J = true) {x : Rat} (hx : x ∈ I) : x ∉ J := by
  simp only [disj, Bool.or_eq_true, decide_eq_true_eq, mem_def] at *; grind

def add (I J : Itv) : Itv := ⟨I.lo + J.lo, I.hi + J.hi⟩
theorem mem_add {I J : Itv} {x y : Rat} (hx : x ∈ I) (hy : y ∈ J) : x + y ∈ I.add J := by
  simp only [add, mem_def] at *; grind

def neg (I : Itv) : Itv := ⟨-I.hi, -I.lo⟩
theorem mem_neg {I : Itv} {x : Rat} (hx : x ∈ I) : -x ∈ I.neg := by
  simp only [neg, mem_def] at *; grind

def rmin (a b : Rat) : Rat := if a ≤ b then a else b
def rmax (a b : Rat) : Rat := if a ≤ b then b else a

def hull (I J : Itv) : Itv := ⟨rmin I.lo J.lo, rmax I.hi J.hi⟩
theorem mem_hull_left {I J : Itv} {x : Rat} (hx : x ∈ I) : x ∈ I.hull J := by
  simp only [hull, mem_def, rmin, rmax] at *; grind
theorem mem_hull_right {I J : Itv} {x : Rat} (hx : x ∈ J) : x ∈ I.hull J := by
  simp only [hull, mem_def, rmin, rmax] at *; grind

/-- Scaling by an exact number. -/
def scale (c : Rat) (I : Itv) : Itv := if 0 ≤ c then ⟨c * I.lo, c * I.hi⟩ else ⟨c * I.hi, c * I.lo⟩
theorem mem_scale {I : Itv} (c : Rat) {x : Rat} (hx : x ∈ I) : c * x ∈ I.scale c := by
  unfold scale
  simp only [mem_def] at hx
  split
  · rename_i h
    exact ⟨Rat.mul_le_mul_of_nonneg_left hx.1 h, Rat.mul_le_mul_of_nonneg_left hx.2 h⟩
  · rename_i h
    have h' : 0 ≤ -c := by grind
    have h1 := Rat.mul_le_mul_of_nonneg_left hx.1 h'
    have h2 := Rat.mul_le_mul_of_nonneg_left hx.2 h'
    constructor <;> grind

/-- Product: the hull of the two endpoint scalings. -/
def mul (I J : Itv) : Itv := (J.scale I.lo).hull (J.scale I.hi)

theorem between_mul {a b x y : Rat} (h1 : a ≤ x) (h2 : x ≤ b) :
    (a * y ≤ x * y ∧ x * y ≤ b * y) ∨ (b * y ≤ x * y ∧ x * y ≤ a * y) := by
  rcases Rat.le_total (a := 0) (b := y) with h | h
  · exact .inl ⟨Rat.mul_le_mul_of_nonneg_right h1 h, Rat.mul_le_mul_of_nonneg_right h2 h⟩
  · have h' : 0 ≤ -y := by grind
    have := Rat.mul_le_mul_of_nonneg_right h1 h'
    have := Rat.mul_le_mul_of_nonneg_right h2 h'
    right; constructor <;> grind

theorem mem_mul {I J : Itv} {x y : Rat} (hx : x ∈ I) (hy : y ∈ J) : x * y ∈ I.mul J := by
  have ha := mem_scale I.lo hy
  have hb := mem_scale I.hi hy
  have h := between_mul (y := y) hx.1 hx.2
  simp only [mul, hull, mem_def, rmin, rmax] at *
  grind

/-- Square, without the dependency loss of `mul I I`. -/
def sq (I : Itv) : Itv :=
  if 0 ≤ I.lo then ⟨I.lo * I.lo, I.hi * I.hi⟩
  else if I.hi ≤ 0 then ⟨I.hi * I.hi, I.lo * I.lo⟩
  else ⟨0, rmax (I.lo * I.lo) (I.hi * I.hi)⟩

theorem mul_self_mono {a b : Rat} (h0 : 0 ≤ a) (h : a ≤ b) : a * a ≤ b * b :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h h0)
    (Rat.mul_le_mul_of_nonneg_right h (Rat.le_trans h0 h))

theorem mul_self_nonneg (a : Rat) : 0 ≤ a * a := by
  rcases Rat.le_total (a := 0) (b := a) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (a := -a) (b := -a) (by grind) (by grind)
    grind

theorem mem_sq {I : Itv} {x : Rat} (hx : x ∈ I) : x * x ∈ I.sq := by
  simp only [mem_def] at hx
  unfold sq
  split
  · rename_i h
    exact ⟨mul_self_mono h hx.1, mul_self_mono (Rat.le_trans h hx.1) hx.2⟩
  · split
    · rename_i h
      have h1 := mul_self_mono (a := -I.hi) (b := -x) (by grind) (by grind)
      have h2 := mul_self_mono (a := -x) (b := -I.lo) (by grind) (by grind)
      constructor <;> grind
    · refine ⟨mul_self_nonneg x, ?_⟩
      simp only [rmax]
      rcases Rat.le_total (a := 0) (b := x) with h | h
      · have := mul_self_mono h hx.2; grind
      · have := mul_self_mono (a := -x) (b := -I.lo) (by grind) (by grind); grind

/-! ### Division and the two monotone maps used by the typing rules -/

theorem div_le_div {a b c d : Rat} (hc : 0 < c) (hd : 0 < d) (h : a * d ≤ b * c) :
    a / c ≤ b / d := by
  have hcd := Rat.mul_pos hc hd
  apply Rat.le_of_mul_le_mul_right (c := c * d) _ hcd
  have h1 : a / c * (c * d) = a * d := by grind
  have h2 : b / d * (c * d) = b * c := by grind
  rw [h1, h2]; exact h

theorem div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  have := div_le_div (a := 0) (b := a) (c := 1) (d := b) (by grind) hb (by grind)
  grind

theorem div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.lt_div_iff hb]; grind

/-- `x / (x + y)`: increasing in `x`, decreasing in `y`. -/
def frac (X Y : Itv) : Itv := ⟨X.lo / (X.lo + Y.hi), X.hi / (X.hi + Y.lo)⟩
theorem mem_frac {X Y : Itv} {x y : Rat} (hX : 0 < X.lo) (hY : 0 ≤ Y.lo)
    (hx : x ∈ X) (hy : y ∈ Y) : x / (x + y) ∈ frac X Y := by
  simp only [mem_def, frac] at *
  constructor
  · apply div_le_div (by grind) (by grind)
    have h1 : X.lo * y ≤ X.lo * Y.hi := Rat.mul_le_mul_of_nonneg_left hy.2 (by grind)
    have h2 : X.lo * Y.hi ≤ x * Y.hi := Rat.mul_le_mul_of_nonneg_right hx.1 (by grind)
    grind
  · apply div_le_div (by grind) (by grind)
    have h1 : x * Y.lo ≤ x * y := Rat.mul_le_mul_of_nonneg_left hy.1 (by grind)
    have h2 : x * Y.lo ≤ X.hi * Y.lo := Rat.mul_le_mul_of_nonneg_right hx.2 (by grind)
    have h3 : x * y ≤ X.hi * y := Rat.mul_le_mul_of_nonneg_right hx.2 (by grind)
    have h4 : X.hi * Y.lo ≤ X.hi * y := Rat.mul_le_mul_of_nonneg_left hy.1 (by grind)
    grind

/-- Parallel combination `x y / (x + y)`: increasing in both arguments. -/
def par (X Y : Itv) : Itv := ⟨X.lo * Y.lo / (X.lo + Y.lo), X.hi * Y.hi / (X.hi + Y.hi)⟩

theorem par_mono {a b x y : Rat} (ha : 0 < a) (hb : 0 ≤ b) (hx : a ≤ x) (hy : b ≤ y) :
    a * b / (a + b) ≤ x * y / (x + y) := by
  apply div_le_div (by grind) (by grind)
  -- a b (x + y) ≤ x y (a + b)  ⇐  a b x ≤ a x y  and  a b y ≤ b x y
  have h1 : (a * x) * b ≤ (a * x) * y :=
    Rat.mul_le_mul_of_nonneg_left hy (Rat.mul_nonneg (by grind) (by grind))
  have h2 : (b * y) * a ≤ (b * y) * x :=
    Rat.mul_le_mul_of_nonneg_left hx (Rat.mul_nonneg hb (by grind))
  grind

theorem mem_par {X Y : Itv} {x y : Rat} (hX : 0 < X.lo) (hY : 0 ≤ Y.lo)
    (hx : x ∈ X) (hy : y ∈ Y) : x * y / (x + y) ∈ par X Y := by
  simp only [mem_def, par] at *
  exact ⟨par_mono hX hY hx.1 hy.1, par_mono (by grind) (by grind) hx.2 hy.2⟩

/-- `x / y` for `y > 0` and `x ≥ 0`. -/
def quot (X Y : Itv) : Itv := ⟨X.lo / Y.hi, X.hi / Y.lo⟩
theorem mem_quot {X Y : Itv} {x y : Rat} (hX : 0 ≤ X.lo) (hY : 0 < Y.lo)
    (hx : x ∈ X) (hy : y ∈ Y) : x / y ∈ quot X Y := by
  simp only [mem_def, quot] at *
  constructor
  · apply div_le_div (by grind) (by grind)
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hy.2 hX)
      (Rat.mul_le_mul_of_nonneg_right hx.1 (by grind))
  · apply div_le_div (by grind) (by grind)
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hy.1 (by grind))
      (Rat.mul_le_mul_of_nonneg_right hx.2 (by grind))

end Itv
end ElectroLean
